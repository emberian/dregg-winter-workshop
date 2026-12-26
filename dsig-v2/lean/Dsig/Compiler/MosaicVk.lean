-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabRun
import Dsig.Piop.MosaicGbf2Acc
import Dsig.Emit.TurboShake
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.KernelDecide
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.MosaicVk` — Universal `(Mosaic/SLBC, SLRN)` Verification Key Derivation (`SSQMOSVK1`)

Defines the canonical arbitrary-program verification key artifact and registration check for any
`(c : SlabCall.Circuit, ds : List SlabCall.Def)` compiled from venues (`DarkLadder`, `ScoringDealer`,
`DRGPOOL5`), `.zolean` supercompiler bounties, `SovereignAgent` membranes, or `SolanaLift.Surface`
programs:

1. **Deterministic Witness Synthesis Gate (`runOkFast`, `runOkBits_eq_runOkFast`)**:
   Requires `c.runOkFast fns inputs ds = true`, discharging `c.runOk fns inputs ds = true`
   (`SlabCall.Circuit.runOk_of_fast`) and deterministic witness uniqueness (`SlabCall.Circuit.run_eq_on`),
   with a kernel-reducible bitset mirror `runOkBits` proven equal to `c.runOkFast` everywhere.
2. **Canonical `MosaicPCS` Subcube Layout (`deriveCircuitMosaicDesc`) & `Π_GBF2` Structure Root**:
   Packs the circuit's witness words, AND constraints, 64-bit integer multiplications, and
   lookup/coprocessor ports into a valid `MosaicSubcubeDesc` (`"MOSDESC1"`), and hashes the
   canonical `SLBC` / `SLCL` bytes under `"SSQGBF2ST1"` via RFC 9861 `TurboSHAKE256` (`0x1F`) into
   the `32`-byte `gbf_structure_root`.
3. **Canonical `32`-Byte `SSQMOSVK1` Verification Key**:
   `vk = TurboSHAKE256("SSQMOSVK1" || encodeMosaicSubcubeDesc desc || gbf_structure_root, 0x1F, 32)`.
   Proves preimage injectivity (`mosaicVkPreimage_inj`), located collision resistance
   (`deriveMosaicVk_eq_or_collisionIn`), `.mosvk` binary artifact roundtrip
   (`decodeMosVkArtifact_encode`), deterministic witness uniqueness (`admitsMosaicRegistration_sound`),
   and `#tooth mosaicRegistration_rejects_incomplete_slrn_tooth`.
-/

namespace Dsig.Compiler.MosaicVk

set_option autoImplicit false

open Dsig (CollisionIn)
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Piop.MosaicGbf2Acc
open Dsig.Emit (turboShake256List)

/-- 9-byte ASCII domain tag `"SSQMOSVK1"`. -/
def ssqMosVkTag : List UInt8 :=
  [0x53, 0x53, 0x51, 0x4D, 0x4F, 0x53, 0x56, 0x4B, 0x31]

theorem ssqMosVkTag_eq : ssqMosVkTag = "SSQMOSVK1".toUTF8.toList := by
  kernel_decide

/-- 10-byte ASCII domain tag `"SSQGBF2ST1"` for the `Π_GBF2` holographic structure root. -/
def ssqGbfStructTag : List UInt8 :=
  [0x53, 0x53, 0x51, 0x47, 0x42, 0x46, 0x32, 0x53, 0x54, 0x31]

theorem ssqGbfStructTag_eq : ssqGbfStructTag = "SSQGBF2ST1".toUTF8.toList := by
  kernel_decide

/-- Canonical circuit bytes: `SLBC` when `c.calls = []`, `SLCL` v1 when coprocessor call blocks exist.
Matches `LoadedSlabCircuit::source_bytes()` in `dsig-slab`. -/
def encodeCircuitCanonical (c : SlabCall.Circuit) : ByteArray :=
  if c.calls.isEmpty then encodeSlabCircuitSlbc c.base else SlabCall.encode c

/-- Subcube bit-variable count for `items` 64-bit items (`≥ 2^8` bits, matching `MosaicPCS` `2^8..2^22`). -/
def subcubeLogBits (items : Nat) : Nat :=
  max 8 (ceilLog2 (64 * max 1 items))

/-- Canonical `(tableId, logSize)` subcube specification list from `c.cost`:
- `0`: witness words (`64 * words` bits, floored at `2^8`),
- `1`: AND rows (`64 * andRows` bits, when `andRows > 0`),
- `2`: 64-bit integer multiplication rows (`64 * mulRows` bits, when `mulRows > 0`),
- `3`: lookup reads + coprocessor call instances (when `reads + callInstances > 0`). -/
def mosaicSpecsOfCounts (words andRows mulRows reads callInstances : Nat) : List (Nat × Nat) :=
  let s0 := [(0, subcubeLogBits words)]
  let s1 := if 0 < andRows then [(1, subcubeLogBits andRows)] else []
  let s2 := if 0 < mulRows then [(2, subcubeLogBits mulRows)] else []
  let ports := reads + callInstances
  let s3 := if 0 < ports then [(3, subcubeLogBits ports)] else []
  s0 ++ s1 ++ s2 ++ s3

/-- Canonical `MosaicSubcubeDesc` derived deterministically from `(c : SlabCall.Circuit)`. -/
def deriveCircuitMosaicDesc (c : SlabCall.Circuit) : MosaicSubcubeDesc :=
  let cost := c.cost
  let callInsts := (cost.calls.map Prod.snd).sum
  packMosaicLayout (mosaicSpecsOfCounts cost.words cost.andRows cost.mulRows cost.reads callInsts)

/-- Canonical `32`-byte `Π_GBF2` structure root:
`TurboSHAKE256("SSQGBF2ST1" || encodeCircuitCanonical c, 0x1F, 32)`. -/
def deriveCircuitGbfRoot (c : SlabCall.Circuit) : List UInt8 :=
  turboShake256List (ssqGbfStructTag ++ (encodeCircuitCanonical c).data.toList) 0x1F 32

private theorem squeezeByteList_length :
    ∀ (n pos : Nat) (st : Dsig.Emit.KeccakState),
      (Dsig.Emit.squeezeByteList n pos st).length = n
  | 0, _, _ => rfl
  | n + 1, pos, st => by
    unfold Dsig.Emit.squeezeByteList
    dsimp only
    by_cases hCond : ((pos + 1 == Dsig.Emit.keccakRate) && decide (n > 0)) = true
    · rw [ite_eq_left hCond]
      exact congrArg (· + 1) (squeezeByteList_length n 0 (Dsig.Emit.keccakP12 st))
    · rw [ite_eq_right hCond]
      exact congrArg (· + 1) (squeezeByteList_length n (pos + 1) st)

@[simp] theorem turboShake256List_length (bs : List UInt8) (dom : UInt8) (n : Nat) :
    (turboShake256List bs dom n).length = n := by
  unfold turboShake256List
  exact squeezeByteList_length n 0 _

@[simp] theorem deriveCircuitGbfRoot_length (c : SlabCall.Circuit) :
    (deriveCircuitGbfRoot c).length = 32 :=
  turboShake256List_length _ 0x1F 32

/-- Domain-separated preimage `"SSQMOSVK1" || encodeMosaicSubcubeDesc desc || gbfStructureRoot`. -/
def mosaicVkPreimage (desc : MosaicSubcubeDesc) (gbfStructureRoot : List UInt8) : List UInt8 :=
  ssqMosVkTag ++ encodeMosaicSubcubeDesc desc ++ gbfStructureRoot

/-- Canonical `32`-byte `SSQMOSVK1` verification key:
`TurboSHAKE256("SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root, 0x1F, 32)`. -/
def deriveMosaicVk (desc : MosaicSubcubeDesc) (gbfStructureRoot : List UInt8) : List UInt8 :=
  turboShake256List (mosaicVkPreimage desc gbfStructureRoot) 0x1F 32

@[simp] theorem deriveMosaicVk_length (desc : MosaicSubcubeDesc) (gbfStructureRoot : List UInt8) :
    (deriveMosaicVk desc gbfStructureRoot).length = 32 :=
  turboShake256List_length _ 0x1F 32

/-- Direct `32`-byte `SSQMOSVK1` verification key of a `SlabCall.Circuit`. -/
def circuitMosaicVk (c : SlabCall.Circuit) : List UInt8 :=
  deriveMosaicVk (deriveCircuitMosaicDesc c) (deriveCircuitGbfRoot c)

/-- **Preimage Injectivity of `"SSQMOSVK1"` (`mosaicVkPreimage_inj`)**:
Because `encodeMosaicSubcubeDesc` is self-delimiting (`encodeMosaicSubcubeDesc_append_inj`), the
concatenation `"SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root` uniquely determines
both `desc` and `gbfStructureRoot`! -/
theorem mosaicVkPreimage_inj {d₁ d₂ : MosaicSubcubeDesc} {r₁ r₂ : List UInt8}
    (hFit₁ : d₁.fitsWire = true) (hFit₂ : d₂.fitsWire = true)
    (hEq : mosaicVkPreimage d₁ r₁ = mosaicVkPreimage d₂ r₂) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  unfold mosaicVkPreimage at hEq
  rw [List.append_assoc, List.append_assoc] at hEq
  have hTail := List.append_cancel_left hEq
  exact encodeMosaicSubcubeDesc_append_inj hFit₁ hFit₂ hTail

/-- **Located Collision Bound on `deriveMosaicVk` (`deriveMosaicVk_eq_or_collisionIn`)**:
Two wire-fitting registrations with equal `32`-byte `SSQMOSVK1` keys either have identical
`(MosaicSubcubeDesc, gbf_structure_root)` or exhibit an explicit `TurboSHAKE256` collision inside
the 2-element list `[mosaicVkPreimage d₁ r₁, mosaicVkPreimage d₂ r₂]`. -/
theorem deriveMosaicVk_eq_or_collisionIn {d₁ d₂ : MosaicSubcubeDesc} {r₁ r₂ : List UInt8}
    (hFit₁ : d₁.fitsWire = true) (hFit₂ : d₂.fitsWire = true)
    (hVk : deriveMosaicVk d₁ r₁ = deriveMosaicVk d₂ r₂) :
    (d₁ = d₂ ∧ r₁ = r₂) ∨
      CollisionIn (fun bs => turboShake256List bs 0x1F 32)
        [mosaicVkPreimage d₁ r₁, mosaicVkPreimage d₂ r₂] := by
  by_cases hPre : mosaicVkPreimage d₁ r₁ = mosaicVkPreimage d₂ r₂
  · exact .inl (mosaicVkPreimage_inj hFit₁ hFit₂ hPre)
  · right
    exact ⟨mosaicVkPreimage d₁ r₁, List.mem_cons_self,
           mosaicVkPreimage d₂ r₂, List.mem_cons_of_mem _ List.mem_cons_self,
           hPre, hVk⟩

/-! ## Self-Verifying `.mosvk` Binary Artifact Format -/

/-- Decoded `.mosvk` registration artifact emitted alongside `.slbc` and `.slrn`. -/
structure MosaicVkArtifact where
  desc             : MosaicSubcubeDesc
  gbfStructureRoot : List UInt8
  vk               : List UInt8
  deriving DecidableEq, Repr

/-- Build the canonical `MosaicVkArtifact` for `(c : SlabCall.Circuit)`. -/
def MosaicVkArtifact.ofCircuit (c : SlabCall.Circuit) : MosaicVkArtifact :=
  let desc := deriveCircuitMosaicDesc c
  let root := deriveCircuitGbfRoot c
  { desc := desc, gbfStructureRoot := root, vk := deriveMosaicVk desc root }

/-- Serialize `MosaicVkArtifact` as `"SSQMOSVK1" || mosdesc_bytes || gbf_root (32B) || vk (32B)`. -/
def encodeMosVkArtifact (a : MosaicVkArtifact) : List UInt8 :=
  mosaicVkPreimage a.desc a.gbfStructureRoot ++ a.vk

/-- Decode and cryptographically self-check a `.mosvk` byte stream:
verifies `"SSQMOSVK1"`, decodes `MosaicSubcubeDesc`, extracts the `32`-byte `gbfStructureRoot` and
`32`-byte `vk`, and verifies `vk == deriveMosaicVk desc gbfStructureRoot`! -/
def decodeMosVkArtifact (bs : List UInt8) : Option MosaicVkArtifact :=
  if bs.take 9 != ssqMosVkTag then none
  else
    match decodeMosaicSubcubeDescPrefix (bs.drop 9) with
    | none => none
    | some (desc, rest) =>
      if rest.length != 64 then none
      else
        let root := rest.take 32
        let vk := rest.drop 32
        if deriveMosaicVk desc root == vk then
          some { desc := desc, gbfStructureRoot := root, vk := vk }
        else none

theorem decodeMosVkArtifact_encode (d : MosaicSubcubeDesc) (root : List UInt8)
    (hFit : d.fitsWire = true) (hRoot : root.length = 32) :
    let art : MosaicVkArtifact := ⟨d, root, deriveMosaicVk d root⟩
    decodeMosVkArtifact (encodeMosVkArtifact art) = some art := by
  intro art
  have hNotTag : ¬ ((encodeMosVkArtifact art).take 9 != ssqMosVkTag) = true :=
    fun h => Bool.noConfusion h
  unfold decodeMosVkArtifact
  rw [ite_eq_right hNotTag]
  have hDrop9 : (encodeMosVkArtifact art).drop 9 =
      encodeMosaicSubcubeDesc d ++ (root ++ deriveMosaicVk d root) := by
    dsimp only [art, encodeMosVkArtifact, mosaicVkPreimage, ssqMosVkTag, List.cons_append,
      List.nil_append, List.drop]
    rw [List.append_assoc]
  rw [hDrop9, decodeMosaicSubcubeDescPrefix_encode d (root ++ deriveMosaicVk d root) hFit]
  dsimp only
  have hTailLen : (root ++ deriveMosaicVk d root).length = 64 := by
    rw [List.length_append, hRoot, deriveMosaicVk_length]
  have hNot64 : ¬ ((root ++ deriveMosaicVk d root).length != 64) = true := by
    rw [hTailLen]; exact fun h => Bool.noConfusion h
  rw [ite_eq_right hNot64]
  have hTake32 : (root ++ deriveMosaicVk d root).take 32 = root := by
    rw [List.take_append, hRoot, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (Nat.le_of_eq hRoot)]
  have hDrop32 : (root ++ deriveMosaicVk d root).drop 32 = deriveMosaicVk d root := by
    rw [List.drop_append, hRoot, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (Nat.le_of_eq hRoot), List.nil_append]
  rw [hTake32, hDrop32, ite_eq_left (beq_self_eq_true (deriveMosaicVk d root))]

/-! ## Kernel-Reducible Bitset Mirror of `Circuit.runOkFast` (`runOkBits_eq_runOkFast`) -/

def insBits (known : Nat) : List Nat → Nat
  | [] => known
  | w :: ws => insBits (known ||| 2 ^ w) ws

private theorem testBit_insBits_iff : ∀ (ws : List Nat) (known u : Nat),
    (insBits known ws).testBit u = (decide (u ∈ ws) || known.testBit u)
  | [], known, u => by simp [insBits]
  | w :: ws, known, u => by
    simp only [insBits, testBit_insBits_iff ws (known ||| 2 ^ w) u,
      Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hUW : u = w
    · subst hUW; simp
    · have hNe : w ≠ u := fun h => hUW h.symm
      simp [hUW, hNe]

private theorem contains_insAll_iff : ∀ (ws : List Nat) (m : Std.HashSet Nat) (u : Nat),
    (SlabCall.insAll m ws).contains u = (decide (u ∈ ws) || m.contains u)
  | [], m, u => by simp [SlabCall.insAll]
  | w :: ws, m, u => by
    have hStep : SlabCall.insAll m (w :: ws) = SlabCall.insAll (m.insert w) ws := rfl
    rw [hStep, contains_insAll_iff ws (m.insert w) u, Std.HashSet.contains_insert]
    by_cases hUW : u = w
    · subst hUW; simp
    · have hNe : (w == u) = false := beq_false_of_ne (fun h => hUW h.symm)
      rw [hNe]
      simp [hUW]

def checkBits (x : SlabCall.Circuit.Ix) (fn : SlabCall.Fns) :
    Nat → List SlabCall.Def → Option Nat
  | known, [] => some known
  | known, d :: ds =>
    match x.step fn d with
    | some s =>
      if s.wf && s.reads.all (fun w => known.testBit w) then
        checkBits x fn (insBits known s.dsts) ds
      else none
    | none => none

private theorem checkBits_rel (x : SlabCall.Circuit.Ix) (fn : SlabCall.Fns) :
    ∀ (ds : List SlabCall.Def) (kb : Nat) (ks : Std.HashSet Nat),
      (∀ w, kb.testBit w = ks.contains w) →
      (match checkBits x fn kb ds, x.check fn ks ds with
       | none, none => True
       | some outB, some outS => ∀ w, outB.testBit w = outS.contains w
       | _, _ => False)
  | [], kb, ks, hEq => hEq
  | d :: ds, kb, ks, hEq => by
    simp only [checkBits, SlabCall.Circuit.Ix.check]
    cases hs : x.step fn d with
    | none => trivial
    | some s =>
      dsimp only
      have hReadsEq : s.reads.all (fun w => kb.testBit w) = s.reads.all ks.contains := by
        induction s.reads with
        | nil => rfl
        | cons r rs ih => simp only [List.all_cons, hEq r, ih]
      rw [hReadsEq]
      by_cases hCond : (s.wf && s.reads.all ks.contains) = true
      · rw [ite_eq_left hCond, ite_eq_left hCond]
        refine checkBits_rel x fn ds (insBits kb s.dsts) (SlabCall.insAll ks s.dsts) (fun w => ?_)
        rw [testBit_insBits_iff, contains_insAll_iff, hEq w]
      · rw [ite_eq_right hCond, ite_eq_right hCond]
        trivial

/-- Kernel-reducible bitset mirror of `c.runOkFast fn inputs ds` (avoids `@[extern]` `UInt64.mixHash`
inside `Std.HashSet`, enabling `< 1 ms` `kernel_decide` proofs for both `true` and `false`!). -/
def runOkBits (c : SlabCall.Circuit) (fn : SlabCall.Fns)
    (inputs : List Nat) (ds : List SlabCall.Def) : Bool :=
  match checkBits c.ix fn (insBits 0 inputs) ds with
  | some after => (List.range c.base.numWords).all (fun w => after.testBit w)
  | none => false

/-- **Exact Equivalence `runOkBits = c.runOkFast` (`runOkBits_eq_runOkFast`)**. -/
theorem runOkBits_eq_runOkFast (c : SlabCall.Circuit) (fn : SlabCall.Fns)
    (inputs : List Nat) (ds : List SlabCall.Def) :
    runOkBits c fn inputs ds = c.runOkFast fn inputs ds := by
  unfold runOkBits SlabCall.Circuit.runOkFast
  have hInit : ∀ w, (insBits 0 inputs).testBit w = (SlabCall.insAll {} inputs).contains w := by
    intro w
    rw [testBit_insBits_iff, contains_insAll_iff]
    simp
  have hRel := checkBits_rel c.ix fn ds (insBits 0 inputs) (SlabCall.insAll {} inputs) hInit
  cases hB : checkBits c.ix fn (insBits 0 inputs) ds with
  | none =>
    cases hS : c.ix.check fn (SlabCall.insAll {} inputs) ds with
    | none => rfl
    | some _ => rw [hB, hS] at hRel; cases hRel
  | some outB =>
    cases hS : c.ix.check fn (SlabCall.insAll {} inputs) ds with
    | none => rw [hB, hS] at hRel; cases hRel
    | some outS =>
      rw [hB, hS] at hRel
      dsimp only at hRel ⊢
      induction List.range c.base.numWords with
      | nil => rfl
      | cons w ws ih => simp only [List.all_cons, hRel w, ih]

/-! ## Universal `(Mosaic/SLBC, SLRN)` Registration Admission & Witness Synthesis Soundness -/

/-- Fast decidable admission gate for any `(Mosaic/SLBC, SLRN)` registration:
1. `c.runOkFast fns inputs ds = true` (deterministic witness order covers all `c.base.numWords`),
2. `desc.valid = true` and `desc.fitsWire = true` (disjoint aligned `MosaicPCS` subcubes),
3. `gbfRoot.length == 32`. -/
def admitsMosaicRegistration (c : SlabCall.Circuit) (fns : SlabCall.Fns)
    (inputs : List Nat) (ds : List SlabCall.Def)
    (desc : MosaicSubcubeDesc) (gbfRoot : List UInt8) : Bool :=
  c.runOkFast fns inputs ds &&
  desc.valid &&
  desc.fitsWire &&
  (gbfRoot.length == 32)

/-- Kernel-reducible mirror of `admitsMosaicRegistration`. -/
def admitsMosaicRegistrationBits (c : SlabCall.Circuit) (fns : SlabCall.Fns)
    (inputs : List Nat) (ds : List SlabCall.Def)
    (desc : MosaicSubcubeDesc) (gbfRoot : List UInt8) : Bool :=
  runOkBits c fns inputs ds &&
  desc.valid &&
  desc.fitsWire &&
  (gbfRoot.length == 32)

theorem admitsMosaicRegistrationBits_eq (c : SlabCall.Circuit) (fns : SlabCall.Fns)
    (inputs : List Nat) (ds : List SlabCall.Def)
    (desc : MosaicSubcubeDesc) (gbfRoot : List UInt8) :
    admitsMosaicRegistrationBits c fns inputs ds desc gbfRoot =
      admitsMosaicRegistration c fns inputs ds desc gbfRoot := by
  unfold admitsMosaicRegistrationBits admitsMosaicRegistration
  rw [runOkBits_eq_runOkFast]

/-- **Admission Soundness & Deterministic Witness Synthesis (`admitsMosaicRegistration_sound`)**:
Any `(c, ds, desc, gbfRoot)` passing `admitsMosaicRegistration` has a valid, wire-fitting
`MosaicSubcubeDesc`, a `32`-byte `SSQMOSVK1` verification key `deriveMosaicVk desc gbfRoot`, and
`c.run fns ds` uniquely synthesizes every canonical satisfying witness from `inputs`! -/
theorem admitsMosaicRegistration_sound (c : SlabCall.Circuit) (fns : SlabCall.Fns)
    {canon : Nat → List (BitVec 64) → Prop} (hFn : SlabCall.FnOkOn c fns canon)
    (inputs : List Nat) (ds : List SlabCall.Def)
    (desc : MosaicSubcubeDesc) (gbfRoot : List UInt8)
    (hAdm : admitsMosaicRegistration c fns inputs ds desc gbfRoot = true) :
    c.runOk fns inputs ds = true ∧
    desc.valid = true ∧
    desc.fitsWire = true ∧
    (deriveMosaicVk desc gbfRoot).length = 32 ∧
    decodeMosVkArtifact (encodeMosVkArtifact ⟨desc, gbfRoot, deriveMosaicVk desc gbfRoot⟩) =
      some ⟨desc, gbfRoot, deriveMosaicVk desc gbfRoot⟩ ∧
    (∀ (pubIo : List (BitVec 64)) (w w0 : Nat → BitVec 64),
      c.Sat pubIo w → c.Canon canon w → (∀ i ∈ inputs, w0 i = w i) →
      ∀ k, k < c.base.numWords → c.run fns ds w0 k = w k) := by
  unfold admitsMosaicRegistration at hAdm
  simp only [Bool.and_eq_true, beq_iff_eq] at hAdm
  obtain ⟨⟨⟨hFast, hVal⟩, hFit⟩, hLen⟩ := hAdm
  have hRunOk : c.runOk fns inputs ds = true := SlabCall.Circuit.runOk_of_fast hFast
  refine ⟨hRunOk, hVal, hFit, deriveMosaicVk_length desc gbfRoot,
    decodeMosVkArtifact_encode desc gbfRoot hFit hLen, ?_⟩
  intro pubIo w w0 hSat hCan hw0 k hk
  exact c.run_eq_on fns hFn inputs ds hRunOk pubIo w w0 hSat hCan hw0 k hk

/-! ## Concrete `(Mosaic/SLBC, SLRN)` Circuit, Witness & `#tooth` -/

/-- Minimal non-trivial 3-word `SLBC` circuit: public inputs `(w0, w1)` and output `w2 = w0 & w1`,
encoded by the single defining AND row `(w0 & w1) ⊕ w2 = 0`. -/
def andGateDemoCircuit : SlabCall.Circuit where
  base := {
    numWords    := 3
    pubIoWords  := [0, 1, 2]
    andRows     := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.word 2⟩]
    mulRows     := []
    shoutTables := []
    shoutReads  := []
  }
  calls := []

/-- Valid `SLRN` definition list computing word `2` from flat AND row `0`. -/
def andGateDemoDefs : List SlabCall.Def := [.row 2 0]

/-- **`#tooth` — Incomplete `SLRN` Schedule Rejected by `admitsMosaicRegistration`
(`mosaicRegistration_rejects_incomplete_slrn_tooth`)**:
Omitting `.row 2 0` leaves witness word `2` unscheduled, so `admitsMosaicRegistration` rejects! -/
#tooth mosaicRegistration_rejects_incomplete_slrn_tooth :
    admitsMosaicRegistration andGateDemoCircuit (fun _ => none) [0, 1] []
      (deriveCircuitMosaicDesc andGateDemoCircuit)
      (deriveCircuitGbfRoot andGateDemoCircuit) = false := by
  rw [← admitsMosaicRegistrationBits_eq]
  kernel_decide

/-- Genuine inhabited `(Mosaic/SLBC, SLRN)` registration witness establishing all premises of
`admitsMosaicRegistration_sound` and verifying deterministic witness synthesis + `.mosvk` roundtrip. -/
theorem mosaicVk_andGate_end_to_end_witness :
    let c := andGateDemoCircuit
    let desc := deriveCircuitMosaicDesc c
    let root := deriveCircuitGbfRoot c
    let vk := deriveMosaicVk desc root
    admitsMosaicRegistration c (fun _ => none) [0, 1] andGateDemoDefs desc root = true ∧
    desc.valid = true ∧
    desc.allInDeployableRange = true ∧
    vk.length = 32 ∧
    decodeMosVkArtifact (encodeMosVkArtifact (MosaicVkArtifact.ofCircuit c)) =
      some (MosaicVkArtifact.ofCircuit c) ∧
    c.run (fun _ => none) andGateDemoDefs (fun i => if i = 0 then 0xF0F0#64 else 0x0FF0#64) 2 =
      0x00F0#64 := by
  intro c desc root vk
  have hAdm : admitsMosaicRegistration c (fun _ => none) [0, 1] andGateDemoDefs desc root = true := by
    rw [← admitsMosaicRegistrationBits_eq]
    kernel_decide
  have hFn : SlabCall.FnOkOn c (fun _ => none) (fun _ _ => True) :=
    fun _ _ _ _ r => nomatch r
  have hSound := admitsMosaicRegistration_sound c (fun _ => none) hFn [0, 1] andGateDemoDefs desc root hAdm
  refine ⟨hAdm, hSound.2.1, by kernel_decide, hSound.2.2.2.1, hSound.2.2.2.2.1, ?_⟩
  kernel_decide

#assert_std_axioms
  ssqMosVkTag_eq
  ssqGbfStructTag_eq
  deriveCircuitGbfRoot_length
  deriveMosaicVk_length
  mosaicVkPreimage_inj
  deriveMosaicVk_eq_or_collisionIn
  decodeMosVkArtifact_encode
  runOkBits_eq_runOkFast
  admitsMosaicRegistrationBits_eq
  admitsMosaicRegistration_sound
  mosaicRegistration_rejects_incomplete_slrn_tooth
  mosaicVk_andGate_end_to_end_witness

end Dsig.Compiler.MosaicVk
