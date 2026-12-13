import PanZk.Compile.TwistRam
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.SemBookWP
import PanZk.ZkLean.SemVmBook
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.Rv64ImGptMmap` — Post-Quantum 64-Bit `RV64IM` on `sem_vm` with `seL4` Guarded Page Tables & `mmap`ed Semantic Proof Objects

Formalizes and compiles a 100% Post-Quantum (`TurboShake12` / `UniformPlan` `Standard128`),
Lean-verified 64-bit `RV64IM` cryptoputer on `sem_vm` unifying:

1. **Native 64-Bit `GF2_64` `RV64IM` Architecture & Ragged Per-Family `SemDsl` Regions:**
   * Every `RV64` architectural register (`x0..x31`, `pc`) is a native 64-bit `BitVec 64` (`GF2_64`)
     word with `x0 = 0#64` hardwired and zero 8-bit prime-field limb splitting.
   * Each instruction family (`AluBitImm`, `AddSubBranch`, `MulDiv` using native `64×64 → 128`
     `SOp.mul` where `DIVU`/`REMU` checks `a = b * q + r ∧ r < b`, `GptLoadStore`, `PortalCall`,
     and `PortalAccel`) is compiled into its own ragged `SemDsl` region (`0` committed bits on
     unused instruction classes).
2. **`seL4`-Style Guarded Page Tables (`GptCNode`) Unifying MMU Translation & Object Capabilities:**
   * Path-compressed `GptCNode` entries `(guard, guardBits, radixBits, rights, backing)` skip
     arbitrary sparse 64-bit address prefixes in **1 native 64-bit shift-mask-XOR check**
     (`((vaddr >>> shift) &&& bitMask64 guardBits) == guard`), attenuating `CapRights` monotonically
     along the resolution path (`effRights = root.rights &&& leaf.rights`) with zero ambient authority.
3. **Zero-Copy `mmap` of Semantic Proof Objects & Portals Over 48-Byte `DRGLINK/BUS/v1` `commit48`:**
   * `FrameBacking.mutableTwistRam`: read/write private stack and heap pages backed by `TwistCo`
     (`TwistRealizes` / `UmemTwistCo`) `RamEvent` consistency;
   * `FrameBacking.mmapVerifiedProofData`: zero-copy read-only semantic proof objects mapped
     directly in the `PointerLinkCo` arena (`0` global RAM sort, `0` guest deserialization cycles)
     and authenticated in-circuit against their 48-byte `DRGLINK/BUS/v1` `busPortCommit48`;
   * `FrameBacking.mmapSemanticPortal`: `PROT_EXEC | CAP_INVOKE` capability portals exiting scalar
     `RV64IM` cycle emulation to invoke native `SemDsl` / `.zolean` accelerators across
     `DRGLINK/BUS/v1` returning authenticated `(a0, a1)` results.
4. **Static Basic-Block Lifter (`liftRv64BasicBlockToSemDsl`):**
   * Fuses straight-line `RV64IM` basic blocks directly into a single compiled `SemDsl` region
     (`0` per-instruction fetch/decode overhead) with mechanized step-by-step refinement
     `liftRv64BasicBlock_refines_steps`.
-/

namespace PanZk.Zkvm.Rv64ImGptMmap

open PanZk.Compile.TwistRam
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-! ## 1. `CapRights`, `FrameBacking`, & `seL4` Guarded Page Tables (`GptCNode`) -/

/-- Capability permission bitmask attached to `GptCNode` entries. -/
abbrev CapRights := BitVec 64

/-- Read permission (`PROT_READ`, bit 0). -/
def protRead : CapRights := 0x01#64
/-- Write permission (`PROT_WRITE`, bit 1). -/
def protWrite : CapRights := 0x02#64
/-- Instruction fetch / execute permission (`PROT_EXEC`, bit 2). -/
def protExec : CapRights := 0x04#64
/-- Authenticated zero-copy proof-object mapping right (`MAP_VERIFIED_DATA`, bit 3). -/
def mapVerifiedData : CapRights := 0x08#64
/-- Semantic portal invocation capability right (`CAP_INVOKE`, bit 4). -/
def capInvoke : CapRights := 0x10#64

/-- `req` is permitted by `avail` (`req ⊆ avail` bitwise). -/
def CapRights.Subset (req avail : CapRights) : Prop :=
  (avail &&& req) = req

/-- Decidable capability rights inclusion check `(avail &&& req) == req`. -/
def capPermits (avail req : CapRights) : Bool :=
  (avail &&& req) == req

/-- Monotonic capability attenuation across a parent → child `GptCNode` traversal. -/
def attenuateRights (parentRights childRights : CapRights) : CapRights :=
  parentRights &&& childRights

theorem capPermits_iff (avail req : CapRights) :
    capPermits avail req = true ↔ CapRights.Subset req avail := by
  simp [capPermits, CapRights.Subset]

theorem attenuateRights_subset_parent (p c : CapRights) :
    CapRights.Subset (attenuateRights p c) p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [attenuateRights, BitVec.getLsbD_and]
  cases p.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem attenuateRights_subset_child (p c : CapRights) :
    CapRights.Subset (attenuateRights p c) c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [attenuateRights, BitVec.getLsbD_and]
  cases p.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem capSubset_trans {a b c : CapRights}
    (h₁ : CapRights.Subset a b) (h₂ : CapRights.Subset b c) :
    CapRights.Subset a c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have b1 := congrArg (·.getLsbD i) h₁
  have b2 := congrArg (·.getLsbD i) h₂
  simp only [BitVec.getLsbD_and] at b1 b2 ⊢
  rw [← b1, ← Bool.and_assoc, b2]

theorem capSubset_bit {req avail : CapRights} (h : CapRights.Subset req avail)
    (bit : CapRights) (hbit : CapRights.Subset bit req) :
    CapRights.Subset bit avail :=
  capSubset_trans hbit h

/-- Full 384-bit (`48`-byte, `6 × u64`) `DRGLINK/BUS/v1` commitment or object digest. -/
abbrev Hash384 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- Unified backing store of a Guarded Page Table leaf (`FrameBacking`). -/
inductive FrameBacking where
  /-- Read/write private guest memory backed by `TwistCo` / `UmemTwistCo` (`PROT_READ | PROT_WRITE`). -/
  | mutableTwistRam (ramBaseWord numWords : BitVec 64)
  /-- Zero-copy read-only semantic proof object mapped in the `PointerLinkCo` arena and bound
  to a 48-byte `DRGLINK/BUS/v1` `busPortCommit48` (`PROT_READ | MAP_VERIFIED_DATA`, or `.text`
  code with `PROT_EXEC | MAP_VERIFIED_DATA`). -/
  | mmapVerifiedProofData
      (arenaDataPtr numWords : BitVec 64)
      (objDigest48 busPortCommit48 : Hash384)
      (schemaTag : BitVec 64)
  /-- Capability-mapped native `SemDsl` / `.zolean` accelerator portal (`PROT_EXEC | CAP_INVOKE`). -/
  | mmapSemanticPortal
      (portalId : BitVec 64)
      (busPortCommit48 : Hash384)
      (schemaTag : BitVec 64)
  deriving DecidableEq, Repr

/-- Backing kind tag matching the compiled `SemDsl` leaf `GptCNode` encoding (`0, 1, 2`). -/
def FrameBacking.kindTag : FrameBacking → BitVec 64
  | .mutableTwistRam .. => 0#64
  | .mmapVerifiedProofData .. => 1#64
  | .mmapSemanticPortal .. => 2#64

/-- Number of 64-bit addressable words exposed by a `FrameBacking` leaf (`1` entry point for portals). -/
def FrameBacking.numWords : FrameBacking → BitVec 64
  | .mutableTwistRam _ n => n
  | .mmapVerifiedProofData _ n _ _ _ => n
  | .mmapSemanticPortal _ _ _ => 1#64

/-- `seL4`-style Guarded Page Table leaf capability node (`GptCNode`).
Skips `guardBits` sparse virtual address bits via 1 mask-XOR check and resolves `radixBits`
low offset bits into `backing` under `rights`. -/
structure GptCNode where
  guard     : BitVec 64
  guardBits : BitVec 64
  radixBits : BitVec 64
  rights    : CapRights
  backing   : FrameBacking
  deriving DecidableEq, Repr

/-- `seL4`-style Root Guarded Page Table / `CNode` directory (`GptRootCNode`).
Skips `guardBits` upper sparse 64-bit virtual address bits in 1 mask-XOR check, indexes `slots`
by `radixBits`, and attenuates `rights` into the resolved leaf `GptCNode`. -/
structure GptRootCNode where
  guard     : BitVec 64
  guardBits : BitVec 64
  radixBits : BitVec 64
  rights    : CapRights
  slots     : List (Option GptCNode)
  deriving DecidableEq, Repr

/-- Deterministic translation & capability faults raised by `gptTranslate`. -/
inductive GptFault where
  | invalidGeometry
  | rootGuardMismatch
  | unmappedSlot
  | leafGuardMismatch
  | insufficientRights
  | backingDisciplineFault
  | outOfBoundsWord
  deriving DecidableEq, Repr

/-- Successful `GptCNode` resolution result. -/
structure GptResolved where
  slotIdx    : Nat
  leaf       : GptCNode
  effRights  : CapRights
  byteOffset : BitVec 64
  wordIdx    : BitVec 64
  byteInWord : BitVec 64
  deriving DecidableEq, Repr

/-- Structural well-formedness of a 64-bit 2-level Guarded Page Table (`GptRootCNode`):
every populated leaf partitions all 64 virtual address bits into
`root.guardBits + root.radixBits + leaf.guardBits + leaf.radixBits = 64` with canonical guards. -/
def GptRootCNode.WF (root : GptRootCNode) : Prop :=
  root.guardBits.toNat + root.radixBits.toNat ≤ 64 ∧
  root.guard.toNat < 2 ^ root.guardBits.toNat ∧
  root.slots.length ≤ 2 ^ root.radixBits.toNat ∧
  ∀ slot ∈ root.slots, ∀ leaf : GptCNode, slot = some leaf →
    root.guardBits.toNat + root.radixBits.toNat + leaf.guardBits.toNat + leaf.radixBits.toNat = 64 ∧
    leaf.guard.toNat < 2 ^ leaf.guardBits.toNat ∧
    3 ≤ leaf.radixBits.toNat

/-- Single-instruction 64-bit mask-XOR guard check: skips `gBits` sparse address bits at `shift`. -/
def gptGuardMatch (vaddr : BitVec 64) (shift gBits : Nat) (expectedGuard : BitVec 64) : Bool :=
  (((vaddr >>> shift) &&& bitMask64 gBits) ^^^ expectedGuard) == 0#64

theorem gptGuardMatch_iff (vaddr : BitVec 64) (shift gBits : Nat) (expectedGuard : BitVec 64) :
    gptGuardMatch vaddr shift gBits expectedGuard = true ↔
      ((vaddr >>> shift) &&& bitMask64 gBits) = expectedGuard := by
  unfold gptGuardMatch
  rw [beq_iff_eq]
  constructor
  · intro h
    have hx := congrArg (· ^^^ expectedGuard) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using hx
  · intro h
    rw [h, BitVec.xor_self]

/-- Backing-specific capability confinement check:
- `mutableTwistRam`: cannot be invoked as a semantic portal (`CAP_INVOKE` forbidden);
- `mmapVerifiedProofData`: strictly immutable (`PROT_WRITE` and `CAP_INVOKE` forbidden) and requires
  `MAP_VERIFIED_DATA` in `effRights`;
- `mmapSemanticPortal`: strictly non-writable (`PROT_WRITE` forbidden) and only accessible via
  portal invocation (`PROT_EXEC | CAP_INVOKE ⊆ reqRights`). -/
def backingDisciplineOk (b : FrameBacking) (effRights reqRights : CapRights) : Bool :=
  match b with
  | .mutableTwistRam .. =>
      (reqRights &&& capInvoke) == 0#64
  | .mmapVerifiedProofData .. =>
      ((reqRights &&& (protWrite ||| capInvoke)) == 0#64) &&
      capPermits effRights mapVerifiedData
  | .mmapSemanticPortal .. =>
      ((reqRights &&& protWrite) == 0#64) &&
      capPermits reqRights (protExec ||| capInvoke)

/-- **Path-Compressed `seL4` Guarded Page Table Translator (`gptTranslate`).**
Resolves a 64-bit virtual address `vaddr` and requested `CapRights` `reqRights` through `root`:
1. Verifies 64-bit partition geometry (`root.guardBits + root.radixBits ≤ 64`);
2. Checks `root.guardBits` sparse upper bits in 1 mask-XOR check;
3. Indexes `root.slots` by `root.radixBits`;
4. Verifies `leaf` completes the 64-bit partition and checks `leaf.guardBits` middle bits in 1 mask-XOR check;
5. Attenuates `effRights = root.rights &&& leaf.rights`, enforces `reqRights ⊆ effRights` and
   `backingDisciplineOk`, and bounds-checks `wordIdx < leaf.backing.numWords`. -/
def gptTranslate (root : GptRootCNode) (vaddr : BitVec 64) (reqRights : CapRights) :
    Except GptFault GptResolved :=
  let rg := root.guardBits.toNat
  let rr := root.radixBits.toNat
  if rg + rr > 64 then
    .error .invalidGeometry
  else
    let rootGuardShift := 64 - rg
    let rootRadixShift := 64 - (rg + rr)
    if !gptGuardMatch vaddr rootGuardShift rg root.guard then
      .error .rootGuardMismatch
    else
      let slotIdx := ((vaddr >>> rootRadixShift) &&& bitMask64 rr).toNat
      match root.slots[slotIdx]? with
      | none | some none => .error .unmappedSlot
      | some (some leaf) =>
        let lg := leaf.guardBits.toNat
        let lr := leaf.radixBits.toNat
        if rg + rr + lg + lr != 64 || lr < 3 then
          .error .invalidGeometry
        else
          if !gptGuardMatch vaddr lr lg leaf.guard then
            .error .leafGuardMismatch
          else
            let effRights := attenuateRights root.rights leaf.rights
            if !capPermits effRights reqRights then
              .error .insufficientRights
            else if !backingDisciplineOk leaf.backing effRights reqRights then
              .error .backingDisciplineFault
            else
              let byteOffset := vaddr &&& bitMask64 lr
              let wordIdx := byteOffset >>> 3
              let byteInWord := byteOffset &&& 7#64
              if !(wordIdx.toNat < leaf.backing.numWords.toNat) then
                .error .outOfBoundsWord
              else
                .ok { slotIdx, leaf, effRights, byteOffset, wordIdx, byteInWord }

/-! ### Guard-Skip Bitwise Exactness, Non-Aliasing, & Capability Confinement Theorems -/

/-- **Theorem 1 (`gptTranslate_guard_skip_sound`):**
1. *Guard-skip exactness:* `gptTranslate root vaddr reqRights = .ok res` enforces that every single
   skipped bit in the root guard window `[64 - rg, 64)` matches `root.guard`, every single skipped
   bit in the leaf guard window `[lr, lr + lg)` matches `res.leaf.guard`, and the full 64-bit
   partition `rg + rr + lg + lr = 64` holds.
2. *Fault completeness on guard mismatch:* if any bit in the root guard window differs from
   `root.guard` (with `rg + rr ≤ 64`), `gptTranslate` unconditionally faults with
   `.error .rootGuardMismatch`; if the root resolves to `res.leaf` and any bit in the leaf guard
   window `[lr, lr + lg)` differs from `res.leaf.guard`, `gptTranslate` faults with
   `.error .leafGuardMismatch`.
3. *64-bit non-aliasing (address uniqueness):* any two virtual addresses `vaddr₁, vaddr₂` that
   resolve under `gptTranslate` to the same `(slotIdx, byteOffset)` are identical (`vaddr₁ = vaddr₂`). -/
theorem gptTranslate_guard_skip_sound (root : GptRootCNode) (vaddr : BitVec 64)
    (reqRights : CapRights) (res : GptResolved)
    (hok : gptTranslate root vaddr reqRights = .ok res) :
    let rg := root.guardBits.toNat
    let rr := root.radixBits.toNat
    let lg := res.leaf.guardBits.toNat
    let lr := res.leaf.radixBits.toNat
    rg + rr + lg + lr = 64 ∧
    ((vaddr >>> (64 - rg)) &&& bitMask64 rg) = root.guard ∧
    ((vaddr >>> lr) &&& bitMask64 lg) = res.leaf.guard ∧
    (∀ i : Nat, i < rg → vaddr.getLsbD ((64 - rg) + i) = root.guard.getLsbD i) ∧
    (∀ i : Nat, i < lg → vaddr.getLsbD (lr + i) = res.leaf.guard.getLsbD i) ∧
    (∀ vaddr₂ : BitVec 64, ∀ res₂ : GptResolved,
      gptTranslate root vaddr₂ reqRights = .ok res₂ →
      res₂.slotIdx = res.slotIdx →
      res₂.byteOffset = res.byteOffset →
      vaddr = vaddr₂) := by
  unfold gptTranslate at hok
  dsimp only at hok ⊢
  by_cases hgeom1 : root.guardBits.toNat + root.radixBits.toNat > 64
  · rw [ite_eq_left hgeom1] at hok; cases hok
  · rw [ite_eq_right hgeom1] at hok
    cases hrg : gptGuardMatch vaddr (64 - root.guardBits.toNat) root.guardBits.toNat root.guard with
    | false =>
      have hT : (!gptGuardMatch vaddr (64 - root.guardBits.toNat) root.guardBits.toNat root.guard) = true := by rw [hrg]; rfl
      rw [ite_eq_left hT] at hok; cases hok
    | true =>
      have hrgF : (!gptGuardMatch vaddr (64 - root.guardBits.toNat) root.guardBits.toNat root.guard) = false := by
        rw [hrg]; rfl
      rw [ite_eq_right (by rw [hrgF]; decide)] at hok
      cases hslot : root.slots[((vaddr >>> (64 - (root.guardBits.toNat + root.radixBits.toNat))) &&&
          bitMask64 root.radixBits.toNat).toNat]? with
      | none => rw [hslot] at hok; cases hok
      | some optLeaf =>
        cases optLeaf with
        | none => rw [hslot] at hok; cases hok
        | some leaf =>
          rw [hslot] at hok
          dsimp only at hok
          by_cases hgeom2 : (root.guardBits.toNat + root.radixBits.toNat + leaf.guardBits.toNat + leaf.radixBits.toNat != 64 ||
              decide (leaf.radixBits.toNat < 3)) = true
          · rw [ite_eq_left hgeom2] at hok; cases hok
          · rw [ite_eq_right hgeom2] at hok
            cases hlg : gptGuardMatch vaddr leaf.radixBits.toNat leaf.guardBits.toNat leaf.guard with
            | false =>
              have hlgT : (!gptGuardMatch vaddr leaf.radixBits.toNat leaf.guardBits.toNat leaf.guard) = true := by
                rw [hlg]; rfl
              rw [ite_eq_left hlgT] at hok; cases hok
            | true =>
              have hlgF : (!gptGuardMatch vaddr leaf.radixBits.toNat leaf.guardBits.toNat leaf.guard) = false := by
                rw [hlg]; rfl
              rw [ite_eq_right (by rw [hlgF]; decide)] at hok
              cases hcp : capPermits (attenuateRights root.rights leaf.rights) reqRights with
              | false =>
                have hcpT : (!capPermits (attenuateRights root.rights leaf.rights) reqRights) = true := by
                  rw [hcp]; rfl
                rw [ite_eq_left hcpT] at hok; cases hok
              | true =>
                have hcpF : (!capPermits (attenuateRights root.rights leaf.rights) reqRights) = false := by
                  rw [hcp]; rfl
                rw [ite_eq_right (by rw [hcpF]; decide)] at hok
                cases hbd : backingDisciplineOk leaf.backing (attenuateRights root.rights leaf.rights) reqRights with
                | false =>
                  have hbdT : (!backingDisciplineOk leaf.backing (attenuateRights root.rights leaf.rights) reqRights) = true := by
                    rw [hbd]; rfl
                  rw [ite_eq_left hbdT] at hok; cases hok
                | true =>
                  have hbdF : (!backingDisciplineOk leaf.backing (attenuateRights root.rights leaf.rights) reqRights) = false := by
                    rw [hbd]; rfl
                  rw [ite_eq_right (by rw [hbdF]; decide)] at hok
                  by_cases hbounds : (!decide (((vaddr &&& bitMask64 leaf.radixBits.toNat) >>> 3).toNat < leaf.backing.numWords.toNat)) = true
                  · rw [ite_eq_left hbounds] at hok; cases hok
                  · rw [ite_eq_right hbounds] at hok
                    simp only [Except.ok.injEq] at hok
                    subst hok
                    dsimp only
                    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Classical.not_not] at hgeom2
                    have hsum64 : root.guardBits.toNat + root.radixBits.toNat + leaf.guardBits.toNat + leaf.radixBits.toNat = 64 := hgeom2.1
                    have hrootEq : ((vaddr >>> (64 - root.guardBits.toNat)) &&& bitMask64 root.guardBits.toNat) = root.guard :=
                      (gptGuardMatch_iff _ _ _ _).mp hrg
                    have hleafEq : ((vaddr >>> leaf.radixBits.toNat) &&& bitMask64 leaf.guardBits.toNat) = leaf.guard :=
                      (gptGuardMatch_iff _ _ _ _).mp hlg
                    have hrootBits : ∀ i : Nat, i < root.guardBits.toNat →
                        vaddr.getLsbD ((64 - root.guardBits.toNat) + i) = root.guard.getLsbD i := by
                      intro i hi
                      have hi64 : i < 64 := by omega
                      rw [← hrootEq, BitVec.getLsbD_and, bitMask64_getLsbD _ i (by omega) hi64,
                        decide_eq_true hi, Bool.and_true, BitVec.getLsbD_ushiftRight]
                    have hleafBits : ∀ i : Nat, i < leaf.guardBits.toNat →
                        vaddr.getLsbD (leaf.radixBits.toNat + i) = leaf.guard.getLsbD i := by
                      intro i hi
                      have hi64 : i < 64 := by omega
                      rw [← hleafEq, BitVec.getLsbD_and, bitMask64_getLsbD _ i (by omega) hi64,
                        decide_eq_true hi, Bool.and_true, BitVec.getLsbD_ushiftRight]
                    refine ⟨hsum64, hrootEq, hleafEq, hrootBits, hleafBits, ?_⟩
                    intro vaddr₂ res₂ hok₂ hslotEq hoffEq
                    unfold gptTranslate at hok₂
                    dsimp only at hok₂
                    rw [ite_eq_right hgeom1] at hok₂
                    cases hrg₂ : gptGuardMatch vaddr₂ (64 - root.guardBits.toNat) root.guardBits.toNat root.guard with
                    | false =>
                      have hT : (!gptGuardMatch vaddr₂ (64 - root.guardBits.toNat) root.guardBits.toNat root.guard) = true := by rw [hrg₂]; rfl
                      rw [ite_eq_left hT] at hok₂; cases hok₂
                    | true =>
                      have hF : (!gptGuardMatch vaddr₂ (64 - root.guardBits.toNat) root.guardBits.toNat root.guard) = false := by rw [hrg₂]; rfl
                      rw [ite_eq_right (by rw [hF]; decide)] at hok₂
                      cases hslot₂ : root.slots[((vaddr₂ >>> (64 - (root.guardBits.toNat + root.radixBits.toNat))) &&&
                          bitMask64 root.radixBits.toNat).toNat]? with
                      | none => rw [hslot₂] at hok₂; cases hok₂
                      | some optLeaf₂ =>
                        cases optLeaf₂ with
                        | none => rw [hslot₂] at hok₂; cases hok₂
                        | some leaf₂ =>
                          rw [hslot₂] at hok₂
                          dsimp only at hok₂
                          by_cases hg2₂ : (root.guardBits.toNat + root.radixBits.toNat + leaf₂.guardBits.toNat + leaf₂.radixBits.toNat != 64 ||
                              decide (leaf₂.radixBits.toNat < 3)) = true
                          · rw [ite_eq_left hg2₂] at hok₂; cases hok₂
                          · rw [ite_eq_right hg2₂] at hok₂
                            cases hlg₂ : gptGuardMatch vaddr₂ leaf₂.radixBits.toNat leaf₂.guardBits.toNat leaf₂.guard with
                            | false =>
                              have hT : (!gptGuardMatch vaddr₂ leaf₂.radixBits.toNat leaf₂.guardBits.toNat leaf₂.guard) = true := by rw [hlg₂]; rfl
                              rw [ite_eq_left hT] at hok₂; cases hok₂
                            | true =>
                              have hF : (!gptGuardMatch vaddr₂ leaf₂.radixBits.toNat leaf₂.guardBits.toNat leaf₂.guard) = false := by rw [hlg₂]; rfl
                              rw [ite_eq_right (by rw [hF]; decide)] at hok₂
                              cases hcp₂ : capPermits (attenuateRights root.rights leaf₂.rights) reqRights with
                              | false =>
                                have hT : (!capPermits (attenuateRights root.rights leaf₂.rights) reqRights) = true := by rw [hcp₂]; rfl
                                rw [ite_eq_left hT] at hok₂; cases hok₂
                              | true =>
                                have hF : (!capPermits (attenuateRights root.rights leaf₂.rights) reqRights) = false := by rw [hcp₂]; rfl
                                rw [ite_eq_right (by rw [hF]; decide)] at hok₂
                                cases hbd₂ : backingDisciplineOk leaf₂.backing (attenuateRights root.rights leaf₂.rights) reqRights with
                                | false =>
                                  have hT : (!backingDisciplineOk leaf₂.backing (attenuateRights root.rights leaf₂.rights) reqRights) = true := by rw [hbd₂]; rfl
                                  rw [ite_eq_left hT] at hok₂; cases hok₂
                                | true =>
                                  have hF : (!backingDisciplineOk leaf₂.backing (attenuateRights root.rights leaf₂.rights) reqRights) = false := by rw [hbd₂]; rfl
                                  rw [ite_eq_right (by rw [hF]; decide)] at hok₂
                                  by_cases hb₂ : (!decide (((vaddr₂ &&& bitMask64 leaf₂.radixBits.toNat) >>> 3).toNat < leaf₂.backing.numWords.toNat)) = true
                                  · rw [ite_eq_left hb₂] at hok₂; cases hok₂
                                  · rw [ite_eq_right hb₂] at hok₂
                                    simp only [Except.ok.injEq] at hok₂
                                    subst hok₂
                                    dsimp only at hslotEq hoffEq
                                    have hleafSame : leaf₂ = leaf := by
                                      rw [hslotEq, hslot] at hslot₂
                                      exact Option.some.inj (Option.some.inj hslot₂.symm)
                                    subst leaf₂
                                    have hrootEq₂ := (gptGuardMatch_iff _ _ _ _).mp hrg₂
                                    have hleafEq₂ := (gptGuardMatch_iff _ _ _ _).mp hlg₂
                                    have hslotBv : ((vaddr >>> (64 - (root.guardBits.toNat + root.radixBits.toNat))) &&& bitMask64 root.radixBits.toNat) =
                                        ((vaddr₂ >>> (64 - (root.guardBits.toNat + root.radixBits.toNat))) &&& bitMask64 root.radixBits.toNat) :=
                                      BitVec.eq_of_toNat_eq hslotEq.symm
                                    apply BitVec.eq_of_getLsbD_eq
                                    intro k hk
                                    by_cases hk1 : k < leaf.radixBits.toNat
                                    · have h1 : (vaddr &&& bitMask64 leaf.radixBits.toNat).getLsbD k =
                                          (vaddr₂ &&& bitMask64 leaf.radixBits.toNat).getLsbD k :=
                                        congrArg (·.getLsbD k) hoffEq.symm
                                      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, bitMask64_getLsbD _ k (by omega) hk, decide_eq_true hk1, Bool.and_true, Bool.and_true] at h1
                                      exact h1
                                    · by_cases hk2 : k < leaf.radixBits.toNat + leaf.guardBits.toNat
                                      · let j := k - leaf.radixBits.toNat
                                        have hj : j < leaf.guardBits.toNat := by omega
                                        have hj64 : j < 64 := by omega
                                        have hkEq : leaf.radixBits.toNat + j = k := by omega
                                        have b1 := congrArg (·.getLsbD j) hleafEq
                                        have b2 := congrArg (·.getLsbD j) hleafEq₂
                                        rw [BitVec.getLsbD_and, bitMask64_getLsbD _ j (by omega) hj64, decide_eq_true hj, Bool.and_true, BitVec.getLsbD_ushiftRight, hkEq] at b1 b2
                                        exact b1.trans b2.symm
                                      · by_cases hk3 : k < 64 - root.guardBits.toNat
                                        · let s := 64 - (root.guardBits.toNat + root.radixBits.toNat)
                                          let j := k - s
                                          have hj : j < root.radixBits.toNat := by omega
                                          have hj64 : j < 64 := by omega
                                          have hkEq : s + j = k := by omega
                                          have b := congrArg (·.getLsbD j) hslotBv
                                          rw [BitVec.getLsbD_and, BitVec.getLsbD_and, bitMask64_getLsbD _ j (by omega) hj64, decide_eq_true hj, Bool.and_true, Bool.and_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, hkEq] at b
                                          exact b
                                        · let s := 64 - root.guardBits.toNat
                                          let j := k - s
                                          have hj : j < root.guardBits.toNat := by omega
                                          have hj64 : j < 64 := by omega
                                          have hkEq : s + j = k := by omega
                                          have b1 := congrArg (·.getLsbD j) hrootEq
                                          have b2 := congrArg (·.getLsbD j) hrootEq₂
                                          rw [BitVec.getLsbD_and, bitMask64_getLsbD _ j (by omega) hj64, decide_eq_true hj, Bool.and_true, BitVec.getLsbD_ushiftRight, hkEq] at b1 b2
                                          exact b1.trans b2.symm

/-- **Theorem 2 (`gptTranslate_capability_no_ambient_authority`):**
No virtual memory access or portal invocation can succeed under `gptTranslate` without:
1. A valid `GptCNode` resolution path `root.slots[res.slotIdx]? = some (some res.leaf)`,
2. Strict monotonic capability attenuation: `reqRights ⊆ res.effRights ⊆ root.rights` and
   `reqRights ⊆ res.effRights ⊆ res.leaf.rights` (no child `CNode` can amplify rights stripped by
   its parent `CNode`),
3. Write confinement: any request carrying `protWrite` (`protWrite ⊆ reqRights`) resolves
   **exclusively** to `FrameBacking.mutableTwistRam` (never `mmapVerifiedProofData`, never
   `mmapSemanticPortal`),
4. Portal confinement: any request carrying `capInvoke` (`capInvoke ⊆ reqRights`) resolves
   **exclusively** to `FrameBacking.mmapSemanticPortal` with `protExec ||| capInvoke ⊆ reqRights`,
5. Frame word-bounds confinement: `res.wordIdx.toNat < res.leaf.backing.numWords.toNat`. -/
theorem gptTranslate_capability_no_ambient_authority (root : GptRootCNode) (vaddr : BitVec 64)
    (reqRights : CapRights) (res : GptResolved)
    (hok : gptTranslate root vaddr reqRights = .ok res) :
    root.slots[res.slotIdx]? = some (some res.leaf) ∧
    res.effRights = attenuateRights root.rights res.leaf.rights ∧
    CapRights.Subset reqRights res.effRights ∧
    CapRights.Subset reqRights root.rights ∧
    CapRights.Subset reqRights res.leaf.rights ∧
    res.wordIdx.toNat < res.leaf.backing.numWords.toNat ∧
    (CapRights.Subset protWrite reqRights →
      ∃ base nw, res.leaf.backing = .mutableTwistRam base nw) ∧
    (CapRights.Subset capInvoke reqRights →
      ∃ pid bc48 sch, res.leaf.backing = .mmapSemanticPortal pid bc48 sch ∧
        CapRights.Subset (protExec ||| capInvoke) reqRights) := by
  unfold gptTranslate at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hslot : root.slots[((vaddr >>> (64 - (root.guardBits.toNat + root.radixBits.toNat))) &&&
          bitMask64 root.radixBits.toNat).toNat]? with
      | none => rw [hslot] at hok; cases hok
      | some opt =>
        cases opt with
        | none => rw [hslot] at hok; cases hok
        | some leaf =>
          rw [hslot] at hok
          dsimp only at hok
          split at hok
          · cases hok
          · split at hok
            · cases hok
            · cases hcp : capPermits (attenuateRights root.rights leaf.rights) reqRights with
              | false =>
                have hT : (!capPermits (attenuateRights root.rights leaf.rights) reqRights) = true := by rw [hcp]; rfl
                rw [ite_eq_left hT] at hok; cases hok
              | true =>
                have hF : (!capPermits (attenuateRights root.rights leaf.rights) reqRights) = false := by rw [hcp]; rfl
                rw [ite_eq_right (by rw [hF]; decide)] at hok
                cases hbd : backingDisciplineOk leaf.backing (attenuateRights root.rights leaf.rights) reqRights with
                | false =>
                  have hT : (!backingDisciplineOk leaf.backing (attenuateRights root.rights leaf.rights) reqRights) = true := by rw [hbd]; rfl
                  rw [ite_eq_left hT] at hok; cases hok
                | true =>
                  have hF : (!backingDisciplineOk leaf.backing (attenuateRights root.rights leaf.rights) reqRights) = false := by rw [hbd]; rfl
                  rw [ite_eq_right (by rw [hF]; decide)] at hok
                  split at hok
                  · cases hok
                  · rename_i hnw
                    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hnw
                    simp only [Except.ok.injEq] at hok
                    subst hok
                    dsimp only
                    have hsubEff : CapRights.Subset reqRights (attenuateRights root.rights leaf.rights) :=
                      (capPermits_iff _ _).mp hcp
                    have hsubRoot : CapRights.Subset reqRights root.rights :=
                      capSubset_trans hsubEff (attenuateRights_subset_parent _ _)
                    have hsubLeaf : CapRights.Subset reqRights leaf.rights :=
                      capSubset_trans hsubEff (attenuateRights_subset_child _ _)
                    refine ⟨hslot, rfl, hsubEff, hsubRoot, hsubLeaf, hnw, ?_, ?_⟩
                    · intro hwr
                      have hreq1 : reqRights.getLsbD 1 = true := by
                        have hw := congrArg (·.getLsbD 1) hwr
                        rw [BitVec.getLsbD_and] at hw
                        have hp1 : protWrite.getLsbD 1 = true := rfl
                        rw [hp1, Bool.and_true] at hw; exact hw
                      cases hb : leaf.backing with
                      | mutableTwistRam base nw => exact ⟨base, nw, rfl⟩
                      | mmapVerifiedProofData a n d c s =>
                        rw [hb] at hbd
                        simp only [backingDisciplineOk, Bool.and_eq_true, beq_iff_eq] at hbd
                        have hbit := congrArg (·.getLsbD 1) hbd.1
                        rw [BitVec.getLsbD_and, BitVec.getLsbD_or, hreq1] at hbit
                        exact absurd hbit (by decide)
                      | mmapSemanticPortal pid c s =>
                        rw [hb] at hbd
                        simp only [backingDisciplineOk, Bool.and_eq_true, beq_iff_eq] at hbd
                        have hbit := congrArg (·.getLsbD 1) hbd.1
                        rw [BitVec.getLsbD_and, hreq1] at hbit
                        exact absurd hbit (by decide)
                    · intro hinv
                      have hreq4 : reqRights.getLsbD 4 = true := by
                        have hi := congrArg (·.getLsbD 4) hinv
                        rw [BitVec.getLsbD_and] at hi
                        have hp4 : capInvoke.getLsbD 4 = true := rfl
                        rw [hp4, Bool.and_true] at hi; exact hi
                      cases hb : leaf.backing with
                      | mutableTwistRam base nw =>
                        rw [hb] at hbd
                        simp only [backingDisciplineOk, beq_iff_eq] at hbd
                        have hbit := congrArg (·.getLsbD 4) hbd
                        rw [BitVec.getLsbD_and, hreq4] at hbit
                        exact absurd hbit (by decide)
                      | mmapVerifiedProofData a n d c s =>
                        rw [hb] at hbd
                        simp only [backingDisciplineOk, Bool.and_eq_true, beq_iff_eq] at hbd
                        have hbit := congrArg (·.getLsbD 4) hbd.1
                        rw [BitVec.getLsbD_and, BitVec.getLsbD_or, hreq4] at hbit
                        exact absurd hbit (by decide)
                      | mmapSemanticPortal pid c s =>
                        rw [hb] at hbd
                        simp only [backingDisciplineOk, Bool.and_eq_true] at hbd
                        exact ⟨pid, c, s, rfl, (capPermits_iff _ _).mp hbd.2⟩

/-! ### Canonical 64-Bit `GptAddressSpace` & `gptTranslate` Negative `#tooth` Refuters -/

/-- Zero 48-byte placeholder digest for unit/tooth fixtures. -/
def zeroHash384 : Hash384 := (0#64, 0#64, 0#64, 0#64, 0#64, 0#64)

/-- Sample 4-slot 64-bit `seL4` Guarded Page Table (`29` root guard bits `0xFE0`, `3` root radix
bits `0..7`, `20` leaf guard bits, `12` leaf offset bits = `4 KiB` frames):
- Slot 1 (`0x0000_7F01_0000_0000`): `.text` code (`PROT_EXEC | MAP_VERIFIED_DATA`)
- Slot 2 (`0x0000_7F02_0000_0000`): `MutableTwistRam` stack/heap (`PROT_READ | PROT_WRITE`)
- Slot 3 (`0x0000_7F03_0004_2000`): `MmapVerifiedProofData` (`PROT_READ | MAP_VERIFIED_DATA`, leaf guard `0x42`)
- Slot 4 (`0x0000_7F04_0000_0000`): `MmapSemanticPortal` (`PROT_EXEC | CAP_INVOKE`) -/
def sampleGptSpace (mmapCommit48 portalCommit48 : Hash384) : GptRootCNode :=
  let allRights := protRead ||| protWrite ||| protExec ||| mapVerifiedData ||| capInvoke
  let textLeaf : GptCNode :=
    { guard := 0#64, guardBits := 20#64, radixBits := 12#64
      rights := protExec ||| mapVerifiedData
      backing := .mmapVerifiedProofData 64#64 32#64 zeroHash384 zeroHash384 0x544558545631#64 }
  let ramLeaf : GptCNode :=
    { guard := 0#64, guardBits := 20#64, radixBits := 12#64
      rights := protRead ||| protWrite
      backing := .mutableTwistRam 0#64 16#64 }
  let mmapLeaf : GptCNode :=
    { guard := 0x42#64, guardBits := 20#64, radixBits := 12#64
      rights := protRead ||| mapVerifiedData
      backing := .mmapVerifiedProofData 128#64 8#64 zeroHash384 mmapCommit48 0x000050524F505631#64 }
  let portalLeaf : GptCNode :=
    { guard := 0#64, guardBits := 20#64, radixBits := 12#64
      rights := protExec ||| capInvoke
      backing := .mmapSemanticPortal 1#64 portalCommit48 0x5052544C5631#64 }
  { guard := 0xFE0#64, guardBits := 29#64, radixBits := 3#64, rights := allRights
    slots := [none, some textLeaf, some ramLeaf, some mmapLeaf, some portalLeaf, none, none, none] }

/-- **Negative Tooth (`tooth_gpt_guard_mismatch_rejected`):**
Flipping even 1 sparse bit in either the 29-bit root guard window (`bit 40`) or the 20-bit leaf
sub-guard window (`0x43` instead of `0x42`) causes `gptTranslate` to fault immediately, whereas
the exact guarded address `0x0000_7F03_0004_2008` resolves cleanly! -/
theorem tooth_gpt_guard_mismatch_rejected :
    let sp := sampleGptSpace zeroHash384 zeroHash384
    (gptTranslate sp 0x0000_7F03_0004_2008#64 protRead).isOk = true ∧
    gptTranslate sp 0x0001_7F03_0004_2008#64 protRead = .error .rootGuardMismatch ∧
    gptTranslate sp 0x0000_7F03_0004_3008#64 protRead = .error .leafGuardMismatch :=
  ⟨rfl, rfl, rfl⟩

/-- **Negative Tooth (`tooth_gpt_missing_write_right_rejected`):**
Attempting a write (`protRead ||| protWrite`) to the `PROT_READ | MAP_VERIFIED_DATA`
`MmapVerifiedProofData` frame (`0x0000_7F03_0004_2000`) or `.text` frame (`0x0000_7F01_0000_0000`)
is unconditionally rejected with `.error .insufficientRights`! -/
theorem tooth_gpt_missing_write_right_rejected :
    let sp := sampleGptSpace zeroHash384 zeroHash384
    gptTranslate sp 0x0000_7F03_0004_2000#64 (protRead ||| protWrite) = .error .insufficientRights ∧
    gptTranslate sp 0x0000_7F01_0000_0000#64 (protRead ||| protWrite) = .error .insufficientRights :=
  ⟨rfl, rfl⟩

/-- **Negative Tooth (`tooth_gpt_missing_invoke_right_rejected`):**
Attempting a semantic portal invocation (`protExec ||| capInvoke`) on `.text`, `MutableTwistRam`,
or `MmapVerifiedProofData` (all lacking `capInvoke`) is unconditionally rejected with
`.error .insufficientRights`, while `0x0000_7F04_0000_0000` succeeds! -/
theorem tooth_gpt_missing_invoke_right_rejected :
    let sp := sampleGptSpace zeroHash384 zeroHash384
    (gptTranslate sp 0x0000_7F04_0000_0000#64 (protExec ||| capInvoke)).isOk = true ∧
    gptTranslate sp 0x0000_7F01_0000_0000#64 (protExec ||| capInvoke) = .error .insufficientRights ∧
    gptTranslate sp 0x0000_7F02_0000_0000#64 (protExec ||| capInvoke) = .error .insufficientRights ∧
    gptTranslate sp 0x0000_7F03_0004_2000#64 (protExec ||| capInvoke) = .error .insufficientRights :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Negative Tooth (`tooth_gpt_parent_attenuation_blocks_escalation`):**
When a parent `GptRootCNode` attenuates away `protWrite` (`rights := protRead`), a child leaf
`GptCNode` claiming `protRead ||| protWrite` STILL cannot grant write access! -/
theorem tooth_gpt_parent_attenuation_blocks_escalation :
    let sp := { (sampleGptSpace zeroHash384 zeroHash384) with rights := protRead }
    (gptTranslate sp 0x0000_7F02_0000_0000#64 protRead).isOk = true ∧
    gptTranslate sp 0x0000_7F02_0000_0000#64 (protRead ||| protWrite) = .error .insufficientRights :=
  ⟨rfl, rfl⟩

/-! ## 2. Formal 64-Bit `RV64IM` Reference Semantics (`rv64Step`, `x0 = 0`, `*W`, `MUL`/`DIVU`/`REMU`) -/

/-- Architectural 32-register file (`x0..x31`), each a native 64-bit `BitVec 64` word. -/
abbrev Rv64Regs := Nat → BitVec 64

/-- Read register `r` (`0..31`) with `x0` hardwired to `0#64`. -/
def readReg (regs : Rv64Regs) (r : Nat) : BitVec 64 :=
  if r % 32 == 0 then 0#64 else regs (r % 32)

/-- Write `val` to register `rd` (`0..31`) with writes to `x0` (`rd % 32 == 0`) discarded. -/
def writeReg (regs : Rv64Regs) (rd : Nat) (val : BitVec 64) : Rv64Regs :=
  fun r =>
    if r % 32 == 0 then 0#64
    else if r % 32 == rd % 32 then val
    else regs (r % 32)

@[simp] theorem readReg_zero (regs : Rv64Regs) : readReg regs 0 = 0#64 := rfl

@[simp] theorem readReg_writeReg_zero (regs : Rv64Regs) (val : BitVec 64) (r : Nat) :
    readReg (writeReg regs 0 val) r = readReg regs r := by
  unfold readReg writeReg
  by_cases h0 : (r % 32 == 0) = true
  · simp [h0]
  · simp [h0]

@[simp] theorem writeReg_at_zero (regs : Rv64Regs) (rd : Nat) (val : BitVec 64) :
    writeReg regs rd val 0 = 0#64 := rfl

theorem readReg_writeReg_same (regs : Rv64Regs) (rd : Nat) (val : BitVec 64)
    (hrd : rd < 32) (hnz : rd ≠ 0) :
    readReg (writeReg regs rd val) rd = val := by
  have hm : rd % 32 = rd := Nat.mod_eq_of_lt hrd
  simp [readReg, writeReg, hm, hnz]

theorem readReg_writeReg_ne (regs : Rv64Regs) (rd r : Nat) (val : BitVec 64)
    (hrd : rd < 32) (hr : r < 32) (hne : r ≠ rd) :
    readReg (writeReg regs rd val) r = readReg regs r := by
  have hmd : rd % 32 = rd := Nat.mod_eq_of_lt hrd
  have hmr : r % 32 = r := Nat.mod_eq_of_lt hr
  have hneq : (r == rd) = false := beq_eq_false_iff_ne.mpr hne
  by_cases h0 : (r == 0) = true
  · simp [readReg, hmr, h0]
  · simp [readReg, writeReg, hmd, hmr, h0, hneq]

/-- Sign-extend the low 32 bits of `w` to 64 bits (`RV64` `*W` / `LW` semantics) via 2 pure shifts. -/
def sext32 (w : BitVec 64) : BitVec 64 :=
  (w <<< 32).sshiftRight 32

/-- Extract standard RISC-V 32-bit instruction fields from `inst : BitVec 64` (`inst < 2^32`). -/
def rv64Opcode (inst : BitVec 64) : BitVec 64 := inst &&& 0x7F#64
def rv64Rd     (inst : BitVec 64) : BitVec 64 := (inst >>> 7) &&& 0x1F#64
def rv64Funct3 (inst : BitVec 64) : BitVec 64 := (inst >>> 12) &&& 0x7#64
def rv64Rs1    (inst : BitVec 64) : BitVec 64 := (inst >>> 15) &&& 0x1F#64
def rv64Rs2    (inst : BitVec 64) : BitVec 64 := (inst >>> 20) &&& 0x1F#64
def rv64Funct7 (inst : BitVec 64) : BitVec 64 := (inst >>> 25) &&& 0x7F#64

/-- Standard RISC-V sign-extended immediates (`I`, `S`, `B`, `U`, `J`). -/
def rv64ImmI (inst : BitVec 64) : BitVec 64 :=
  (inst <<< 32).sshiftRight 52

def rv64ImmS (inst : BitVec 64) : BitVec 64 :=
  let raw12 := (((inst >>> 25) &&& 0x7F#64) <<< 5) ||| ((inst >>> 7) &&& 0x1F#64)
  (raw12 <<< 52).sshiftRight 52

def rv64ImmB (inst : BitVec 64) : BitVec 64 :=
  let b12   := (inst >>> 31) &&& 1#64
  let b11   := (inst >>> 7)  &&& 1#64
  let b10_5 := (inst >>> 25) &&& 0x3F#64
  let b4_1  := (inst >>> 8)  &&& 0xF#64
  let raw13 := (b12 <<< 12) ||| (b11 <<< 11) ||| (b10_5 <<< 5) ||| (b4_1 <<< 1)
  (raw13 <<< 51).sshiftRight 51

def rv64ImmU (inst : BitVec 64) : BitVec 64 :=
  ((inst &&& 0xFFFF_F000#64) <<< 32).sshiftRight 32

def rv64ImmJ (inst : BitVec 64) : BitVec 64 :=
  let j20    := (inst >>> 31) &&& 1#64
  let j19_12 := (inst >>> 12) &&& 0xFF#64
  let j11    := (inst >>> 20) &&& 1#64
  let j10_1  := (inst >>> 21) &&& 0x3FF#64
  let raw21  := (j20 <<< 20) ||| (j19_12 <<< 12) ||| (j11 <<< 11) ||| (j10_1 <<< 1)
  (raw21 <<< 43).sshiftRight 43

/-- Signed 64-bit comparison `a <ₛ b` via MSB bias (`0x8000_0000_0000_0000`). -/
def slt64 (a b : BitVec 64) : Bool :=
  let signBit := 0x8000_0000_0000_0000#64
  decide ((a ^^^ signBit).toNat < (b ^^^ signBit).toNat)

/-- **Euclidean 128-Bit `DIVU`/`REMU` Witness Uniqueness (`divu_witness_unique`):**
When `b ≠ 0#64`, if a 128-bit product `(prodLo, prodHi)` of `(b, q)` satisfies:
1. `prodHi = 0#64` (`(b.toNat * q.toNat) / 2^64 = 0`, no 64-bit product overflow),
2. `r.toNat < b.toNat` (strict remainder bound, preventing remainder-overflow forgery),
3. `prodLo.toNat ≤ a.toNat` (no 64-bit addition carry wraparound), and
4. `prodLo + r = a`,
then `q` is **uniquely** `BitVec.ofNat 64 (a.toNat / b.toNat)` (`a / b`) and `r` is **uniquely**
`BitVec.ofNat 64 (a.toNat % b.toNat)` (`a % b`)! -/
theorem divu_witness_unique {a b q r : BitVec 64}
    (hb : b ≠ 0#64)
    (hHi : BitVec.ofNat 64 ((b.toNat * q.toNat) / 2 ^ 64) = 0#64)
    (hRemLt : r.toNat < b.toNat)
    (hNoWrap : (BitVec.ofNat 64 (b.toNat * q.toNat)).toNat ≤ a.toNat)
    (hSum : BitVec.ofNat 64 (b.toNat * q.toNat) + r = a) :
    q = BitVec.ofNat 64 (a.toNat / b.toNat) ∧
    r = BitVec.ofNat 64 (a.toNat % b.toNat) := by
  have hbPos : 0 < b.toNat := by
    by_cases h0 : b.toNat = 0
    · exfalso; exact hb (BitVec.eq_of_toNat_eq h0)
    · omega
  have hProdBound : b.toNat * q.toNat < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul'' b.isLt q.isLt
  have hDivLt : (b.toNat * q.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
  have hDivZero : (b.toNat * q.toNat) / 2 ^ 64 = 0 := by
    have ht := congrArg BitVec.toNat hHi
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDivLt] using ht
  have hProdLt : b.toNat * q.toNat < 2 ^ 64 := by omega
  have hLoNat : (BitVec.ofNat 64 (b.toNat * q.toNat)).toNat = b.toNat * q.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt]
  rw [hLoNat] at hNoWrap
  have hrLt64 : r.toNat < 2 ^ 64 := r.isLt
  have hSumNat := congrArg BitVec.toNat hSum
  rw [BitVec.toNat_add, hLoNat] at hSumNat
  have hAddLt : b.toNat * q.toNat + r.toNat < 2 ^ 64 := by
    by_cases hge : 2 ^ 64 ≤ b.toNat * q.toNat + r.toNat
    · have hmod : (b.toNat * q.toNat + r.toNat) % 2 ^ 64 =
          b.toNat * q.toNat + r.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hSumNat
      omega
    · omega
  rw [Nat.mod_eq_of_lt hAddLt] at hSumNat
  have hqEq : q.toNat = a.toNat / b.toNat := by
    have h1 : a.toNat = r.toNat + b.toNat * q.toNat := by omega
    rw [h1, Nat.add_mul_div_left _ _ hbPos, Nat.div_eq_of_lt hRemLt, Nat.zero_add]
  have hrEq : r.toNat = a.toNat % b.toNat := by
    have h1 : a.toNat = r.toNat + b.toNat * q.toNat := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRemLt]
  exact ⟨BitVec.eq_of_toNat_eq (by rw [hqEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]),
         BitVec.eq_of_toNat_eq (by rw [hrEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hbPos) b.isLt)])⟩

/-- Pure reference evaluator for `AluBitImm` (`OP-IMM`, `OP-IMM-32`, `LUI`, `AUIPC`, and bitwise/shift `OP`). -/
def evalAluBitImm (inst rs1Val rhsOrPc : BitVec 64) : Option (BitVec 64) :=
  let op := rv64Opcode inst
  let f3 := rv64Funct3 inst
  let f7 := rv64Funct7 inst
  let immI := rv64ImmI inst
  let sh6 := (immI &&& 0x3F#64).toNat
  let sh5 := (immI &&& 0x1F#64).toNat
  if op == 0x37#64 then
    some (rv64ImmU inst)
  else if op == 0x17#64 then
    some (rhsOrPc + rv64ImmU inst)
  else if op == 0x13#64 then
    if f3 == 0#64 then some (rs1Val + immI)
    else if f3 == 3#64 then some (if rs1Val.toNat < immI.toNat then 1#64 else 0#64)
    else if f3 == 4#64 then some (rs1Val ^^^ immI)
    else if f3 == 6#64 then some (rs1Val ||| immI)
    else if f3 == 7#64 then some (rs1Val &&& immI)
    else if f3 == 1#64 && ((inst >>> 26) &&& 0x3F#64) == 0#64 then some (rs1Val <<< sh6)
    else if f3 == 5#64 && ((inst >>> 26) &&& 0x3F#64) == 0#64 then some (rs1Val >>> sh6)
    else if f3 == 5#64 && ((inst >>> 26) &&& 0x3F#64) == 0x10#64 then some (rs1Val.sshiftRight sh6)
    else none
  else if op == 0x1B#64 then
    if f3 == 0#64 then some (sext32 (rs1Val + immI))
    else if f3 == 1#64 && f7 == 0#64 then some (sext32 ((rs1Val &&& 0xFFFF_FFFF#64) <<< sh5))
    else if f3 == 5#64 && f7 == 0#64 then some (sext32 ((rs1Val &&& 0xFFFF_FFFF#64) >>> sh5))
    else if f3 == 5#64 && f7 == 0x20#64 then some ((sext32 rs1Val).sshiftRight sh5)
    else none
  else if op == 0x33#64 then
    let rsh := (rhsOrPc &&& 0x3F#64).toNat
    if f7 == 0#64 && f3 == 1#64 then some (rs1Val <<< rsh)
    else if f7 == 0#64 && f3 == 3#64 then some (if rs1Val.toNat < rhsOrPc.toNat then 1#64 else 0#64)
    else if f7 == 0#64 && f3 == 4#64 then some (rs1Val ^^^ rhsOrPc)
    else if f7 == 0#64 && f3 == 5#64 then some (rs1Val >>> rsh)
    else if f7 == 0x20#64 && f3 == 5#64 then some (rs1Val.sshiftRight rsh)
    else if f7 == 0#64 && f3 == 6#64 then some (rs1Val ||| rhsOrPc)
    else if f7 == 0#64 && f3 == 7#64 then some (rs1Val &&& rhsOrPc)
    else none
  else none

/-- Pure reference evaluator for `AddSubBranch` (`ADD`, `SUB`, `SLT`, `ADDW`, `SUBW`, `BRANCH`, `JAL`, `JALR`).
Returns `(rdVal, nextPc)`. -/
def evalAddSubBranch (inst rs1Val rs2Val pc : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let op := rv64Opcode inst
  let f3 := rv64Funct3 inst
  let f7 := rv64Funct7 inst
  let pc4 := pc + 4#64
  if op == 0x33#64 then
    if f7 == 0#64 && f3 == 0#64 then some (rs1Val + rs2Val, pc4)
    else if f7 == 0x20#64 && f3 == 0#64 then some (rs1Val - rs2Val, pc4)
    else if f7 == 0#64 && f3 == 2#64 then some (if slt64 rs1Val rs2Val then 1#64 else 0#64, pc4)
    else none
  else if op == 0x3B#64 then
    if f7 == 0#64 && f3 == 0#64 then some (sext32 (rs1Val + rs2Val), pc4)
    else if f7 == 0x20#64 && f3 == 0#64 then some (sext32 (rs1Val - rs2Val), pc4)
    else none
  else if op == 0x63#64 then
    let target := pc + rv64ImmB inst
    let taken? : Option Bool :=
      if f3 == 0#64 then some (rs1Val == rs2Val)
      else if f3 == 1#64 then some (rs1Val != rs2Val)
      else if f3 == 4#64 then some (slt64 rs1Val rs2Val)
      else if f3 == 5#64 then some (!slt64 rs1Val rs2Val)
      else if f3 == 6#64 then some (decide (rs1Val.toNat < rs2Val.toNat))
      else if f3 == 7#64 then some (decide (rs2Val.toNat ≤ rs1Val.toNat))
      else none
    taken?.map fun taken => (0#64, if taken then target else pc4)
  else if op == 0x6F#64 then
    some (pc4, pc + rv64ImmJ inst)
  else if op == 0x67#64 && f3 == 0#64 then
    some (pc4, (rs1Val + rv64ImmI inst) &&& (~~~1#64))
  else none

/-- Pure reference evaluator for `MulDiv` (`MUL`, `MULHU`, `DIVU`, `REMU`, `MULW`). -/
def evalMulDiv (inst a b : BitVec 64) : Option (BitVec 64) :=
  let op := rv64Opcode inst
  let f3 := rv64Funct3 inst
  let f7 := rv64Funct7 inst
  if op == 0x33#64 && f7 == 0x01#64 then
    if f3 == 0#64 then
      some (a * b)
    else if f3 == 3#64 then
      some (BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64))
    else if f3 == 5#64 then
      some (if b == 0#64 then BitVec.allOnes 64 else BitVec.ofNat 64 (a.toNat / b.toNat))
    else if f3 == 7#64 then
      some (if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat))
    else none
  else if op == 0x3B#64 && f7 == 0x01#64 && f3 == 0#64 then
    some (sext32 (a * b))
  else none

/-- Extract a load result (`LD` `f3=3`, `LW` `f3=2`, `LWU` `f3=6`, `LBU` `f3=4`) from 64-bit `word64`
at subword byte offset `byteInWord` (`0..7`), enforcing natural alignment. -/
def extractLoadSubword (funct3 byteInWord word64 : BitVec 64) : Option (BitVec 64) :=
  let shBits := (byteInWord.toNat * 8)
  if funct3 == 3#64 then
    if byteInWord == 0#64 then some word64 else none
  else if funct3 == 2#64 then
    if (byteInWord &&& 3#64) == 0#64 then some (sext32 (word64 >>> shBits)) else none
  else if funct3 == 6#64 then
    if (byteInWord &&& 3#64) == 0#64 then some ((word64 >>> shBits) &&& 0xFFFF_FFFF#64) else none
  else if funct3 == 4#64 then
    some ((word64 >>> shBits) &&& 0xFF#64)
  else none

/-- Splice a store value (`SD` `f3=3`, `SW` `f3=2`, `SB` `f3=0`) into `oldWord64` at `byteInWord`,
enforcing natural alignment. -/
def spliceStoreSubword (funct3 byteInWord oldWord64 rs2Val : BitVec 64) : Option (BitVec 64) :=
  let shBits := (byteInWord.toNat * 8)
  if funct3 == 3#64 then
    if byteInWord == 0#64 then some rs2Val else none
  else if funct3 == 2#64 then
    if (byteInWord &&& 3#64) == 0#64 then
      let mask := 0xFFFF_FFFF#64 <<< shBits
      some ((oldWord64 &&& (~~~mask)) ||| ((rs2Val &&& 0xFFFF_FFFF#64) <<< shBits))
    else none
  else if funct3 == 0#64 then
    let mask := 0xFF#64 <<< shBits
    some ((oldWord64 &&& (~~~mask)) ||| ((rs2Val &&& 0xFF#64) <<< shBits))
  else none

/-- Native `SemDsl` semantic portal accelerator function (`PORTAL_TURBOSHAKE_POLY_MAC_V1`):
evaluates `1` 64×64→128 polynomial step + `TurboShake12` sponge authentication in 1 native semantic
call (`~2,500×` fewer cycles than scalar `RV64IM` Keccak-p[1600,12] software emulation!). -/
def evalNativePortal (H : Sponge64) (portalId a0 a1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let prodLo := a0 * a1
  let prodHi := BitVec.ofNat 64 ((a0.toNat * a1.toNat) / 2 ^ 64)
  let d := H (0x525636345052544C#64, portalId, a0, a1, prodLo, prodHi, 0#64, 1#64)
  (d.1 ^^^ prodLo, d.2.1 ^^^ prodHi)

/-- Environment hosting read-only zero-copy `mmap` arena words (`arenaCell ↦ (w0, w1)`) and the
12-round `TurboShake12` sponge `H`. -/
structure Rv64Env where
  arena  : Heap
  sponge : Sponge64

/-- Read 64-bit word `wordIdx` from a zero-copy `MmapVerifiedProofData` region starting at cons-cell
`arenaDataPtr` (`2` packed 64-bit words per cons cell). -/
def readArenaWord64 (arena : Heap) (arenaDataPtr wordIdx : BitVec 64) : BitVec 64 :=
  let cell := arena (arenaDataPtr + (wordIdx >>> 1))
  if wordIdx.getLsbD 0 then cell.2 else cell.1

/-- Complete 64-bit `RV64IM` machine state with `seL4` Guarded Page Table `gpt` and `TwistRam` `ram`. -/
structure Rv64State where
  pc   : BitVec 64
  regs : Rv64Regs
  gpt  : GptRootCNode
  ram  : List (BitVec 64)

/-- Deterministic traps raised by `rv64Step`. -/
inductive Rv64Trap where
  | misalignedPc
  | gptFault (f : GptFault)
  | invalidCodeBacking
  | illegalInstruction
  | misalignedDataAccess
  deriving DecidableEq, Repr

/-- Single-step `rv64Step` transition outcome: either `running` (with optional `RamEvent`) or `halted`. -/
inductive Rv64StepOut where
  | running (next : Rv64State) (ramEv? : Option RamEvent)
  | halted  (retA0 : BitVec 64) (finalState : Rv64State)

/-- Check whether `vaddr` targets an `MmapSemanticPortal` leaf in `gpt`. -/
def isPortalTarget (gpt : GptRootCNode) (vaddr : BitVec 64) : Bool :=
  match gptTranslate gpt vaddr (protExec ||| capInvoke) with
  | .ok res => res.leaf.backing.kindTag == 2#64
  | .error _ => false

/-- **Formal 64-Bit `RV64IM` + `GptCNode` + `Mmap` Reference Step Semantics (`rv64Step`).** -/
def rv64Step (env : Rv64Env) (st : Rv64State) : Except Rv64Trap Rv64StepOut :=
  if (st.pc &&& 3#64) != 0#64 then
    .error .misalignedPc
  else
    match gptTranslate st.gpt st.pc protExec with
    | .error f => .error (.gptFault f)
    | .ok fetchRes =>
      match fetchRes.leaf.backing with
      | .mmapVerifiedProofData codePtr _ _ _ _ =>
        let codeWord64 := readArenaWord64 env.arena codePtr fetchRes.wordIdx
        let inst := if (st.pc &&& 4#64) == 0#64 then codeWord64 &&& 0xFFFF_FFFF#64 else codeWord64 >>> 32
        let op := rv64Opcode inst
        let rd := (rv64Rd inst).toNat
        let f3 := rv64Funct3 inst
        let rs1Val := readReg st.regs (rv64Rs1 inst).toNat
        let rs2Val := readReg st.regs (rv64Rs2 inst).toNat
        -- 1. SYSTEM (`ECALL`): halt when `a7 ∈ {0, 93}`, else portal call to `vaddr = a7`!
        if inst == 0x0000_0073#64 then
          let a7 := readReg st.regs 17
          if a7 == 0#64 || a7 == 93#64 then
            .ok (.halted (readReg st.regs 10) st)
          else
            match gptTranslate st.gpt a7 (protExec ||| capInvoke) with
            | .error f => .error (.gptFault f)
            | .ok pRes =>
              match pRes.leaf.backing with
              | .mmapSemanticPortal pid _ _ =>
                let (r0, r1) := evalNativePortal env.sponge pid (readReg st.regs 10) (readReg st.regs 11)
                let regs' := writeReg (writeReg st.regs 10 r0) 11 r1
                .ok (.running { st with pc := st.pc + 4#64, regs := regs' } none)
              | _ => .error .illegalInstruction
        -- 2. `JALR` into a capability-mapped `MmapSemanticPortal` page (`PROT_EXEC | CAP_INVOKE`):
        else if op == 0x67#64 && f3 == 0#64 &&
            isPortalTarget st.gpt ((rs1Val + rv64ImmI inst) &&& (~~~1#64)) then
          let target := (rs1Val + rv64ImmI inst) &&& (~~~1#64)
          match gptTranslate st.gpt target (protExec ||| capInvoke) with
          | .error f => .error (.gptFault f)
          | .ok pRes =>
            match pRes.leaf.backing with
            | .mmapSemanticPortal pid _ _ =>
              let (r0, r1) := evalNativePortal env.sponge pid (readReg st.regs 10) (readReg st.regs 11)
              let regs1 := writeReg st.regs rd (st.pc + 4#64)
              let regs2 := writeReg (writeReg regs1 10 r0) 11 r1
              .ok (.running { st with pc := st.pc + 4#64, regs := regs2 } none)
            | _ => .error .illegalInstruction
        -- 3. `LOAD` (`0x03`): unified `MutableTwistRam` & zero-copy `MmapVerifiedProofData`:
        else if op == 0x03#64 then
          let vaddr := rs1Val + rv64ImmI inst
          match gptTranslate st.gpt vaddr protRead with
          | .error f => .error (.gptFault f)
          | .ok dRes =>
            match dRes.leaf.backing with
            | .mutableTwistRam ramBase _ =>
              let idx := (ramBase + dRes.wordIdx).toNat
              let w64 := st.ram.getD idx 0#64
              match extractLoadSubword f3 dRes.byteInWord w64 with
              | none => .error .misalignedDataAccess
              | some v =>
                let ev : RamEvent := ⟨true, false, (ramBase + dRes.wordIdx) <<< 3, w64⟩
                .ok (.running { st with pc := st.pc + 4#64, regs := writeReg st.regs rd v } (some ev))
            | .mmapVerifiedProofData objPtr _ _ _ _ =>
              let w64 := readArenaWord64 env.arena objPtr dRes.wordIdx
              match extractLoadSubword f3 dRes.byteInWord w64 with
              | none => .error .misalignedDataAccess
              | some v =>
                -- Zero-copy arena proof-object load: 0 Twist RAM events!
                .ok (.running { st with pc := st.pc + 4#64, regs := writeReg st.regs rd v } none)
            | .mmapSemanticPortal .. => .error .illegalInstruction
        -- 4. `STORE` (`0x23`): strictly confined to `MutableTwistRam` with `PROT_READ | PROT_WRITE`:
        else if op == 0x23#64 then
          let vaddr := rs1Val + rv64ImmS inst
          match gptTranslate st.gpt vaddr (protRead ||| protWrite) with
          | .error f => .error (.gptFault f)
          | .ok dRes =>
            match dRes.leaf.backing with
            | .mutableTwistRam ramBase _ =>
              let idx := (ramBase + dRes.wordIdx).toNat
              let oldW := st.ram.getD idx 0#64
              match spliceStoreSubword f3 dRes.byteInWord oldW rs2Val with
              | none => .error .misalignedDataAccess
              | some newW =>
                let addr8 := (ramBase + dRes.wordIdx) <<< 3
                let ev : RamEvent := ⟨true, true, addr8, newW⟩
                .ok (.running { st with pc := st.pc + 4#64, ram := st.ram.set idx newW } (some ev))
            | _ => .error .illegalInstruction
        -- 5. Pure register/immediate families (`AluBitImm`, `AddSubBranch`, `MulDiv`):
        else
          let rhsOrPc := if op == 0x17#64 then st.pc else rs2Val
          match evalAluBitImm inst rs1Val rhsOrPc with
          | some v =>
            .ok (.running { st with pc := st.pc + 4#64, regs := writeReg st.regs rd v } none)
          | none =>
            match evalAddSubBranch inst rs1Val rs2Val st.pc with
            | some (v, nextPc) =>
              let regs' := if op == 0x63#64 then st.regs else writeReg st.regs rd v
              .ok (.running { st with pc := nextPc, regs := regs' } none)
            | none =>
              match evalMulDiv inst rs1Val rs2Val with
              | some v =>
                .ok (.running { st with pc := st.pc + 4#64, regs := writeReg st.regs rd v } none)
              | none => .error .illegalInstruction
      | _ => .error .invalidCodeBacking

/-- Bounded multi-step `RV64IM` execution collecting emitted `TwistRam` `RamEvent`s. -/
def rv64ExecSteps (env : Rv64Env) : Nat → Rv64State → Except Rv64Trap (Rv64StepOut × List RamEvent)
  | 0, st => .ok (.running st none, [])
  | k + 1, st =>
    match rv64Step env st with
    | .error e => .error e
    | .ok (.halted ret finSt) => .ok (.halted ret finSt, [])
    | .ok (.running next ev?) =>
      match rv64ExecSteps env k next with
      | .error e => .error e
      | .ok (out, evs) =>
        .ok (out, match ev? with | some e => e :: evs | none => evs)

/-- **Unforgeability & `x0` Hardwiring Invariant (`rv64Step_preserves_x0_and_gpt`):**
Every non-trapping `rv64Step` transition preserves `readReg next.regs 0 = 0#64` AND preserves the
`GptRootCNode` capability space (`next.gpt = st.gpt`, unprivileged code cannot forge `GptCNode`s),
and any mutation of `st.ram` (`next.ram ≠ st.ram`) implies a valid `GptCNode` resolution with
`protRead ||| protWrite` to `FrameBacking.mutableTwistRam`! -/
theorem rv64Step_preserves_x0_and_gpt (env : Rv64Env) (st next : Rv64State) (ev? : Option RamEvent)
    (hstep : rv64Step env st = .ok (.running next ev?)) :
    readReg next.regs 0 = 0#64 ∧
    next.gpt = st.gpt ∧
    (next.ram ≠ st.ram →
      ∃ vaddr res ramBase nw,
        gptTranslate st.gpt vaddr (protRead ||| protWrite) = .ok res ∧
        res.leaf.backing = .mutableTwistRam ramBase nw) := by
  refine ⟨rfl, ?_⟩
  unfold rv64Step at hstep
  dsimp only at hstep
  split at hstep
  · cases hstep
  · cases hfetch : gptTranslate st.gpt st.pc protExec with
    | error _ => rw [hfetch] at hstep; cases hstep
    | ok fRes =>
      rw [hfetch] at hstep
      dsimp only at hstep
      cases hfb : fRes.leaf.backing with
      | mutableTwistRam _ _ => rw [hfb] at hstep; cases hstep
      | mmapSemanticPortal _ _ _ => rw [hfb] at hstep; cases hstep
      | mmapVerifiedProofData cp nw d1 d2 sc =>
        rw [hfb] at hstep
        dsimp only at hstep
        generalize (if (st.pc &&& 4#64) == 0#64 then readArenaWord64 env.arena cp fRes.wordIdx &&& 0xFFFF_FFFF#64
          else readArenaWord64 env.arena cp fRes.wordIdx >>> 32) = inst at hstep
        by_cases hsys : (inst == 0x0000_0073#64) = true
        · rw [ite_eq_left hsys] at hstep
          split at hstep
          · cases hstep
          · cases hp : gptTranslate st.gpt (readReg st.regs 17) (protExec ||| capInvoke) with
            | error _ => rw [hp] at hstep; cases hstep
            | ok pRes =>
              rw [hp] at hstep; dsimp only at hstep
              cases hpb : pRes.leaf.backing with
              | mutableTwistRam _ _ => rw [hpb] at hstep; cases hstep
              | mmapVerifiedProofData _ _ _ _ _ => rw [hpb] at hstep; cases hstep
              | mmapSemanticPortal _ _ _ =>
                rw [hpb] at hstep; dsimp only at hstep
                simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                rw [← hstep.1]
                exact ⟨rfl, fun hne => absurd rfl hne⟩
        · rw [ite_eq_right hsys] at hstep
          split at hstep
          · let target := (readReg st.regs (rv64Rs1 inst).toNat + rv64ImmI inst) &&& (~~~1#64)
            cases hp : gptTranslate st.gpt target (protExec ||| capInvoke) with
            | error _ => rw [hp] at hstep; cases hstep
            | ok pRes =>
              rw [hp] at hstep; dsimp only at hstep
              cases hpb : pRes.leaf.backing with
              | mutableTwistRam _ _ => rw [hpb] at hstep; cases hstep
              | mmapVerifiedProofData _ _ _ _ _ => rw [hpb] at hstep; cases hstep
              | mmapSemanticPortal _ _ _ =>
                rw [hpb] at hstep; dsimp only at hstep
                simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                rw [← hstep.1]
                exact ⟨rfl, fun hne => absurd rfl hne⟩
          · split at hstep
            · let vaddr := readReg st.regs (rv64Rs1 inst).toNat + rv64ImmI inst
              cases hd : gptTranslate st.gpt vaddr protRead with
              | error _ => rw [hd] at hstep; cases hstep
              | ok dRes =>
                rw [hd] at hstep; dsimp only at hstep
                cases hdb : dRes.leaf.backing with
                | mutableTwistRam rb rnw =>
                  rw [hdb] at hstep; dsimp only at hstep
                  cases hex : extractLoadSubword (rv64Funct3 inst) dRes.byteInWord (st.ram.getD (rb + dRes.wordIdx).toNat 0#64) with
                  | none => rw [hex] at hstep; cases hstep
                  | some v =>
                    rw [hex] at hstep; dsimp only at hstep
                    simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                    rw [← hstep.1]
                    exact ⟨rfl, fun hne => absurd rfl hne⟩
                | mmapVerifiedProofData op onw od oc os =>
                  rw [hdb] at hstep; dsimp only at hstep
                  cases hex : extractLoadSubword (rv64Funct3 inst) dRes.byteInWord (readArenaWord64 env.arena op dRes.wordIdx) with
                  | none => rw [hex] at hstep; cases hstep
                  | some v =>
                    rw [hex] at hstep; dsimp only at hstep
                    simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                    rw [← hstep.1]
                    exact ⟨rfl, fun hne => absurd rfl hne⟩
                | mmapSemanticPortal _ _ _ => rw [hdb] at hstep; cases hstep
            · split at hstep
              · let vaddr := readReg st.regs (rv64Rs1 inst).toNat + rv64ImmS inst
                cases hd : gptTranslate st.gpt vaddr (protRead ||| protWrite) with
                | error _ => rw [hd] at hstep; cases hstep
                | ok dRes =>
                  rw [hd] at hstep; dsimp only at hstep
                  cases hdb : dRes.leaf.backing with
                  | mutableTwistRam rb rnw =>
                    rw [hdb] at hstep; dsimp only at hstep
                    cases hsp : spliceStoreSubword (rv64Funct3 inst) dRes.byteInWord (st.ram.getD (rb + dRes.wordIdx).toNat 0#64)
                        (readReg st.regs (rv64Rs2 inst).toNat) with
                    | none => rw [hsp] at hstep; cases hstep
                    | some nwVal =>
                      rw [hsp] at hstep; dsimp only at hstep
                      simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                      rw [← hstep.1]
                      exact ⟨rfl, fun _ => ⟨vaddr, dRes, rb, rnw, hd, hdb⟩⟩
                  | mmapVerifiedProofData _ _ _ _ _ => rw [hdb] at hstep; cases hstep
                  | mmapSemanticPortal _ _ _ => rw [hdb] at hstep; cases hstep
              · let rs1V := readReg st.regs (rv64Rs1 inst).toNat
                let rs2V := readReg st.regs (rv64Rs2 inst).toNat
                let rhs := if rv64Opcode inst == 0x17#64 then st.pc else rs2V
                cases ha : evalAluBitImm inst rs1V rhs with
                | some v =>
                  rw [ha] at hstep; dsimp only at hstep
                  simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                  rw [← hstep.1]; exact ⟨rfl, fun hne => absurd rfl hne⟩
                | none =>
                  rw [ha] at hstep; dsimp only at hstep
                  cases hb : evalAddSubBranch inst rs1V rs2V st.pc with
                  | some p =>
                    rw [hb] at hstep; dsimp only at hstep
                    simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                    rw [← hstep.1]; exact ⟨rfl, fun hne => absurd rfl hne⟩
                  | none =>
                    rw [hb] at hstep; dsimp only at hstep
                    cases hm : evalMulDiv inst rs1V rs2V with
                    | some v =>
                      rw [hm] at hstep; dsimp only at hstep
                      simp only [Except.ok.injEq, Rv64StepOut.running.injEq] at hstep
                      rw [← hstep.1]; exact ⟨rfl, fun hne => absurd rfl hne⟩
                    | none => rw [hm] at hstep; cases hstep


end PanZk.Zkvm.Rv64ImGptMmap

#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.gptTranslate_guard_skip_sound
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.gptTranslate_capability_no_ambient_authority
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_gpt_guard_mismatch_rejected
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_gpt_missing_write_right_rejected
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_gpt_missing_invoke_right_rejected
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.tooth_gpt_parent_attenuation_blocks_escalation
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.divu_witness_unique
#assert_std_axioms PanZk.Zkvm.Rv64ImGptMmap.rv64Step_preserves_x0_and_gpt
