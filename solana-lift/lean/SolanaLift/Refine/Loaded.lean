import SolanaLift.Refine.Check
import Svm.Spec.Runtime.ProgramLoad
import Trjitt.Decompile.SplToken
import Trjitt.Decompile.CheckedToken

/-!
# The certified SPL Token program is the program the runtime loads

A `RuntimeCertificate f elf` is about the ELF, not about one path through
it: trjitt's loader and verifier (under the runtime's configuration) accept
the bytes, the `Svm` runtime model's load of the same bytes under the
feature set `f` passes the runtime's own validation, the check `progRelB`
holds of the two programs, and the read-only images agree. `progRel` turns
it into `ProgRel`, the hypothesis `RunRefines` needs, so every run proved of
trjitt's program is a run of the program `Svm.Elf.load` and
`Svm.Elf.Loaded.toProgram` produce. A path certificate (the Transfer path,
the TransferChecked path) carries the same image and program
(`RuntimeCertificate.same`), since loading and verifying are functions.

The certificate covers the sBPF versions whose programs start with r10 at
the top of the first stack frame (`manualStackFrameBump` false in both
models): v0 and v3. They differ in where the read-only image sits: at
`0x100000000 + k` in region 1 for v0, at address 0 in region 0 for v3
(`lowerRodataVaddr`), which `rodataB` checks against `roVaddr` and `roBase`.
At v1 and v2 the runtime starts r10 at the top of its whole 256 KiB stack
and trjitt's harness at the top of its own shorter one, so `StateRel` does
not hold at the start and `certifyRuntime` refuses them.

`certifyRuntime` builds one; `solana-lift-replay` runs it on the pinned
`spl_token.so`. With every feature active except
`virtual_address_space_adjustments`, every field of `ProgRel` and all 12,826
slots agree. `solana-lift-slot` builds one under the feature set of a mainnet
slot with that feature active. A path certificate is stated with the stack
frame gaps of a runtime without it; the leaves on mainnet's mapped input take
from it only the image, the entry and the code (`SolanaLift.Path.CutLeaf`).
-/

namespace SolanaLift.Refine
open Trjitt

/-- Where trjitt's start state (`MainnetBench.scenarioVm`) maps the read-only
    image: address 0 when the version lowers it, else the address the ELF gives. -/
def roVaddr (img : Sbpf.LoadedElf) : UInt64 :=
  if img.version.lowerRodataVaddr then 0 else img.rodataVaddr

/-- The first address of the runtime's read-only region: region 0 when the
    version lowers it, else region 1. -/
def roBase (img : Sbpf.LoadedElf) : Nat :=
  if img.version.lowerRodataVaddr then 0 else 0x100000000

/-- trjitt's read-only region is a window of the runtime's: it starts at or after
    the runtime region's first address, ends inside `rodataSz`, and holds the
    same bytes. -/
def rodataB (img : Sbpf.LoadedElf) (l : Svm.Elf.Loaded) : Bool :=
  let k := (roVaddr img).toNat - roBase img
  decide (roBase img ≤ (roVaddr img).toNat) && decide (k + img.rodata.size ≤ l.rodataSz) &&
    decide (l.rodataSz ≤ l.image.size) && decide (l.rodataSz ≤ 2 ^ 32) &&
    (List.range img.rodata.size).all fun i => img.rodata.get! i == l.image.get! (k + i)

structure RuntimeCertificate (f : Svm.FeatureSet) (elf : ByteArray) where
  image : Sbpf.LoadedElf
  prog : Sbpf.VerifiedProgram
  parsed : Sbpf.parseElf elf = .ok image
  /-- v0 or v3: the runtime starts r10 at the top of the first frame. -/
  version : image.version.manualStackFrameBump = false
  /-- Under the configuration the runtime gives the ELF at `f`: sBPF v0 stacks have frame gaps
      only while `virtual_address_space_adjustments` is inactive. -/
  verified : Sbpf.verifyProgramWithConfig image.version image.text image.entryPc
    (Sbpf.AgaveConfig.forElf image (f.active .virtual_address_space_adjustments)) = .ok prog
  loaded : Svm.Elf.Loaded
  load : Svm.Elf.load (Svm.Elf.configFor f false) elf = .ok loaded
  rel : progRelB prog (loaded.toProgram f) = true
  rodata : rodataB image loaded = true
  /-- The runtime's own validation of the loaded program (`Svm.Elf.Loaded.valid`:
      a whole number of instructions, accepted by `Svm.verify`), which
      `Svm.loadProgram` requires before it runs a program. -/
  valid : loaded.valid f false = true

/-- The runtime's program for this ELF and trjitt's certified program are related. -/
theorem RuntimeCertificate.progRel {f : Svm.FeatureSet} {elf : ByteArray}
    (c : RuntimeCertificate f elf) : ProgRel c.prog (c.loaded.toProgram f) :=
  progRelB_sound c.rel

/-- Any image and program trjitt's loader and verifier produce from the same
    bytes are the certificate's. -/
theorem RuntimeCertificate.same {f : Svm.FeatureSet} {elf : ByteArray} (c : RuntimeCertificate f elf)
    {image : Sbpf.LoadedElf} {prog : Sbpf.VerifiedProgram} (parsed : Sbpf.parseElf elf = .ok image)
    (verified : Sbpf.verifyProgramWithConfig image.version image.text image.entryPc
      (Sbpf.AgaveConfig.forElf image (f.active .virtual_address_space_adjustments)) = .ok prog) :
    image = c.image ∧ prog = c.prog := by
  have hi : image = c.image := Except.ok.inj (parsed.symm.trans c.parsed)
  subst hi
  exact ⟨rfl, Except.ok.inj (verified.symm.trans c.verified)⟩

/-- A certificate of the Transfer path (verified with the stack frame gaps of a runtime without
    `virtual_address_space_adjustments`) carries the runtime certificate's image and program
    when that feature is inactive. -/
theorem RuntimeCertificate.transfer {f : Svm.FeatureSet} {elf : ByteArray}
    (c : RuntimeCertificate f elf) (t : Decompile.SplToken.Certificate elf)
    (hv : f.active .virtual_address_space_adjustments = false) :
    t.image = c.image ∧ t.prog = c.prog := c.same t.loaded (by rw [hv]; exact t.verified)

/-- A certificate of the TransferChecked path carries the runtime certificate's image and
    program when `virtual_address_space_adjustments` is inactive (as `RuntimeCertificate.transfer`). -/
theorem RuntimeCertificate.checked {f : Svm.FeatureSet} {elf : ByteArray}
    (c : RuntimeCertificate f elf) (t : Decompile.SplToken.CheckedCertificate elf)
    (hv : f.active .virtual_address_space_adjustments = false) :
    t.image = c.image ∧ t.prog = c.prog := c.same t.loaded (by rw [hv]; exact t.verified)

def certifyRuntime (f : Svm.FeatureSet) (elf : ByteArray) :
    Except String (RuntimeCertificate f elf) := do
  match hp : Sbpf.parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hver : image.version.manualStackFrameBump = false then
      match hvp : Sbpf.verifyProgramWithConfig image.version image.text image.entryPc
          (Sbpf.AgaveConfig.forElf image (f.active .virtual_address_space_adjustments)) with
      | .error _ => throw "sBPF verification failed"
      | .ok prog =>
        match hl : Svm.Elf.load (Svm.Elf.configFor f false) elf with
        | .error _ => throw "the Svm loader rejects the ELF"
        | .ok loaded =>
          if hr : progRelB prog (loaded.toProgram f) = true then
            if hro : rodataB image loaded = true then
              if hv : loaded.valid f false = true then
                return ⟨image, prog, hp, hver, hvp, loaded, hl, hr, hro, hv⟩
              else throw "the Svm verifier rejects the loaded program"
            else throw "the two loaders' read-only images differ"
          else throw "the two loaders' programs are not related (ProgRel)"
    else throw "sBPF v1 and v2 (dynamic stack frames) start r10 where trjitt's harness does not"

end SolanaLift.Refine
