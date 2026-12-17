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

`certifyRuntime` builds one; `solana-lift-replay` runs it on the pinned
`spl_token.so`. With every feature active except the pending
`virtual_address_space_adjustments`, every field of `ProgRel` and all 12,826
slots agree.
-/

namespace SolanaLift.Refine
open Trjitt

/-- trjitt's read-only region is a window of the runtime's: it starts at or after
    0x100000000, ends inside `rodataSz`, and holds the same bytes. -/
def rodataB (img : Sbpf.LoadedElf) (l : Svm.Elf.Loaded) : Bool :=
  let k := img.rodataVaddr.toNat - 0x100000000
  decide (0x100000000 ≤ img.rodataVaddr.toNat) && decide (k + img.rodata.size ≤ l.rodataSz) &&
    decide (l.rodataSz ≤ l.image.size) && decide (l.rodataSz ≤ 2 ^ 32) &&
    (List.range img.rodata.size).all fun i => img.rodata.get! i == l.image.get! (k + i)

structure RuntimeCertificate (f : Svm.FeatureSet) (elf : ByteArray) where
  image : Sbpf.LoadedElf
  prog : Sbpf.VerifiedProgram
  parsed : Sbpf.parseElf elf = .ok image
  version : image.version = .v0
  verified : Sbpf.verifyProgramWithConfig image.version image.text image.entryPc
    (Sbpf.AgaveConfig.forElf image) = .ok prog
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
      (Sbpf.AgaveConfig.forElf image) = .ok prog) : image = c.image ∧ prog = c.prog := by
  have hi : image = c.image := Except.ok.inj (parsed.symm.trans c.parsed)
  subst hi
  exact ⟨rfl, Except.ok.inj (verified.symm.trans c.verified)⟩

/-- A certificate of the Transfer path carries the runtime certificate's image and program. -/
theorem RuntimeCertificate.transfer {f : Svm.FeatureSet} {elf : ByteArray}
    (c : RuntimeCertificate f elf) (t : Decompile.SplToken.Certificate elf) :
    t.image = c.image ∧ t.prog = c.prog := c.same t.loaded t.verified

/-- A certificate of the TransferChecked path carries the runtime certificate's image and program. -/
theorem RuntimeCertificate.checked {f : Svm.FeatureSet} {elf : ByteArray}
    (c : RuntimeCertificate f elf) (t : Decompile.SplToken.CheckedCertificate elf) :
    t.image = c.image ∧ t.prog = c.prog := c.same t.loaded t.verified

def certifyRuntime (f : Svm.FeatureSet) (elf : ByteArray) :
    Except String (RuntimeCertificate f elf) := do
  match hp : Sbpf.parseElf elf with
  | .error _ => throw "ELF relocation failed"
  | .ok image =>
    if hver : image.version = .v0 then
      match hvp : Sbpf.verifyProgramWithConfig image.version image.text image.entryPc
          (Sbpf.AgaveConfig.forElf image) with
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
    else throw "unexpected sBPF version"

end SolanaLift.Refine
