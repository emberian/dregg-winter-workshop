import SolanaLift.Refine.Check
import Svm.Spec.Runtime.ProgramLoad
import Trjitt.Decompile.SplToken

/-!
# The certified SPL Token program is the program the runtime loads

A `RuntimeCertificate f elf` holds trjitt's certificate of the ELF (its
loader, its verifier under the runtime's configuration, the lifted Transfer
words), the `Svm` runtime model's load of the same bytes under the feature
set `f`, the check `progRelB` on the two programs, the agreement of the
read-only images, and the runtime's own validation of the loaded program. `progRel` turns it
into `ProgRel`, the hypothesis `RunRefines` needs, so every run proved of
trjitt's program is a run of the program `Svm.Elf.load` and
`Svm.Elf.Loaded.toProgram` produce.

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
  trj : Decompile.SplToken.Certificate elf
  loaded : Svm.Elf.Loaded
  load : Svm.Elf.load (Svm.Elf.configFor f false) elf = .ok loaded
  rel : progRelB trj.prog (loaded.toProgram f) = true
  rodata : rodataB trj.image loaded = true
  /-- The runtime's own validation of the loaded program (`Svm.Elf.Loaded.valid`:
      a whole number of instructions, accepted by `Svm.verify`), which
      `Svm.loadProgram` requires before it runs a program. -/
  valid : loaded.valid f false = true

/-- The runtime's program for this ELF and trjitt's certified program are related. -/
theorem RuntimeCertificate.progRel {f : Svm.FeatureSet} {elf : ByteArray}
    (c : RuntimeCertificate f elf) : ProgRel c.trj.prog (c.loaded.toProgram f) :=
  progRelB_sound c.rel

def certifyRuntime (f : Svm.FeatureSet) (elf : ByteArray) :
    Except String (RuntimeCertificate f elf) := do
  let trj ← Decompile.SplToken.certify elf
  match hl : Svm.Elf.load (Svm.Elf.configFor f false) elf with
  | .error _ => throw "the Svm loader rejects the ELF"
  | .ok loaded =>
    if hr : progRelB trj.prog (loaded.toProgram f) = true then
      if hro : rodataB trj.image loaded = true then
        if hv : loaded.valid f false = true then
          return ⟨trj, loaded, hl, hr, hro, hv⟩
        else throw "the Svm verifier rejects the loaded program"
      else throw "the two loaders' read-only images differ"
    else throw "the two loaders' programs are not related (ProgRel)"

end SolanaLift.Refine
