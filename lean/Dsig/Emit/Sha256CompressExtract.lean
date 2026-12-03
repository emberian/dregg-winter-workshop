import Dsig.Emit.Sha256CompressSound
import Dsig.Emit.Sha256CompressFalsifiers

/-!
# The block `sha256Compress_sound_block` extracts is the block the prover used

`sha256Compress_sound_block` names its extractor, `block pub wit` (the `w` column on rows
`0 .. 15`). These checks evaluate that extractor on the honest witness for SHA-256("abc") and on
a second honest witness whose sixteen block words are distinct, and show that reading the
schedule one row late does not recover the block.
-/

namespace Dsig.Emit.RealCrypto.Extract

open Dsig.Emit.RealCrypto Dsig.Emit.RealCrypto.Falsifiers Dsig.Emit.RealCrypto.Sound

-- The extractor returns the message block that the honest witness was built from.
#guard block honest.1 honest.1 == abcBlock

-- A shifted extractor (rows `1 .. 16`) does not, so the rows the theorem reads matter.
#guard Vector.ofFn (fun i : Fin 16 => ws honest.1 honest.1 (i.val + 1)) != abcBlock

/-- A second block with sixteen distinct words, so that no constant extractor and no permutation
of the rows passes both this check and the `abcBlock` one. -/
def mixedBlock : Vector UInt32 16 := Vector.ofFn fun i : Fin 16 => (i.val.toUInt32 + 1) * 0x9e3779b9

/-- The honest witness compressing `mixedBlock` from the SHA-256 IV. -/
def honestMixed := assignment shaH0 mixedBlock {}

-- It satisfies the descriptor, and the extractor returns `mixedBlock`, not `abcBlock`.
#guard accepts sha256CompressDescriptor honestMixed.1
#guard block honestMixed.1 honestMixed.1 == mixedBlock
#guard mixedBlock != abcBlock
#guard (List.finRange 16).all fun i => (List.finRange 16).all fun j =>
  i == j || mixedBlock[i] != mixedBlock[j]

end Dsig.Emit.RealCrypto.Extract
