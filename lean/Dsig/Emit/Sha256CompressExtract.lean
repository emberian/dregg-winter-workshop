import Dsig.Emit.Sha256CompressSound
import Dsig.Emit.Sha256CompressTeeth

/-!
# The block `sha256Compress_sound_block` extracts is the block the prover used

`sha256Compress_sound_block` names its extractor, `block pub wit` (the `w` column on rows
`0 .. 15`). These checks evaluate that extractor on the honest witness for SHA-256("abc"), and
show that reading the schedule one row late does not recover the block.
-/

namespace Dsig.Emit.RealCrypto.Extract

open Dsig.Emit.RealCrypto Dsig.Emit.RealCrypto.Teeth Dsig.Emit.RealCrypto.Sound

-- The extractor returns the message block that the honest witness was built from.
#guard block honest.1 honest.1 == abcBlock

-- A shifted extractor (rows `1 .. 16`) does not, so the rows the theorem reads matter.
#guard Vector.ofFn (fun i : Fin 16 => ws honest.1 honest.1 (i.val + 1)) != abcBlock

end Dsig.Emit.RealCrypto.Extract
