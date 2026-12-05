import Dsig.Emit.Aes128GcmSound
import Dsig.Emit.Aes128GcmFalsifiers

/-!
# The key `aes128GcmDescriptor_sound_key` extracts is the key the prover used

`aes128GcmDescriptor_sound_key` names its extractor, `keyOf m pub w` (the round key `k` on row `0`
of `aes`). These checks evaluate that extractor on the honest witness of GCM test case 2, whose
key is all zero, and on a second honest witness whose sixteen key bytes are distinct and
nonzero, and show that reading the round key one row late does not recover the key.
-/

namespace Dsig.Emit.Aes128Gcm.Extract

open Dsig.Emit.Aes128Gcm Dsig.Emit.Aes128Gcm.Falsifiers

def honest := assignment 2 tcKey tcIv tcX {}

#guard keyOf 2 honest.1 honest.1 == tcKey

/-- Sixteen distinct nonzero key bytes. -/
def mixedKey : List Nat := (List.range 16).map fun i => (37 * i + 11) % 256

def honestMixed := assignment 2 mixedKey tcIv tcX {}

#guard mixedKey.eraseDups.length == 16 && mixedKey.all (· != 0)
#guard accepts (aes128GcmDescriptor 2) honestMixed.1
#guard honestMixed.2 == aes128GcmTag mixedKey tcIv [] tcCt
#guard keyOf 2 honestMixed.1 honestMixed.1 == mixedKey
-- Row `1` holds round key `1`, not the key.
#guard aBlk 2 honestMixed.1 honestMixed.1 1 "k" != mixedKey

end Dsig.Emit.Aes128Gcm.Extract
