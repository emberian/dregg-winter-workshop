import Dsig.Emit.Aes128GcmFalsifiers

/-!
# Falsifiers of the AES-128-GCM descriptor: lookups and links

The LogUp pulls not covered in `Aes128GcmFalsifiers`: the key schedule's S-box lookups, the GHASH
chain inside a block and between blocks, the `H` each block reads, and the two values the tag
row reads. Same generator and same reading of `falsifierOk` (evaluated on GCM test case 2): each
witness deviates at one place and recomputes everything after it, is rejected, is accepted once
that one pull is removed, and carries a tag other than the honest one.
-/

namespace Dsig.Emit.Aes128Gcm.Falsifiers

/- Round 3 of the key schedule uses a wrong S-box output for byte 1 of the rotated word; round
key 3 and all later keys and states follow from it. Only the pull `sb_k1` fails. -/
#guard falsifierOk { ksbox := fun r j y => if r == 3 && j == 1 then y ^^^ 0x40 else y }
  (withoutPull "sb_k1") true

/- GHASH row 77 (block 0, step 77) reads `Z` with bit 9 flipped instead of the `Z` row 76
produced; later steps continue from it. Only the pull `gh_chain` fails. -/
#guard falsifierOk { zIn := fun r z => if r == 77 then z.set 9 (!z.getD 9 false) else z }
  (withoutPull "gh_chain") true

/- Block 1 of GHASH starts from a `Y_1` other than the `Z` block 0 ended with (bit 0 of byte 0
flipped), both as `w` and inside `x = Y_1 ⊕ X_1`. Only the pull `gh_next` fails. -/
#guard falsifierOk { yIn := fun i y => if i == 1 then flip0 y 0 else y }
  (withoutPull "gh_next") true

/- Block 1 of GHASH multiplies by a value other than `H = E_K(0^128)` (bit 3 flipped). Only the
pull `gh_h` fails. -/
#guard falsifierOk { hIn := fun i h => if i == 1 then h.set 3 (!h.getD 3 false) else h }
  (withoutPull "gh_h") true

/- The tag row reads a value other than `E_K(J0)` from row 10 (bit 0 of byte 4 flipped) and the
tag is computed from it. Only the pull `aes_fin_e` fails. -/
#guard falsifierOk { finJ := fun e => flip0 e 4 } (withoutPull "aes_fin_e") true

/- The tag row reads a value other than `Y_m` from the last GHASH row (bit 0 of byte 4 flipped)
and the tag is computed from it. Only the pull `aes_fin_s` fails. -/
#guard falsifierOk { finY := fun y => flip0 y 4 } (withoutPull "aes_fin_s") true

end Dsig.Emit.Aes128Gcm.Falsifiers
