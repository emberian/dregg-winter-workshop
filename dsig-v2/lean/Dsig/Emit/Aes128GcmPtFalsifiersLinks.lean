import Dsig.Emit.Aes128GcmPtFalsifiers

/-!
# Falsifiers of the links of `ctr`

Three more tampered witnesses for `aes128GcmPtDescriptor 2 1` (see `Dsig.Emit.Aes128GcmPtFalsifiers`),
one per pull that ties a `ctr` row to the rest: the round key, the state chain and the S-box.
Nothing is disclosed, so each forged plaintext answers to no other claim.
-/

namespace Dsig.Emit.Aes128Gcm.PtFalsifiers

open Dsig.Emit.Aes128Gcm Dsig.Emit.Aes128Gcm.Falsifiers

/- Row 5 of the block uses round key 5 with bit 0 of byte 0 flipped, and the rounds continue with
it. Only the pull `ctr_k` fails. -/
def kat_Aes128GcmPtFalsifiersLinks_1 : Unit → Bool := fun _ => decide (falsifierOk [] { key := fun _ r k => if r == 5 then flip0 k 0 else k } (ptWithoutPull "ctr_k") ptWrong)

/- Round 6 reads a state other than the one round 5 left; the round continues from it. Only the
pull `ctr_chain` fails. -/
def kat_Aes128GcmPtFalsifiersLinks_2 : Unit → Bool := fun _ => decide (falsifierOk [] { stateIn := fun _ r s => if r == 6 then flip0 s 2 else s } (ptWithoutPull "ctr_chain")
  ptWrong)

/- Round 3 uses a wrong S-box output for byte 7; the round continues from it. Only the pull
`sb_e7` fails. -/
def kat_Aes128GcmPtFalsifiersLinks_3 : Unit → Bool := fun _ => decide (falsifierOk [] { sbox := fun _ r i y => if r == 3 && i == 7 then y ^^^ 1 else y } (ptWithoutPull "sb_e7")
  ptWrong)

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_Aes128GcmPtFalsifiersLinks : List (String × (Unit → Bool)) := [
  ("kat_Aes128GcmPtFalsifiersLinks_1", kat_Aes128GcmPtFalsifiersLinks_1),
  ("kat_Aes128GcmPtFalsifiersLinks_2", kat_Aes128GcmPtFalsifiersLinks_2),
  ("kat_Aes128GcmPtFalsifiersLinks_3", kat_Aes128GcmPtFalsifiersLinks_3)
]

end Dsig.Emit.Aes128Gcm.PtFalsifiers
