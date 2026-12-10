import Dsig.Emit.Aes128GcmFalsifiers

/-!
# Falsifiers of the AES-128-GCM descriptor: remaining gate families

The gate families not covered in `Aes128GcmFalsifiers`: the initial states, the `d` columns, the
final round, the other two branches of the key schedule, and the GHASH `V` update and block-start
conditions. Same generator and same reading of `falsifierOk` (evaluated on GCM test case 2): each
witness deviates at one place and recomputes everything after it, is rejected, is accepted once
that one gate is removed, and carries a tag other than the honest one.
-/

namespace Dsig.Emit.Aes128Gcm.Falsifiers

/- `E_K(0^128)` starts from a state other than `K` (bit 0 flipped). Only gate `h_in0` fails. -/
def kat_Aes128GcmFalsifiersGates_1 : Unit → Bool := fun _ => decide (falsifierOk { state := fun r p s => if r == 0 && p == "h" then flip0 s 0 else s }
  (withoutGate "h_in0") true)

/- `E_K(J0)` starts from a state other than `J0 ⊕ K` in an IV byte (bit 0 of byte 9). Only gate
`j_in72` fails. -/
def kat_Aes128GcmFalsifiersGates_2 : Unit → Bool := fun _ => decide (falsifierOk { state := fun r p s => if r == 0 && p == "j" then flip0 s 9 else s }
  (withoutGate "j_in72") true)

/- `E_K(J0)` starts with the constant bit of `J0` (bit 0 of byte 15, `n = 120`) cleared. Only
gate `j_in120` fails. -/
def kat_Aes128GcmFalsifiersGates_3 : Unit → Bool := fun _ => decide (falsifierOk { state := fun r p s => if r == 0 && p == "j" then flip0 s 15 else s }
  (withoutGate "j_in120") true)

/- `E_K(J0)` starts with a zero bit of the counter word set (bit 4 of byte 12, `n = 100`). Only
gate `j_in100` fails. -/
def kat_Aes128GcmFalsifiersGates_4 : Unit → Bool := fun _ => decide (falsifierOk
  { state := fun r p s => if r == 0 && p == "j" then s.set 12 (s.getD 12 0 ^^^ 0x10) else s }
  (withoutGate "j_in100") true)

/- GHASH row 140 produces `V` with GCM bit 1 flipped, one of the bits the reduction feeds
(`v_0 ⊕ v_127`); later steps continue from it. Only gate `gh_vn0` fails. -/
def kat_Aes128GcmFalsifiersGates_5 : Unit → Bool := fun _ => decide (falsifierOk { vOut := fun r v => if r == 140 then v.set 1 (!v.getD 1 false) else v }
  (withoutGate "gh_vn0") true)

/- Round 2 of `E_K(0^128)` commits `d` with bit 0 of byte 5 flipped, and its output follows the
MixColumns formula from that `d`. Only gate `h_d40` fails. -/
def kat_Aes128GcmFalsifiersGates_6 : Unit → Bool := fun _ => decide (falsifierOk { dDelta := fun r p => if r == 2 && p == "h" then zeroBlock.set 5 1 else zeroBlock }
  (withoutGate "h_d40") true)

/- The final round of `E_K(J0)` leaves a state with bit 0 of byte 6 flipped. Only gate `j_fr48`
fails. -/
def kat_Aes128GcmFalsifiersGates_7 : Unit → Bool := fun _ => decide (falsifierOk { state := fun r p s => if r == 10 && p == "j" then flip0 s 6 else s }
  (withoutGate "j_fr48") true)

/- Round key 7 has bit 0 of byte 0 flipped, carried through the word chaining (bytes 4, 8, 12).
Only gate `key0`, the branch with the round constant, fails. -/
def kat_Aes128GcmFalsifiersGates_8 : Unit → Bool := fun _ => decide (falsifierOk { key := fun r k => if r == 7 then flip0 (flip0 (flip0 (flip0 k 0) 4) 8) 12 else k }
  (withoutGate "key0") true)

/- Round key 2 has bit 0 of byte 5 flipped, carried through bytes 9 and 13. Only gate `key40`,
the branch `k_c = kp_c ⊕ k_(c-1)`, fails. -/
def kat_Aes128GcmFalsifiersGates_9 : Unit → Bool := fun _ => decide (falsifierOk { key := fun r k => if r == 2 then flip0 (flip0 (flip0 k 5) 9) 13 else k }
  (withoutGate "key40") true)

/- GHASH row 140 (block 1, step 12) produces `V` with bit 11 flipped; later steps continue from
it. Only gate `gh_vn1` fails. -/
def kat_Aes128GcmFalsifiersGates_10 : Unit → Bool := fun _ => decide (falsifierOk { vOut := fun r v => if r == 140 then v.set 11 (!v.getD 11 false) else v }
  (withoutGate "gh_vn1") true)

/- Block 1 of GHASH starts from `Z ≠ 0` (bit 5 set). Only gate `gh_zp0_5` fails. -/
def kat_Aes128GcmFalsifiersGates_11 : Unit → Bool := fun _ => decide (falsifierOk { zIn := fun r z => if r == 128 then z.set 5 (!z.getD 5 false) else z }
  (withoutGate "gh_zp0_5") true)

/- Block 0 of GHASH starts from `Y_0 ≠ 0` (GCM bit 7, the low bit of byte 0). Only gate
`gh_w0_7` fails. -/
def kat_Aes128GcmFalsifiersGates_12 : Unit → Bool := fun _ => decide (falsifierOk { yIn := fun i y => if i == 0 then flip0 y 0 else y }
  (withoutGate "gh_w0_7") true)

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_Aes128GcmFalsifiersGates : List (String × (Unit → Bool)) := [
  ("kat_Aes128GcmFalsifiersGates_1", kat_Aes128GcmFalsifiersGates_1),
  ("kat_Aes128GcmFalsifiersGates_2", kat_Aes128GcmFalsifiersGates_2),
  ("kat_Aes128GcmFalsifiersGates_3", kat_Aes128GcmFalsifiersGates_3),
  ("kat_Aes128GcmFalsifiersGates_4", kat_Aes128GcmFalsifiersGates_4),
  ("kat_Aes128GcmFalsifiersGates_5", kat_Aes128GcmFalsifiersGates_5),
  ("kat_Aes128GcmFalsifiersGates_6", kat_Aes128GcmFalsifiersGates_6),
  ("kat_Aes128GcmFalsifiersGates_7", kat_Aes128GcmFalsifiersGates_7),
  ("kat_Aes128GcmFalsifiersGates_8", kat_Aes128GcmFalsifiersGates_8),
  ("kat_Aes128GcmFalsifiersGates_9", kat_Aes128GcmFalsifiersGates_9),
  ("kat_Aes128GcmFalsifiersGates_10", kat_Aes128GcmFalsifiersGates_10),
  ("kat_Aes128GcmFalsifiersGates_11", kat_Aes128GcmFalsifiersGates_11),
  ("kat_Aes128GcmFalsifiersGates_12", kat_Aes128GcmFalsifiersGates_12)
]

end Dsig.Emit.Aes128Gcm.Falsifiers
