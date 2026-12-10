import Dsig.Emit.Aes128GcmFalsifiers

/-!
# Falsifiers of the AES-128-GCM descriptor: GHASH booleanity

A separate module because it evaluates `aes128GcmDescriptor 7` (about four times the `gh` rows
of the other falsifiers), so that it builds in parallel with them.
-/

namespace Dsig.Emit.Aes128Gcm.Falsifiers
open Dsig.Ir Dsig.Piop Dsig.Emit.RealCrypto Dsig.Emit.Aes128Gcm
/-! ## GHASH booleanity, on a shape with padding rows

With `m = 2` every row of `gh` is a GHASH step, so a non-bit value in a `gh` bit column also
breaks a step gate. GCM test case 4 (`m = 7`) leaves rows `896 .. 1023` of `gh` as padding,
where `w5` is read by its booleanity gate only. -/

def tc4Key : List Nat := hx "feffe9928665731c6d6a8f9467308308"
def tc4Iv : List Nat := hx "cafebabefacedbaddecaf888"
def tc4Aad : List Nat := hx "feedfacedeadbeeffeedfacedeadbeefabaddad2"
def tc4Ct : List Nat := hx ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
  "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091")
def tc4X : List Nat := ghashInput tc4Aad tc4Ct

/-- The honest witness of test case 4 satisfies `aes128GcmDescriptor 7` and carries the
published tag; `w5 = 2` on padding row `900` is rejected, is accepted once gate `gb_w5` is
removed, and leaves the tag the honest one. -/
def ghBoolFalsifierOk : Bool :=
  let d := aes128GcmDescriptor 7
  let (ah, th) := assignment 7 tc4Key tc4Iv tc4X {}
  let (a, t) := assignment 7 tc4Key tc4Iv tc4X { cells := [(ghT, bitCol "w" 5, 900, 2)] }
  accepts d ah && th == aes128GcmTag tc4Key tc4Iv tc4Aad tc4Ct &&
    th == hx "5bc94fbc3221a5db94fae95ae7121a47" &&
    !accepts d a && accepts { d with polyGates := d.polyGates.filter (·.name != "gb_w5") } a &&
    t == th

def kat_Aes128GcmFalsifiersGhBool_1 : Unit → Bool := fun _ => decide (ghBoolFalsifierOk)

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_Aes128GcmFalsifiersGhBool : List (String × (Unit → Bool)) := [
  ("kat_Aes128GcmFalsifiersGhBool_1", kat_Aes128GcmFalsifiersGhBool_1)
]

end Dsig.Emit.Aes128Gcm.Falsifiers
