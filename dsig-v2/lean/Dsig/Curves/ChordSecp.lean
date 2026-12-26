import Dsig.Curves.ChordRoots
import Dsig.Curves.Secp256k1Order

/-! # The affine secp256k1 model, using the kernel-checked order certificate -/
namespace Dsig.Curves.Chord
open Dsig.Curves.Secp256k1
attribute [local instance] finInv

local instance : NeZero curve.p := inferInstanceAs (NeZero p)
set_option exponentiation.threshold 512

def secp : Model (Fin p) where
  a := 0
  b := 7
  field := field p_prime
  two := by decide
  noRoot := noRoot (C := curve) p_prime (by decide) Secp256k1Order.noRoot

theorem secp_generator : secp.On (.aff (Fin.ofNat p gx) (Fin.ofNat p gy)) := by
  rw [Model.On]
  decide +kernel

end Dsig.Curves.Chord
