-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Init
import SolanaLift.SvmCrypto
import PanZk.Zkvm.SbpfAddressRecord

/-!
# The runtime decides points of the curve as `Ed25519Square` has them

`PanZk.Zkvm.SbpfAddressRecord` takes a record of a search for an address where one square shows, of each digest, whether it is a point. Here the decision those
squares are about is the runtime's own (`Svm.Crypto.Ed25519.isOnCurve`): so for the word machine of a runtime instruction the hypothesis `curve` of
`runRec_answers` holds (`sysCfg_curve`).
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm

set_option autoImplicit false

namespace Curve

open Svm.Crypto (Fp)
open Svm.Crypto.Ed25519 (Fe)

theorem p_eq : Svm.Crypto.Ed25519.p = Ed25519Square.p := rfl

theorem val_mul (a b : Fe) : (a * b).val = a.val * b.val % Ed25519Square.p := rfl
theorem val_add (a b : Fe) : (a + b).val = (a.val + b.val) % Ed25519Square.p := rfl

theorem val_pow (a : Fe) (n : Nat) : (a ^ n).val = a.val ^ n % Ed25519Square.p := by
  show (a.toFin ^ n).val = _
  exact Fin.val_pow a.toFin n

theorem d_val : (Svm.Crypto.Ed25519.d).val = Ed25519Square.d := by kernel_decide

theorem one_val : (1 : Fe).val = 1 := by kernel_decide

theorem sub_one (a : Fe) : (a - 1).val = (a.val + (Ed25519Square.p - 1)) % Ed25519Square.p := by
  have e : (a - 1).val = (Ed25519Square.p - (1 : Fe).val + a.val) % Ed25519Square.p := rfl
  rw [e, one_val, Nat.add_comm]

/-- The little-endian number of the bytes, as the runtime loads it. -/
theorem load (l : SbpfWordSem.ByteList) (h : l.length = 32) : Svm.loadLE (ofByteList l) 0 32 = l.foldr (fun x n => x.toNat + 256 * n) 0 := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31], _ => rfl

theorem isSquare_eq (x : Fe) : Svm.Crypto.Ed25519.isSquare x = Ed25519Square.isSquare x.val := by
  have lt : x.val < Ed25519Square.p := x.toFin.isLt
  have z : (0 : Fe).val = 0 := rfl
  unfold Svm.Crypto.Ed25519.isSquare Ed25519Square.isSquare
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, Nat.mod_eq_of_lt lt, ← val_pow]
  constructor
  · rintro (e | e)
    · exact .inl (by rw [e]; rfl)
    · exact .inr (by rw [show Ed25519Square.p = Svm.Crypto.Ed25519.p from rfl, e, one_val])
  · rintro (e | e)
    · exact .inl (Fp.ext (e.trans z.symm))
    · exact .inr (Fp.ext (e.trans one_val.symm))

/-- The number that has to be a square. -/
theorem side_val (n : Nat) (y : Fe) (h : y.val = n % Ed25519Square.p) :
    ((y * y - 1) * (Svm.Crypto.Ed25519.d * (y * y) + 1)).val = Ed25519Square.side n := by
  have sq : (y * y).val = n * n % Ed25519Square.p := by rw [val_mul, h, ← Nat.mul_mod]
  rw [val_mul, sub_one, val_add, sq, val_mul, sq, d_val, one_val, Nat.mod_add_mod (Ed25519Square.d * _), Ed25519Square.side]

/-- **One decision.** -/
theorem isOnCurve_eq (l : SbpfWordSem.ByteList) (h : l.length = 32) : Svm.Crypto.Ed25519.isOnCurve (ofByteList l) = Ed25519Square.isPoint l := by
  have e := side_val (Svm.loadLE (ofByteList l) 0 32 % 2 ^ 255) (Fp.reduce Svm.Crypto.Ed25519.p (Svm.loadLE (ofByteList l) 0 32 % 2 ^ 255)) rfl
  have q : Svm.Crypto.Ed25519.isOnCurve (ofByteList l) = Svm.Crypto.Ed25519.isSquare _ := rfl
  rw [q, isSquare_eq, e, load l h, Ed25519Square.isPoint, Ed25519Square.low]

end Curve

end SolanaLift.SbpfZkExec

#assert_std_axioms SolanaLift.SbpfZkExec.Curve.isOnCurve_eq
