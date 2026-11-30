import PanZk.Zkvm.VoleQs

/-! # `PanZk.Zkvm.VoleQsSha` — the order of `shaCircuit`'s rows, by evaluation

`voleqs_sha256` assumes `Ordered shaCircuit.inputs shaCircuit.rows`. Here the kernel evaluates
the checker `orderedFrom` on the 23,296 rows (`decide`), which discharges it, and
`voleqs_sha256_ordered` is the theorem without that hypothesis. This file is the expensive one
(it runs the builder in the kernel), so it is kept apart from `VoleQs`. -/

namespace PanZk.Zkvm.VoleQs

open PanZk.Zkvm.XorAnd PanZk.Zkvm.Sha256XorAnd
open Dsig.Emit.RealCrypto (sha256Compress)

set_option autoImplicit false

theorem shaCircuit_ordered : Ordered shaCircuit.inputs shaCircuit.rows :=
  (orderedFrom_sound shaCircuit.inputs shaCircuit.rows shaCircuit.inputs (Nat.le_refl _) (by decide)).2

variable {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 2]

/-- `voleqs_sha256` with the row order discharged. -/
theorem voleqs_sha256_ordered (hin digest : Vector UInt32 8) (claims : List (Lin × Bool))
    (hclaims : ∀ (i : Nat) (_ : i < 8) (j : Nat) (hj : j < 32),
      ((shaRun.val.getD i zeroW)[j], digest[i].toBitVec.getLsbD j) ∈ claims)
    (q0 : F → Nat → F) (v0 : Nat → F) (w0 : Nat → Bool) (qstar : F → F) (vstar ustar : F)
    (hfix : ∀ Δ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), q0 Δ (32 * i + j) = bit (hin[i].toBitVec.getLsbD j) * Δ)
    (hcorr : ∀ Δ j, j ∉ derivedOuts shaCircuit.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (χ : Nat → F) (at' bt : F) (x y z : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hacc : ∀ Δ ∈ [x, y, z], Accepts (keys Δ shaCircuit.rows (q0 Δ)) (qstar Δ) Δ χ (constraints shaCircuit claims) at' bt)
    (hχ : (∀ k ∈ constraints shaCircuit claims, k.defect (bits shaCircuit.rows w0) = false) ∨
      bsum χ (fun k => bit (k.defect (bits shaCircuit.rows w0))) 0 (constraints shaCircuit claims) ≠ 0) :
    digest = sha256Compress hin (blockOf (bits shaCircuit.rows w0)) :=
  voleqs_sha256 shaCircuit_ordered hin digest claims hclaims q0 v0 w0 qstar vstar ustar hfix hcorr hstar χ at' bt
    x y z hxy hxz hyz hacc hχ

end PanZk.Zkvm.VoleQs
