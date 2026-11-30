import Dsig.Emit.P256EcdsaSound

/-! # Soundness of variant A of the P-256 ECDSA descriptor

`p256EcdsaDescriptorA` (`P256/Ecdsa.lean`) has byte limbs aligned with
`p = t^32 - t^28 + t^24 + t^12 - 1`, range-checks the limbs and carry digits of `ec` by LogUp
pulls into a 256-row table, and folds the high coefficients of `ec`'s products by the Solinas
matrix (`P256/Fold.lean`). The proof is the generic `ECfg.ecdsa_sound`; this file discharges
the closed side conditions of the configuration (`WF`, `Pre`) in the kernel.
-/

namespace Dsig.Emit.P256

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

/-! ## P-256, variant A: byte limbs, range pulls, Solinas fold -/

set_option maxHeartbeats 4000000 in
theorem p256EcdsaCfgA_wf : p256EcdsaCfgA.WF where
  hB := by decide +kernel
  hfitE := by decide +kernel
  hfitF := by decide +kernel
  hfitK := by decide +kernel
  hp := by decide +kernel
  hn := by decide +kernel
  hpn := by decide +kernel
  hgx := by decide +kernel
  hgy := by decide +kernel
  ha := by decide +kernel
  hb := by decide +kernel
  hpL := by decide +kernel
  hnL := by decide +kernel
  hoffQ := by decide +kernel
  hoffL := by decide +kernel
  hkBits := by decide +kernel
  hK := by decide +kernel
  hrows := by decide +kernel
  hrowsP := by decide +kernel
  hUW := by decide +kernel
  hUL := by decide +kernel
  hUWp := by decide +kernel
  hKn := by decide +kernel
  hoffQE := by decide +kernel
  hkPull := fun _ => by decide +kernel
  hfold := fun _ => by decide +kernel
  hfoldLen := fun _ => by decide +kernel

set_option maxHeartbeats 4000000 in
theorem p256EcdsaCfgA_pre : p256EcdsaCfgA.Pre where
  i := by decide +kernel
  kd := by decide +kernel
  ka := by decide +kernel
  kg := by decide +kernel
  chl := by decide +kernel
  wa := by decide +kernel
  finLive := by decide +kernel
  keyLive := by decide +kernel
  keyLive1 := by decide +kernel
  pubEc := by decide +kernel
  pubFin := by decide +kernel
  pubKey := by decide +kernel

/-- **Variant A of `p256_ecdsa` is sound**, with the same conclusion as `p256Ecdsa_sound`: the
signature the witness carries, `(sigR, sigS)`, verifies under FIPS 186-5. The public columns now
hold byte limbs (32 of them) of the key and digest. -/
theorem p256EcdsaA_sound (pub w : TableAssignment) (h : Sat p256EcdsaDescriptorA pub w) (qx qy e : Nat)
    (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) (he : e < 2 ^ 256)
    (hpec : ∀ r < 512, PubNum pub "ec" "qx" 256 32 r qx ∧ PubNum pub "ec" "qy" 256 32 r qy)
    (hpkey : PubNum pub "key" "qx" 256 32 0 qx ∧ PubNum pub "key" "qy" 256 32 0 qy)
    (hpfin : PubNum pub "fin" "e" 256 32 0 e) :
    ecdsaP256Verify (qx, qy) e (p256EcdsaCfgA.sigR pub w) (p256EcdsaCfgA.sigS pub w) = true := by
  have hB : (2 : Nat) ^ 256 ≤ p256EcdsaCfgA.cfg.B ^ p256EcdsaCfgA.L := by decide +kernel
  exact ECfg.ecdsa_sound p256EcdsaCfgA_wf p256EcdsaCfgA_pre h qx qy e (by omega) (by omega) (by omega)
    ⟨hpec, hpkey.1, hpkey.2, hpfin⟩

end Dsig.Emit.P256
