import Dsig.Emit.MlDsa65ResidueSound
import Dsig.Emit.MlDsaByteBridge

/-! # `mldsa65_residue` soundness at the byte level

`mlDsa65Residue_sound_witness` concludes `verifyDecoded` on the signature `(ctildeOf, zResOf,
hintOf)` that a satisfying assignment carries. With the public columns tied to a byte public key
(`A_hat = ExpandA(rho)`, `t1` as `pkDecode` reads it, `mu = H(H(pk) || M')` of the FIPS 204
`Verify` message), the encoding `sigEncode` of that signature is a byte signature that
`ML-DSA.Verify` (Algorithm 3) accepts on `(pk, msg, ctx)`.
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

open Dsig.Piop Dsig.Ir

/-- A satisfying assignment of `mlDsa65ResidueDescriptor` whose public columns hold the key `pk`
    and the message `(msg, ctx)` yields a byte signature that FIPS 204 `ML-DSA.Verify` accepts. -/
theorem mlDsa65Residue_sound_bytes {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (pk msg ctx : List UInt8) (aHat A : Nat → Nat → Nat → Nat)
    (hctx : ctx.length ≤ 255) (hpk : pk.length = 1952) (hAexp : expandA (pk.take 32) = some aHat)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub (pkT1 pk))
    (hmu : PublicMu pub (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg))) :
    verify 2 pk msg ctx (sigEncode (ctildeOf pub wit) (zResOf pub wit) (hintOf pub wit)) = true :=
  verify_sigEncode 2 pk msg ctx aHat _ _ _ hctx hpk hAexp
    (mlDsa65Residue_sound_witness hsat aHat A (pkT1 pk) _ hA hT hmu)

/-- Existential form: some byte signature is accepted. -/
theorem mlDsa65Residue_sound_bytes_exists {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (pk msg ctx : List UInt8) (aHat A : Nat → Nat → Nat → Nat)
    (hctx : ctx.length ≤ 255) (hpk : pk.length = 1952) (hAexp : expandA (pk.take 32) = some aHat)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub (pkT1 pk))
    (hmu : PublicMu pub (muOf pk ([0, UInt8.ofNat ctx.length] ++ ctx ++ msg))) :
    ∃ sig : List UInt8, sig.length = 3309 ∧ verify 2 pk msg ctx sig = true :=
  ⟨_, sigEncode_length _ _ _ (verifyDecoded_facts _ _ _ _ _ _ _
      (mlDsa65Residue_sound_witness hsat aHat A (pkT1 pk) _ hA hT hmu)).2.2,
    mlDsa65Residue_sound_bytes hsat pk msg ctx aHat A hctx hpk hAexp hA hT hmu⟩

#assert_std_axioms mlDsa65Residue_sound_bytes mlDsa65Residue_sound_bytes_exists

end Dsig.Emit.MlDsa
