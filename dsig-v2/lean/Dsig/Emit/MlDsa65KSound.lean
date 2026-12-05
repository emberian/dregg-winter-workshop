import Dsig.Emit.MlDsa65Sound
import Dsig.Emit.MlDsa.KeccakFSound

/-! # Soundness of the pinned `mldsa65_verify` descriptor

The pinned descriptor is `mlDsa65DescriptorK`: the sponge, NTT, hint and SampleInBall tables of
`mlDsa65Descriptor` together with the Keccak-f tables of `Dsig.Emit.MlDsa.KeccakF`, and no
coprocessor call. `mlDsa65K_sound_witness` needs no hypothesis about Keccak: `Sat` of the
extended descriptor gives both `Sat` of the old one (`KF.sat_base`) and the Keccak relation the
old theorem assumed (`KF.keccakPermutationRelation_of_sat`).
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir

set_option autoImplicit false

/-- **Soundness of `mldsa65_verify`, with the extracted signature.** A satisfying assignment whose
public columns hold `A_hat`, `t1` and `mu` carries a signature `(ctildeOf, zOf, hintOf)` that
ML-DSA-65 verification (`verifyDecoded 2`, Algorithm 8 with SampleInBall read from the first two
SHAKE256 blocks) accepts. The public columns are whatever the verifier sets: in
`crates/dsig-realcrypto/src/mldsa65_circuit.rs`, `MlDsaCircuit::verify_message` computes
`A_hat = ExpandA(rho)`, `t1` and `mu = H(H(pk) || M')` from the public key and message
(`Statement::for_message`), while `MlDsaCircuit::verify` takes a `Statement` as given. -/
theorem mlDsa65K_sound_witness {pub wit : TableAssignment} (hsat : Sat mlDsa65DescriptorK pub wit)
    (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (hA : PublicAHat pub aHat) (hT : PublicT1 pub t1) (hmu : PublicMu pub mu) :
    verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) (zOf pub wit) (hintOf pub wit) = true :=
  mlDsa65_sound_witness (KF.sat_base hsat) aHat t1 mu (KF.keccakPermutationRelation_of_sat (keccakPart_of_K hsat)) hA hT hmu

/-- The existential corollary of `mlDsa65K_sound_witness`. -/
theorem mlDsa65K_sound {pub wit : TableAssignment} (hsat : Sat mlDsa65DescriptorK pub wit)
    (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (hA : PublicAHat pub aHat) (hT : PublicT1 pub t1) (hmu : PublicMu pub mu) :
    ∃ (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool),
      verifyDecoded 2 aHat t1 mu ctilde z h = true :=
  ⟨_, _, _, mlDsa65K_sound_witness hsat aHat t1 mu hA hT hmu⟩

end Dsig.Emit.MlDsa
