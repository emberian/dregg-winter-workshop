import PanZk.Passkey.StandardVcEmit
import PanZk.Passkey.SidecarPasskeySound

/-!
# A presentation: the credential circuit and its two ES256 signatures

`presentation_sound`: a trace of `StandardVc.circuit z` for a statement the verifier checked, two copies of the
sidecar's P-256 circuit, and equal MAC blocks between each copy's linked bits and the trace's (the issuer's
public key and the digest the trace computes; the holder's key the trace reads and the public digest) give
a credential the issuer signed whose holder signed the public digest, with everything `Holds` states.

Who discharges the hypotheses is as in `PanZk.Passkey.SidecarPasskeySound`: `hblocks` is equality of the linked
blocks, which equal revealed MACs give except for the challenges `MacLink.mac_reps_sound` counts; that each
proof's MACs are those of its committed bits, and the proof systems' own soundness, are not stated here.
`GroupLaw` is `DsigReal.P256Group.groupLaw`. What the documents say as JSON or CBOR is `PanZk.Passkey.StandardVcMeaning`.
-/

namespace PanZk.Passkey.StandardVc

open PanZk.Passkey.ZkPasskeySound PanZk.Passkey.SidecarPasskeySound

set_option autoImplicit false

/-- A sidecar copy whose linked blocks are those of `(qx, qy, e)` verifies a signature by that key on `e`. -/
theorem signed_of_link (hG : Dsig.Curves.P256.GroupLaw) {F : Type} (pack128 : (Nat → Bool) → F)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (qx qy e : List UInt8) (hx : qx.length = 32) (hy : qy.length = 32) (he : e.length = 32)
    {input : Nat → Dsig.Curves.P256.K} (hside : Dsig.Sidecar.P256.circuit.Holds input)
    (hblocks : blocksOf768 pack128 (interfaceBits qx qy e) = blocksOf768 pack128 (linkedBits input)) :
    ∃ r s, Dsig.Emit.P256.ecdsaP256Verify (beNat qx, beNat qy) (beNat e) r s = true := by
  have hbits : interfaceBits qx qy e = linkedBits input :=
    blocksOf768_inj pack128 hpack _ _ (length_interfaceBits qx qy e hx hy he) (by simp [linkedBits]) hblocks
  have h := primeHalf_of_sidecar hG hside qx qy e hx hy he hbits
  obtain ⟨_, _, _, hv⟩ := h
  exact ⟨_, _, hv⟩

/-- **Soundness of a presentation.** -/
theorem presentation_sound (hG : Dsig.Curves.P256.GroupLaw) {F : Type} (pack128 : (Nat → Bool) → F)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (z : Size) (s : Stmt) (hok : StmtOk z s) (w : Nat → BitVec 64)
    (h : (circuit z).Sat (s.pubIo z) w) {issuer holder : Nat → Dsig.Curves.P256.K}
    (hi : Dsig.Sidecar.P256.circuit.Holds issuer) (hh : Dsig.Sidecar.P256.circuit.Holds holder)
    (li : blocksOf768 pack128 (interfaceBits (take s.issuerX 32) (take s.issuerY 32) (traceE z w)) =
      blocksOf768 pack128 (linkedBits issuer))
    (lh : blocksOf768 pack128 (interfaceBits (traceX z w) (traceY z w) (take s.holderE 32)) =
      blocksOf768 pack128 (linkedBits holder)) :
    ∃ o, Holds z s (traceE z w) (traceX z w) (traceY z w) o ∧
    (∃ r t, Dsig.Emit.P256.ecdsaP256Verify (beNat (take s.issuerX 32), beNat (take s.issuerY 32))
      (beNat (traceE z w)) r t = true) ∧
    ∃ r t, Dsig.Emit.P256.ecdsaP256Verify (beNat (traceX z w), beNat (traceY z w))
      (beNat (take s.holderE 32)) r t = true := by
  obtain ⟨o, H⟩ := circuit_sound z s hok w h
  exact ⟨o, H, signed_of_link hG pack128 hpack _ _ _ (length_take _ _) (length_take _ _) H.len.1 hi li,
    signed_of_link hG pack128 hpack _ _ _ H.len.2.1 H.len.2.2 (length_take _ _) hh lh⟩

#assert_std_axioms presentation_sound

end PanZk.Passkey.StandardVc
