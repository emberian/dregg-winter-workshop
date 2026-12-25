import PanZk.Bushel.PqSmartWallet
import Dsig.Emit.MlDsaByteBridge

/-!
# Stripped batches from decoded ML-DSA-65 signatures

A batch proof over ML-DSA-65 does not hold signature bytes: its extractor yields decoded
signatures `(c_tilde, z, h)` that FIPS 204 Algorithm 8 accepts on the decoded key
(`Dsig.Emit.MlDsa.mlDsa65Residue_sound_witness` is that statement for one residue proof).
`mldsa65_sigEncode` turns each into the byte signature `sigEncode c_tilde z h` that `mldsa65`
accepts, so a batch proof of decoded quorums is a `BatchProof mldsa65` (`DecodedBatchProof.toBatchProof`)
and `stripped_run_sound` holds for it: a stripped batch with a verified proof ends where the
signed calls end under byte approvals an L1 receiver accepts (`stripped_run_sound_decoded`).
-/

namespace PanZk.Bushel.PqSmartWallet

set_option autoImplicit false

open Dsig.Emit.MlDsa (sigEncode pkT1 muOf expandA verifyDecoded)

/-- A decoded ML-DSA-65 signature, as `sigDecode` (Algorithm 27) returns it. -/
structure DecSig where
  ctilde : Bytes
  z : Nat → Nat → Int
  h : Nat → Nat → Bool

/-- Its FIPS 204 encoding (Algorithm 26). -/
def DecSig.encode (σ : DecSig) : Bytes := sigEncode σ.ctilde σ.z σ.h

/-- Algorithm 8 on the decoded key and the decoded signature, for the wallet's context string:
`A_hat = ExpandA(rho)` and `t1` read from `pk`, `mu` of the `Verify` message of `msg`. -/
def mldsa65Decoded (pk msg : Bytes) (σ : DecSig) : Prop :=
  pk.length = 1952 ∧ ∃ aHat, expandA (pk.take 32) = some aHat ∧
    verifyDecoded 2 aHat (pkT1 pk)
      (muOf pk ([0, UInt8.ofNat walletCtx.length] ++ walletCtx ++ msg)) σ.ctilde σ.z σ.h = true

/-- An accepted decoded signature encodes to a byte signature `mldsa65` accepts. -/
theorem mldsa65_sigEncode {pk msg : Bytes} {σ : DecSig} (h : mldsa65Decoded pk msg σ) :
    mldsa65 pk msg σ.encode = true := by
  obtain ⟨hpk, aHat, hA, hv⟩ := h
  exact Dsig.Emit.MlDsa.verify_sigEncode 2 pk msg walletCtx aHat _ _ _ (by decide) hpk hA hv

/-- Device positions with one decoded signature each. -/
abbrev DecApproval := List (Nat × DecSig)

def DecApproval.encode (dap : DecApproval) : Approval := dap.map fun p => (p.1, p.2.encode)

/-- A decoded quorum: `need` distinct positions, each with a decoded signature accepted under
the key at its position. -/
def quorumDecoded (ks : Keyset) (msg : Bytes) (need : Nat) (dap : DecApproval) : Prop :=
  need ≤ dap.length ∧ distinct (dap.map Prod.fst) = true ∧
    ∀ p ∈ dap, ∃ pk, ks.devices[p.1]? = some pk ∧ mldsa65Decoded pk msg p.2

theorem quorum_encode {ks : Keyset} {msg : Bytes} {need : Nat} {dap : DecApproval}
    (h : quorumDecoded ks msg need dap) : quorum mldsa65 ks msg need dap.encode = true := by
  obtain ⟨hn, hd, hall⟩ := h
  have hfst : dap.encode.map Prod.fst = dap.map Prod.fst := by
    simp [DecApproval.encode, Function.comp_def]
  simp only [quorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hfst]
  refine ⟨⟨by simpa [DecApproval.encode] using hn, hd⟩, fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨pk, hpk, hv⟩ := hall p hp
  simp only [signedBy, hpk]
  exact mldsa65_sigEncode hv

/-- The decoded form of `BatchRel mldsa65`. -/
def BatchRelDecoded : List (Option AuthTx) → List DecApproval → Prop
  | [], [] => True
  | st :: sts, dap :: daps =>
    (match st with
      | some t => t.msg.Fits ∧ quorumDecoded t.keyset (encodeAuth t.msg) t.need dap
      | none => True) ∧ BatchRelDecoded sts daps
  | _, _ => False

theorem batchRel_encode :
    ∀ (sts : List (Option AuthTx)) (daps : List DecApproval), BatchRelDecoded sts daps →
      BatchRel mldsa65 sts (daps.map DecApproval.encode)
  | [], [], _ => trivial
  | st :: sts, dap :: daps, h => by
    refine ⟨?_, batchRel_encode sts daps h.2⟩
    cases st with
    | none => trivial
    | some t =>
      obtain ⟨hfit, hq⟩ := h.1
      simp only [l1Accepts, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hfit, quorum_encode hq⟩
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

/-- A proof system for batch statements, whose extractor gives decoded quorums. -/
structure DecodedBatchProof (Pf : Type) where
  verify : List (Option AuthTx) → Pf → Bool
  extract : List (Option AuthTx) → Pf → List DecApproval

/-- Knowledge soundness at one proof, as `BatchProof.KnownAt`. -/
def DecodedBatchProof.KnownAt {Pf : Type} (B : DecodedBatchProof Pf) (sts : List (Option AuthTx)) (π : Pf) : Prop :=
  B.verify sts π = true → BatchRelDecoded sts (B.extract sts π)

/-- The batch proof over byte signatures: extract, then encode every signature. -/
def DecodedBatchProof.toBatchProof {Pf : Type} (B : DecodedBatchProof Pf) : BatchProof mldsa65 Pf where
  verify := B.verify
  extract sts π := (B.extract sts π).map DecApproval.encode

theorem DecodedBatchProof.toBatchProof_knownAt {Pf : Type} {B : DecodedBatchProof Pf} {sts : List (Option AuthTx)} {π : Pf} (known : B.KnownAt sts π) :
    B.toBatchProof.KnownAt sts π := fun hv => batchRel_encode sts _ (known hv)

open Classical in
/-- The direct decoded batch proof system whose proofs carry the decoded quorum approvals themselves. -/
noncomputable def directDecodedBatchProof : DecodedBatchProof (List DecApproval) where
  verify sts daps := decide (BatchRelDecoded sts daps)
  extract _ daps := daps

theorem directDecodedBatchProof_knownAt (sts : List (Option AuthTx)) (daps : List DecApproval) :
    directDecodedBatchProof.KnownAt sts daps :=
  fun hv => of_decide_eq_true hv

/-- **A stripped batch with a verified decoded proof ends where some signed batch ends.** The
approvals are the FIPS 204 encodings of the extracted decoded signatures, each checked as an L1
receiver checks it under `mldsa65`. -/
theorem stripped_run_sound_decoded {C : Ctx} (hsv : C.sv = mldsa65) {Pf : Type}
    (B : DecodedBatchProof Pf) {s t : Sys} {cs : List Call} {sts : List (Option AuthTx)} {π : Pf}
    (hrun : runStripped C s cs = some (t, sts)) (known : B.KnownAt sts π) (hv : B.verify sts π = true) :
    let aps := (B.extract sts π).map DecApproval.encode
    BatchRel mldsa65 sts aps ∧ aps.length = cs.length ∧
      runSigned C s (List.zipWith Call.withAp cs aps) = some t := by
  intro aps
  have hrel : BatchRel mldsa65 sts aps := DecodedBatchProof.toBatchProof_knownAt known hv
  have hrel' : BatchRel C.sv sts aps := by rw [hsv]; exact hrel
  exact ⟨hrel, runSigned_of_rel cs s t sts aps hrun hrel'⟩

#assert_std_axioms mldsa65_sigEncode quorum_encode batchRel_encode directDecodedBatchProof_knownAt stripped_run_sound_decoded

end PanZk.Bushel.PqSmartWallet
