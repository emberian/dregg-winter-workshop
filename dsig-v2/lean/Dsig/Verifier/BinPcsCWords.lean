import Dsig.Verifier.BinPcsCVerify

/-!
# The one entry `BinPcsC.verifyBoundAll` on a statement without a word claim

`bp_verify_bound` runs `verifyBoundAll`, which chooses by the statement's word `wcBase = 10 +
nStages`: `verifyBoundWC` when the statement carries a claim on the committed words after the
descriptor, `verifyBoundC` when it does not. Word `wcBase` is the first word after the descriptor
(`rd_after`), so on the descriptor alone it is zero (`wcPresent_model`). On it the entry decides as
`BinPcsVerify.verifyBound` (`verifyBoundAll_model`, from `BinPcsCVerify.verifyBoundC_model`).

The word claim's branch is stated against `UniformZkByteVerify.verifyBoundWithWords` (taken at
the statement's Merkle suite) in lv-openswitch's report. Its proof is the same composition as
`verifyBoundC_model`. It takes the phase lemmas at a statement whose first words are the
descriptor, together with models of `extW`, `etaPowGo`, `eqIdxGo`, `wcMleGo` and `wcOk`.
-/

namespace Dsig.Verifier.BinPcsCWords

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

section entry

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

/-- Word `wcBase` is the first word after the descriptor. -/
theorem wcBase_model (hr : RowOk r) : (wcBase W).toNat = 10 + r.folds.length := by
  show (10 + nStages W).toNat = _
  rw [UInt64.toNat_add, nStages_model (Xw := Xw) ms r pf claims hr]
  have := hr.nst
  simp only [UInt64.reduceToNat]
  omega

/-- Word `wcBase + k` is word `k` after the descriptor. -/
theorem rd_after (hr : RowOk r) (k : Nat) (hk : k < 2 ^ 32) :
    rd W (wcBase W + UInt64.ofNat k) = UInt64.ofNat (Xw.getD k 0) := by
  have hb := wcBase_model (Xw := Xw) ms r pf claims hr
  have := hr.nst
  have hk' : (wcBase W + UInt64.ofNat k).toNat = 10 + r.folds.length + k := by
    rw [UInt64.toNat_add, hb, toNat_ofNat_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [rd_model, hk', dw_after]

/-- The statement carries a word claim exactly when the first word after the descriptor is not
zero. -/
theorem wcPresent_model (hr : RowOk r) : wcPresent W = (UInt64.ofNat (Xw.getD 0 0) != 0) := by
  show (rd W (wcBase W) != 0) = _
  have h := rd_after (Xw := Xw) ms r pf claims hr 0 (by decide)
  rw [show wcBase W + UInt64.ofNat 0 = wcBase W from UInt64.add_zero _] at h
  rw [h]

/-- **The one entry decides as the bound verifier** on a statement without a word claim (the
descriptor alone): the hypotheses of `BinPcsCVerify.verifyBoundC_model`, who discharges them as
there. -/
theorem verifyBoundAll_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := V (descriptorWords ms r) pf claims) rh tk).ok =
      (tk.ok && (verifyBound ms r root claims pf tk.tr).isOk) := by
  have h := BinPcsCVerify.verifyBoundC_model (Xw := []) ms r pf claims hr hdb bytes hdec hcs root tk hl hw hds rh hrh hroot
  have hp := wcPresent_model (Xw := []) ms r pf claims (RowOk.of hr)
  rw [List.append_nil] at h hp
  unfold verifyBoundAll
  rw [hp]
  exact h

end entry

#assert_std_axioms wcBase_model rd_after wcPresent_model verifyBoundAll_model

end Dsig.Verifier.BinPcsCWords
