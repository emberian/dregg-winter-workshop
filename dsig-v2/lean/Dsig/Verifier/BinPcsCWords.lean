import Dsig.Verifier.BinPcsCVerify

/-!
# The one entry `BinPcsC.verifyBoundAll` on a statement without a word claim

`bp_verify_bound` runs `verifyBoundAll`, which chooses by the statement's word `wcBase = 10 +
nStages`: `verifyBoundWC` when the statement carries a claim on the committed words after the
descriptor, `verifyBoundC` when it does not. The statement `descriptorWords ms r` ends at word
`9 + nStages`, so its word `wcBase` is zero (`wcPresent_model`). On it the entry decides as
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

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E))

local notation "W" => V (descriptorWords ms r) pf claims

omit [Permutation] in
theorem descriptorWords_length : (descriptorWords ms r).length = 10 + r.folds.length := by
  simp [descriptorWords]; omega

/-- The descriptor carries no word claim: its word `wcBase` is past its end. -/
theorem wcPresent_model (hr : RowOk r) : wcPresent W = false := by
  have hn := nStages_model ms r pf claims hr
  have hb : (wcBase W).toNat = 10 + r.folds.length := by
    show (10 + nStages W).toNat = _
    rw [UInt64.toNat_add, hn]
    have := hr.nst
    simp only [UInt64.reduceToNat]
    omega
  show (rd W (wcBase W) != 0) = false
  rw [rd_model, hb, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [descriptorWords_length]; exact Nat.le_refl _)]
  rfl

/-- **The one entry decides as the bound verifier** on a statement without a word claim: the
hypotheses of `BinPcsCVerify.verifyBoundC_model`, who discharges them as there. -/
theorem verifyBoundAll_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := W) rh tk).ok = (tk.ok && (verifyBound ms r root claims pf tk.tr).isOk) := by
  unfold verifyBoundAll
  rw [wcPresent_model ms r pf claims (RowOk.of hr)]
  exact BinPcsCVerify.verifyBoundC_model ms r pf claims hr hdb bytes hdec hcs root tk hl hw hds rh hrh hroot

end entry

#assert_std_axioms descriptorWords_length wcPresent_model verifyBoundAll_model

end Dsig.Verifier.BinPcsCWords
