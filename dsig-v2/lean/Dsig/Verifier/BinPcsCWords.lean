import Dsig.Verifier.BinPcsCVerify

/-!
# The one entry `BinPcsC.verifyBoundAll`: the statement's words after the descriptor

`bp_verify_bound` runs `verifyBoundAll`, which reads two words after the descriptor: the binding
word `bindW` (word `10 + nStages`: `0` for an opening inside a proof, `1` for a bare one, any other
value refused) and word `wcBase = 11 + nStages` (`0`, or the start of a claim on the committed
words): `verifyBoundWC` when the statement carries a word claim, `verifyBoundC` when it does not.
Both bind the statement first (`bindC`): inside a proof the transcript is aligned
(`bindC_inProof`), a bare opening's statement is absorbed (`BinPcsCBare.bindC_bare`).

* `bindW_model`, `rd_after`, `wcPresent_model`: the words after the descriptor, read.
* `bindC_inProof`: binding word `0` aligns the transcript (`BinPcsVerify.bindBound`).
* **`verifyBoundAll_model`**: on the descriptor and the binding word `0` (the statement
  `lean_arena::statement_words` writes for an opening inside a proof without a word claim) the
  entry decides as `BinPcsVerify.verifyBound` (from `BinPcsCVerify.verifyBoundC_model`).

The word claim's branch is proved in `BinPcsCWcVerify` (`verifyBoundAll_words_model`), the bare
binding in `BinPcsCBare`.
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

/-- Word `wcBase` is the second word after the descriptor. -/
theorem wcBase_model (hr : RowOk r) : (wcBase W).toNat = 11 + r.folds.length := by
  show (11 + nStages W).toNat = _
  rw [UInt64.toNat_add, nStages_model (Xw := Xw) ms r pf claims hr]
  have := hr.nst
  simp only [UInt64.reduceToNat]
  omega

/-- Word `wcBase + k` is word `k + 1` after the descriptor. -/
theorem rd_after (hr : RowOk r) (k : Nat) (hk : k < 2 ^ 32) :
    rd W (wcBase W + UInt64.ofNat k) = UInt64.ofNat (Xw.getD (k + 1) 0) := by
  have hb := wcBase_model (Xw := Xw) ms r pf claims hr
  have := hr.nst
  have hk' : (wcBase W + UInt64.ofNat k).toNat = 10 + r.folds.length + (k + 1) := by
    rw [UInt64.toNat_add, hb, toNat_ofNat_lt (by omega)]; omega
  rw [rd_model, hk', dw_after]

/-- The binding word is the first word after the descriptor. -/
theorem bindW_model (hr : RowOk r) : bindW W = UInt64.ofNat (Xw.getD 0 0) := by
  have := hr.nst
  have hk : (10 + nStages W).toNat = 10 + r.folds.length + 0 := by
    rw [UInt64.toNat_add, nStages_model (Xw := Xw) ms r pf claims hr]
    simp only [UInt64.reduceToNat]
    omega
  show rd W (10 + nStages W) = _
  rw [rd_model, hk, dw_after]

/-- The statement carries a word claim exactly when the second word after the descriptor is not
zero. -/
theorem wcPresent_model (hr : RowOk r) : wcPresent W = (UInt64.ofNat (Xw.getD 1 0) != 0) := by
  show (rd W (wcBase W) != 0) = _
  have h := rd_after (Xw := Xw) ms r pf claims hr 0 (by decide)
  rw [show wcBase W + UInt64.ofNat 0 = wcBase W from UInt64.add_zero _] at h
  rw [h]

/-- **Binding word `0` aligns the transcript** (`BinPcsVerify.bindBound`, an opening inside a
proof), whatever the token. -/
theorem bindC_inProof (hr : RowOk r) (h0 : Xw.getD 0 0 = 0) (rh : UInt64) (tk : Tok) :
    bindC (H := W) rh tk = { tk with tr := bindBound tk.tr } := by
  have hb : bindW W = 0 := by rw [bindW_model (Xw := Xw) ms r pf claims hr, h0]; rfl
  unfold bindC
  rw [hb, ite_eq_right (show ¬ (((0 : UInt64) == 1) = true) by decide)]
  rfl

/-- **The one entry decides as the bound verifier** on the statement of an opening inside a proof
without a word claim (the descriptor and the binding word `0`): the hypotheses of
`BinPcsCVerify.verifyBoundC_model` but its binding, who discharges them as there. -/
theorem verifyBoundAll_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := V (descriptorWords ms r ++ [0]) pf claims) rh tk).ok =
      (tk.ok && (verifyBound ms r root claims pf tk.tr).isOk) := by
  have hr' := RowOk.of hr
  have h := BinPcsCVerify.verifyBoundC_model (Xw := [0]) ms r pf claims hr hdb bytes hdec hcs root tk hl hw hds rh hrh hroot
    (bindBound tk.tr) (fun _ => bindC_inProof (Xw := [0]) ms r pf claims hr' rfl rh tk)
  have hbw : bindW (V (descriptorWords ms r ++ [0]) pf claims) = 0 := by
    rw [bindW_model (Xw := [0]) ms r pf claims hr']; rfl
  have hp : wcPresent (V (descriptorWords ms r ++ [0]) pf claims) = false := by
    rw [wcPresent_model (Xw := [0]) ms r pf claims hr']; rfl
  unfold verifyBoundAll
  rw [hbw, hp, ite_eq_left (show (0 : UInt64) ≤ 1 by decide), ite_eq_right (show ¬ (false = true) by decide)]
  exact h

end entry

#assert_std_axioms wcBase_model rd_after bindW_model wcPresent_model bindC_inProof verifyBoundAll_model

end Dsig.Verifier.BinPcsCWords
