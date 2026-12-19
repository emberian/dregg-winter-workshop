import Dsig.Verifier.BinPcsCWcLoops

/-!
# The one entry `BinPcsC.verifyBoundAll` on a statement with a word claim

The hiding opening's verifier runs `bp_verify_bound` on `descriptorWords ms r ++ wcWords wc`
(`lean_arena::statement_words`), and `verifyBoundAll` takes its branch `verifyBoundWC`. At the
model instance over any `Permutation`:

* `sumcheckWC_model`: the compiled sum-check's last check with the word claim conjoins
  `UniformZkByteVerify.sumcheckOkWithWords` (`σ + η^K value`, `W~(r') + η^K V~(r')`);
* `verifyBoundWC_model`, `verifyBoundAll_words_model`: the entry decides as `verifyBoundWords`,
  the bound verifier with a word claim at the statement's Merkle suite;
* `verifyBoundWords_turboShake`: at the suite `UniformZkByteVerify.verifyBoundWithWords` fixes,
  `verifyBoundWords` is `verifyBoundWithWords` with the claim present.

Each theorem is about the definition the native code runs. -/

namespace Dsig.Verifier.BinPcsCWcVerify

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCWcLoops
open Dsig.Verifier.BinPcsCCols (toNat_small)
open Dsig.Verifier.BinPcsCCoins (pairsFlat pairsFlat_length)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine.UniformZkByteVerify (WordClaim wcBad sumcheckOkWithWords)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- **The bound verifier with a claim on the committed words** at the Merkle suite `ms`:
`BinPcsVerify.verifyBound` with `wcBad` among the claim checks and `sumcheckOkWithWords` for the
sum-check's last check (`UniformZkByteVerify.verifyBoundWithWords` at `ms`). -/
def verifyBoundWords [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (t : Transcript) : Except Err Unit :=
  if claimsBad r claims then .error .claims else
  if wcBad r claims.length (some wc) then .error .claims else
  if shapeBad r claims pf then .error .shape else
  let c := coinsBound ms r pf t
  if !colsOk claims pf then .error .ringSwitch else
  if !sumcheckOkWithWords r claims (some wc) pf c then .error .sumcheck else
  if r.powBits = 0 ∧ pf.nonce ≠ 0 then .error .shape else
  if c.powWord % 2 ^ r.powBits != 0 then .error .pow else
  if !pf.canopies.isEmpty then .error .shape else
  queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx

/-- At the suite and the permutation `verifyBoundWithWords` fixes (`turboShake` at the target's
digest width; `Permutation.keccak`, the instance it is elaborated at), the two are one
definition. -/
theorem verifyBoundWords_turboShake (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (t : Transcript) :
    verifyBoundWords (.turboShake r.target.digestBytes) r root claims wc pf t =
      Dsig.Spine.UniformZkByteVerify.verifyBoundWithWords r root claims (some wc) pf t := by
  simp only [verifyBoundWords, Dsig.Spine.UniformZkByteVerify.verifyBoundWithWords]

theorem verifyBoundWords_isOk [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (t : Transcript) (hcb : claimsBad r claims = false)
    (hwb : wcBad r claims.length (some wc) = false) (hsb : shapeBad r claims pf = false) :
    (verifyBoundWords ms r root claims wc pf t).isOk =
      (decide (colsOk claims pf = true ∧ sumcheckOkWithWords r claims (some wc) pf (coinsBound ms r pf t) = true ∧
          (r.powBits = 0 → pf.nonce = 0) ∧ (coinsBound ms r pf t).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []) &&
        (queryPhase ms r root pf ((coinsBound ms r pf t).rs.take (totalFolds r)) pf.final (coinsBound ms r pf t).qIdx).isOk) := by
  unfold verifyBoundWords
  simp only [hcb, hwb, hsb, Bool.false_eq_true, ↓reduceIte]
  generalize coinsBound ms r pf t = c
  by_cases h1 : colsOk claims pf = true <;> by_cases h2 : sumcheckOkWithWords r claims (some wc) pf c = true <;>
    by_cases h3 : (r.powBits = 0 ∧ pf.nonce ≠ 0) <;> by_cases h4 : c.powWord % 2 ^ r.powBits = 0 <;>
    by_cases h5 : pf.canopies = [] <;>
    simp only [h3, ↓reduceIte] <;> simp_all [Except.isOk, Except.toBool, List.isEmpty_iff]

section entry

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) (wc : WordClaim)

local notation "WW" => V (descriptorWords ms r ++ wcWords wc) pf claims

/-- **The compiled sum-check's last check with the word claim is `sumcheckOkWithWords`.** On a
row with `rowOk`, claims and a proof the code takes, a word claim of fewer than `2^24` terms
whose indices are words, and a token whose scratch list holds after `pre` the coins `c`: the
compiled `sumcheckWC` conjoins `sumcheckOkWithWords r claims (some wc) pf c` with `ok` and only
appends to the two scratch lists. -/
theorem sumcheckWC_model (hr : rowOk r = true) (hcl : claimsBad r claims = false) (hsh : shapeBad r claims pf = false)
    (hn : wc.terms.length < 2 ^ 24) (hidx : ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (c : Coins) (hcrs : c.rs.length = r.bitVars - 6) (pre : List E) (tk : Tok)
    (hs : tk.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs) (hl : tk.s.length < 2 ^ 29 + 2 ^ 20)
    (hw : tk.ws.length < 2 ^ 29 + 2 ^ 25) :
    ∃ sx wsx, sx.length < 2 ^ 26 ∧ wsx.length = 4160 ∧ sumcheckWC (H := WW) (UInt64.ofNat pre.length) tk =
      { tk with s := tk.s ++ sx, ws := tk.ws ++ wsx, ok := tk.ok && sumcheckOkWithWords r claims (some wc) pf c } := by
  have hr' := RowOk.of hr
  have hbv := hr'.bv70
  have hb6 := hr'.bv6
  have hpl : pre.length + 2 + 2 * (r.bitVars - 6) ≤ tk.s.length := by rw [hs]; simp [pairsFlat_length, hcrs]; omega
  have hK : claims.length ≤ 1024 := by
    simp only [claimsBad, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcl; omega
  obtain ⟨tk2, tk3, tk4, sx, wsx, h1, hsig, hloop, h3, hfe, h4, hwe, h4e, hsxl, hwxl⟩ :=
    BinPcsCAlgebra.sumcheck_parts (Xw := wcWords wc) ms r pf claims hr hcl hsh c hcrs pre tk hs hl hw
  obtain ⟨hwvU, htfU, hfvU, hKU, heta, halpha, hc2, hrb, hnt⟩ :=
    BinPcsCAlgebra.sumcheck_nums (Xw := wcWords wc) ms r pf claims hr c pre tk hs hl
  refine ⟨sx, wsx, hsxl, hwxl, ?_⟩
  unfold sumcheckWC
  dsimp only
  rw [heta, halpha, hwvU, htfU, hfvU, hKU, hc2, hrb, hnt, h1, m_len (descriptorWords ms r ++ wcWords wc) pf claims tk]
  rw [h3, h4, m_assertZero]
  -- the pieces
  have hek : etaPowGo (H := WW) c.eta (UInt64.ofNat claims.length) Ops.one =
      (List.range claims.length).foldl (fun p _ => mul p c.eta) one :=
    etaPowGo_model _ _ _ c.eta claims.length Ops.one (by omega)
  have hval := wcValue_model ms r pf claims wc hr' hn
  have hmle : wcMleGo (H := WW) tk4 (UInt64.ofNat (pre.length + 2)) (UInt64.ofNat (r.bitVars - 6)) (wcBase WW) 0
      (wcTerms WW) Ops.zero = wc.mle (c.rs.map Prod.fst) := by
    apply wcMle_model ms r pf claims wc hr' hn hidx tk4 (pre.length + 2) (r.bitVars - 6) _ (by omega) (by simp [hcrs])
      (by omega)
    intro j hj
    obtain ⟨a1, -⟩ := BinPcsCAlgebra.coin_at pre sx c.eta c.alpha c.rs j (by omega)
    rw [h4e]
    show (tk.s ++ sx).getD _ zero = _
    rw [hs, a1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    generalize c.rs[j]? = o
    cases o <;> rfl
  obtain ⟨xs, hxs⟩ : ∃ xs : E, Ops.add (H := WW) (sigGo (H := WW) tk2 (UInt64.ofNat tk.s.length) c.alpha 0 320)
      (Ops.mul (etaPowGo (H := WW) c.eta (UInt64.ofNat claims.length) Ops.one)
        (extW (H := WW) (wcBase WW + 1 + 6 * wcTerms WW) 0 5)) = xs := ⟨_, rfl⟩
  have hxs' : xs = add (sigmaOf pf claims.length c.eta c.alpha)
      (mul ((List.range claims.length).foldl (fun p _ => mul p c.eta) one) wc.value) := by
    rw [← hxs]
    show add (show E from sigGo (H := WW) tk2 (UInt64.ofNat tk.s.length) c.alpha 0 320)
      (mul (show E from etaPowGo (H := WW) c.eta (UInt64.ofNat claims.length) Ops.one)
        (show E from extW (H := WW) (wcBase WW + 1 + 6 * wcTerms WW) 0 5)) = _
    rw [hsig, hek, hval]
  rw [hxs]
  have hz : Ops.add (H := WW) (claimLoop (H := WW) tk2 (UInt64.ofNat (pre.length + 2))
      (UInt64.ofNat (r.bitVars - 6 - r.finalVars)) 0 (UInt64.ofNat (r.bitVars - 6)) xs)
      (Ops.mul (Ops.get (H := WW) tk3 (Ops.len (H := WW) tk3 - 1))
        (Ops.add (Ops.get (H := WW) tk4 (Ops.len (H := WW) tk4 - 1))
          (Ops.mul (etaPowGo (H := WW) c.eta (UInt64.ofNat claims.length) Ops.one)
            (wcMleGo (H := WW) tk4 (UInt64.ofNat (pre.length + 2)) (UInt64.ofNat (r.bitVars - 6)) (wcBase WW) 0
              (wcTerms WW) Ops.zero)))) =
      add (claimGo pf (r.bitVars - 6 - r.finalVars) 0 xs c.rs)
        (mul (finalEvalOf r.finalVars pf.final ((c.rs.map Prod.fst).drop (totalFolds r)))
          (add (wEvalOf claims c.eta c.alpha (c.rs.map Prod.fst))
            (mul ((List.range claims.length).foldl (fun p _ => mul p c.eta) one) (wc.mle (c.rs.map Prod.fst))))) := by
    rw [hloop, hfe, hwe, hek, hmle]; rfl
  rw [hz, decide_add_eq_zero, h4e, hxs']
  unfold sumcheckOkWithWords
  rfl

/-- **What the compiled checks before the query phase leave, with the word claim**
(`BinPcsCAlgebra.algebraWith_model` at `sumcheckWC`): as `algebra_model`, with
`sumcheckOkWithWords` for `sumcheckOk`. -/
theorem algebraWC_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hcb : claimsBad r claims = false) (hsb : shapeBad r claims pf = false)
    (hwc : wc.terms.length < 2 ^ 24 ∧ ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) :
    ∃ (tr' : Transcript) (last' : UInt64) (sx : List E) (wsx : List UInt64), sx.length < 2 ^ 26 ∧ wsx.length = 4160 ∧
      algebraWC (H := WW) tk =
        { tr := tr',
          s := tk.s ++ (coinsBound ms r pf tk.tr).eta :: (coinsBound ms r pf tk.tr).alpha ::
            pairsFlat (coinsBound ms r pf tk.tr).rs ++ sx,
          ws := tk.ws ++ ((coinsBound ms r pf tk.tr).powWord :: (coinsBound ms r pf tk.tr).qIdx).map UInt64.ofNat ++ wsx,
          last := last',
          ok := tk.ok && decide (colsOk claims pf = true ∧
            sumcheckOkWithWords r claims (some wc) pf (coinsBound ms r pf tk.tr) = true ∧
            (r.powBits = 0 → pf.nonce = 0) ∧ (coinsBound ms r pf tk.tr).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []),
          ds := tk.ds } := by
  rw [BinPcsCAlgebra.algebraWC_eq]
  exact BinPcsCAlgebra.algebraWith_model ms r pf claims (sumcheckWC (H := WW)) (sumcheckOkWithWords r claims (some wc) pf)
    (fun c pre tk hcrs hs hl hw => sumcheckWC_model ms r pf claims wc hr hcb hsb hwc.1 hwc.2 c hcrs pre tk hs hl hw)
    hr hdb bytes hdec hcs hcb tk hl hw

/-- **The compiled verifier with a word claim decides as `verifyBoundWords`.** At the model
instance over any `Permutation`, for every Merkle suite of a wire width, every row with `rowOk`,
every claim list a machine holds, every word claim of fewer than `2^24` terms whose indices are
words (what `lean_arena::statement_words` can write), every proof `decodeProof` returns, every
token with lists shorter than `2^29` and the root the digest `rh` names: `verifyBoundWC` at the
statement `descriptorWords ms r ++ wcWords wc` keeps `ok` exactly when it was set and
`verifyBoundWords` accepts on the token's transcript. The hypotheses are discharged as in
`BinPcsCVerify.verifyBoundC_model`; `hwc` by the Rust's `WordClaim` (a `usize` index, a
`Vec` of terms). -/
theorem verifyBoundWC_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hwc : wc.terms.length < 2 ^ 24 ∧ ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundWC (H := WW) rh tk).ok = (tk.ok && (verifyBoundWords ms r root claims wc pf tk.tr).isOk) := by
  have hr' := RowOk.of hr
  have heq : verifyBoundWC (H := WW) rh tk = if wordsOk WW && room (H := WW) tk && claimsOk WW && wcOk WW && shapeOk WW
      then BinPcsCVerify.tailC ms r pf claims (wcWords wc) (Ops.len (H := WW) tk) (Ops.lenW (H := WW) tk) rh
        (algebraWC (H := WW) tk) else refuse (H := WW) tk := rfl
  rw [heq, BinPcsCCoins.wordsOk_model (Xw := wcWords wc) pf claims ms r hr,
    BinPcsCAlgebra.room_true (Xw := wcWords wc) ms r pf claims tk (by omega) (by omega),
    BinPcsCChecks.claimsOk_model (Xw := wcWords wc) ms r hr pf claims hcs.1 hcs.2,
    wcOk_model ms r pf claims wc hr' hcs.1 hwc.1 hwc.2,
    BinPcsCFits.shapeOk_model_of_decode (Xw := wcWords wc) ms r hr claims ms.db bytes pf hdec hcs.1]
  cases hcb : claimsBad r claims
  · cases hv : wc.valid r claims.length
    · have hwb : wcBad r claims.length (some wc) = true := by simp [wcBad, hv]
      simp only [Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
      simp [verifyBoundWords, hcb, hwb, Except.isOk, Except.toBool]
    · have hwb : wcBad r claims.length (some wc) = false := by simp [wcBad, hv]
      cases hsb : shapeBad r claims pf
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [verifyBoundWords_isOk ms r root claims wc pf tk.tr hcb hwb hsb]
        have hfinal : pf.final.length = 2 ^ r.finalVars + 1 := by
          have h := hsb
          simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
          exact h.1.2
        obtain ⟨tr', last', sx, wsx, hsxl, hwxl, he⟩ := algebraWC_model ms r pf claims wc hr hdb bytes hdec hcs
          hcb hsb hwc tk hl hw
        have hcrs := (BinPcsCAlgebra.coinsBound_facts ms r pf hr tk.tr).1
        have hql : (coinsBound ms r pf tk.tr).qIdx.length = r.queries := by
          rw [BinPcsCCoins.coinsBound_eq (pf := pf)]; exact BinPcsCCoins.sampleQueries_length _ _ _
        have hqlt : ∀ q ∈ (coinsBound ms r pf tk.tr).qIdx, q < 2 ^ (d0 r - r.folds.headD 0) := by
          rw [BinPcsCCoins.coinsBound_eq (pf := pf)]; exact BinPcsCVerify.sampleQueries_lt _ _ _
        rw [he, m_len, m_lenW, BinPcsCVerify.tail_model ms r pf claims hr hdb bytes hdec root tk hl hw hds rh hrh hroot _
          hcrs hql hqlt hfinal tr' last' sx wsx hsxl hwxl, Bool.and_assoc]
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
        simp [verifyBoundWords, hcb, hwb, hsb, Except.isOk, Except.toBool]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
    simp [verifyBoundWords, hcb, Except.isOk, Except.toBool]

/-- **The one entry decides as the bound verifier with the word claim** on the statement
`descriptorWords ms r ++ wcWords wc` (the hiding opening's statement words): the hypotheses of
`verifyBoundWC_model`. -/
theorem verifyBoundAll_words_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hwc : wc.terms.length < 2 ^ 24 ∧ ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := WW) rh tk).ok = (tk.ok && (verifyBoundWords ms r root claims wc pf tk.tr).isOk) := by
  have hp := BinPcsCWords.wcPresent_model (Xw := wcWords wc) ms r pf claims (RowOk.of hr)
  rw [wcWords_head] at hp
  have h1 : (UInt64.ofNat (1 + wc.terms.length) != 0) = true := by
    apply bne_iff_ne.2
    intro h
    have := congrArg UInt64.toNat h
    rw [toNat_small (by omega)] at this
    simp at this
  rw [h1] at hp
  unfold verifyBoundAll
  rw [hp]
  exact verifyBoundWC_model ms r pf claims wc hr hdb bytes hdec hcs hwc root tk hl hw hds rh hrh hroot

end entry

#assert_std_axioms verifyBoundWords_turboShake verifyBoundWords_isOk sumcheckWC_model algebraWC_model
  verifyBoundWC_model verifyBoundAll_words_model

end Dsig.Verifier.BinPcsCWcVerify
