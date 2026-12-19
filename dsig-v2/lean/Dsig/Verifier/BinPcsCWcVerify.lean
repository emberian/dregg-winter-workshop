import Dsig.Verifier.BinPcsCWcLoops
import Dsig.Spine.OpeningHonest

/-!
# The one entry `BinPcsC.verifyBoundAll` on a statement with a word claim

An opening with a claim on the committed words runs `bp_verify_bound` on
`descriptorWords ms r ++ b :: wcWords wc` (`lean_arena::statement_words`: the binding word `b`,
then the claim), and `verifyBoundAll` takes its branch `verifyBoundWC`. The model of both
bindings is one definition over the coins, `verifyWordsAt` (`BinPcsVerify.verifyAt` with `wcBad`
among the claim checks and `sumcheckOkWithWords` for the sum-check's last check):
`verifyBoundWords` at the coins of an opening inside a proof (`coinsBound`), `verifyWords` at
those of a bare opening, whose statement absorbs the claim (`wcBindWords`, as
`bind_pcs_statement` does). At the model instance over any `Permutation`:

* `sumcheckWC_model`: the compiled sum-check's last check with the word claim conjoins
  `UniformZkByteVerify.sumcheckOkWithWords` (`σ + η^K value`, `W~(r') + η^K V~(r')`);
* `verifyBoundWC_model`: the branch decides as `verifyWordsAt` at the coins `coinsFrom` draws from
  the transcript the binding leaves;
* `verifyBoundAll_words_model`: at binding word `0` the entry decides as `verifyBoundWords`
  (the bare binding's, `verifyWords`, is `BinPcsCBare.verifyBoundAll_bare_words_model`);
* `verifyBoundWords_turboShake`: at the suite `UniformZkByteVerify.verifyBoundWithWords` fixes,
  `verifyBoundWords` is `verifyBoundWithWords` with the claim present. `verifyWords` has no
  counterpart there: no model of the bare opening with a word claim existed before it.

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

/-- **The verifier's checks with a claim on the committed words, at the coins `c`**:
`BinPcsVerify.verifyAt` with `wcBad` among the claim checks and `sumcheckOkWithWords` for the
sum-check's last check. -/
def verifyWordsAt [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (c : Coins) : Except Err Unit :=
  if claimsBad r claims then .error .claims else
  if wcBad r claims.length (some wc) then .error .claims else
  if shapeBad r claims pf then .error .shape else
  if !colsOk claims pf then .error .ringSwitch else
  if !sumcheckOkWithWords r claims (some wc) pf c then .error .sumcheck else
  if r.powBits = 0 ∧ pf.nonce ≠ 0 then .error .shape else
  if c.powWord % 2 ^ r.powBits != 0 then .error .pow else
  if !pf.canopies.isEmpty then .error .shape else
  queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx

/-- **The bound verifier with a claim on the committed words** at the Merkle suite `ms`
(`verify_bound_with_words`, `UniformZkByteVerify.verifyBoundWithWords` at `ms`): `verifyWordsAt` at
the coins of an opening inside a proof (`coinsBound`). -/
def verifyBoundWords [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (t : Transcript) : Except Err Unit :=
  verifyWordsAt ms r root claims wc pf (coinsBound ms r pf t)

/-- The words a bare opening's statement absorbs for a word claim (`bind_pcs_statement`): the
number of terms, then per term its index and its weight's limbs, then the value's limbs (the
statement's section `wcWords` after its first word). -/
def wcBindWords (wc : WordClaim) : List Nat := wc.terms.length :: (wcWords wc).tail

/-- **The bare verifier with a claim on the committed words** (`pcs::verify_with_words`):
`verifyWordsAt` at the coins of the bare transcript, whose statement absorbs the claim after the
evaluation claims (`bindStatementWith` with `wcBindWords`). -/
def verifyWords [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (t : Transcript) : Except Err Unit :=
  verifyWordsAt ms r root claims wc pf (coinsFrom ms r pf (bindStatementWith ms r root claims (wcBindWords wc) t))

/-- At the suite and the permutation `verifyBoundWithWords` fixes (`turboShake` at the target's
digest width; `Permutation.keccak`, the instance it is elaborated at), the two are one
definition. -/
theorem verifyBoundWords_turboShake (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (t : Transcript) :
    verifyBoundWords (.turboShake r.target.digestBytes) r root claims wc pf t =
      Dsig.Spine.UniformZkByteVerify.verifyBoundWithWords r root claims (some wc) pf t := by
  simp only [verifyBoundWords, verifyWordsAt, Dsig.Spine.UniformZkByteVerify.verifyBoundWithWords]

theorem verifyWordsAt_isOk [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (wc : WordClaim) (pf : Proof) (c : Coins) (hcb : claimsBad r claims = false)
    (hwb : wcBad r claims.length (some wc) = false) (hsb : shapeBad r claims pf = false) :
    (verifyWordsAt ms r root claims wc pf c).isOk =
      (decide (colsOk claims pf = true ∧ sumcheckOkWithWords r claims (some wc) pf c = true ∧
          (r.powBits = 0 → pf.nonce = 0) ∧ c.powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []) &&
        (queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx).isOk) := by
  unfold verifyWordsAt
  simp only [hcb, hwb, hsb, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : colsOk claims pf = true <;> by_cases h2 : sumcheckOkWithWords r claims (some wc) pf c = true <;>
    by_cases h3 : (r.powBits = 0 ∧ pf.nonce ≠ 0) <;> by_cases h4 : c.powWord % 2 ^ r.powBits = 0 <;>
    by_cases h5 : pf.canopies = [] <;>
    simp only [h3, ↓reduceIte] <;> simp_all [Except.isOk, Except.toBool, List.isEmpty_iff]

section entry

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) (wc : WordClaim) (b : Nat)

local notation "WW" => V (descriptorWords ms r ++ b :: wcWords wc) pf claims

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
    BinPcsCAlgebra.sumcheck_parts (Xw := b :: wcWords wc) ms r pf claims hr hcl hsh c hcrs pre tk hs hl hw
  obtain ⟨hwvU, htfU, hfvU, hKU, heta, halpha, hc2, hrb, hnt⟩ :=
    BinPcsCAlgebra.sumcheck_nums (Xw := b :: wcWords wc) ms r pf claims hr c pre tk hs hl
  refine ⟨sx, wsx, hsxl, hwxl, ?_⟩
  unfold sumcheckWC
  dsimp only
  rw [heta, halpha, hwvU, htfU, hfvU, hKU, hc2, hrb, hnt, h1, m_len (descriptorWords ms r ++ b :: wcWords wc) pf claims tk]
  rw [h3, h4, m_assertZero]
  -- the pieces
  have hek : etaPowGo (H := WW) c.eta (UInt64.ofNat claims.length) Ops.one =
      (List.range claims.length).foldl (fun p _ => mul p c.eta) one :=
    etaPowGo_model _ _ _ c.eta claims.length Ops.one (by omega)
  have hval := wcValue_model ms r pf claims wc b hr' hn
  have hmle : wcMleGo (H := WW) tk4 (UInt64.ofNat (pre.length + 2)) (UInt64.ofNat (r.bitVars - 6)) (wcBase WW) 0
      (wcTerms WW) Ops.zero = wc.mle (c.rs.map Prod.fst) := by
    apply wcMle_model ms r pf claims wc b hr' hn hidx tk4 (pre.length + 2) (r.bitVars - 6) _ (by omega) (by simp [hcrs])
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
          s := tk.s ++ (coinsFrom ms r pf tk.tr).eta :: (coinsFrom ms r pf tk.tr).alpha ::
            pairsFlat (coinsFrom ms r pf tk.tr).rs ++ sx,
          ws := tk.ws ++ ((coinsFrom ms r pf tk.tr).powWord :: (coinsFrom ms r pf tk.tr).qIdx).map UInt64.ofNat ++ wsx,
          last := last',
          ok := tk.ok && decide (colsOk claims pf = true ∧
            sumcheckOkWithWords r claims (some wc) pf (coinsFrom ms r pf tk.tr) = true ∧
            (r.powBits = 0 → pf.nonce = 0) ∧ (coinsFrom ms r pf tk.tr).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []),
          ds := tk.ds } := by
  rw [BinPcsCAlgebra.algebraWC_eq]
  exact BinPcsCAlgebra.algebraWith_model ms r pf claims (sumcheckWC (H := WW)) (sumcheckOkWithWords r claims (some wc) pf)
    (fun c pre tk hcrs hs hl hw => sumcheckWC_model ms r pf claims wc b hr hcb hsb hwc.1 hwc.2 c hcrs pre tk hs hl hw)
    hr hdb bytes hdec hcs hcb tk hl hw

/-- **The compiled verifier with a word claim decides as `verifyWordsAt` at the coins of its
binding.** At the model instance over any `Permutation`, for every Merkle suite of a wire width,
every row with `rowOk`, every claim list a machine holds, every word claim of fewer than `2^24`
terms whose indices are words (what `lean_arena::statement_words` can write), every proof
`decodeProof` returns, every token with lists shorter than `2^29`, the root the digest `rh` names,
every binding word `b` and the transcript `T` the statement's binding leaves on claims the code
takes (`hb`: `BinPcsCWords.bindC_inProof` at `b = 0`, `BinPcsCBare.bindC_bare_words` at `b = 1`):
`verifyBoundWC` at the statement `descriptorWords ms r ++ b :: wcWords wc` keeps `ok` exactly when
it was set and `verifyWordsAt` accepts at the coins `coinsFrom` draws from `T`. The hypotheses
are discharged as in `BinPcsCVerify.verifyBoundC_model`; `hwc` by the Rust's `WordClaim` (a
`usize` index, a `Vec` of terms). -/
theorem verifyBoundWC_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hwc : wc.terms.length < 2 ^ 24 ∧ ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) (T : Transcript)
    (hb : claimsBad r claims = false → bindC (H := WW) rh tk = { tk with tr := T }) :
    (verifyBoundWC (H := WW) rh tk).ok = (tk.ok && (verifyWordsAt ms r root claims wc pf (coinsFrom ms r pf T)).isOk) := by
  have hr' := RowOk.of hr
  have heq : verifyBoundWC (H := WW) rh tk = if wordsOk WW && room (H := WW) tk && claimsOk WW && wcOk WW && shapeOk WW
      then BinPcsCVerify.tailC ms r pf claims (b :: wcWords wc) (Ops.len (H := WW) (bindC (H := WW) rh tk))
        (Ops.lenW (H := WW) (bindC (H := WW) rh tk)) rh (algebraWC (H := WW) (bindC (H := WW) rh tk))
      else refuse (H := WW) tk := rfl
  rw [heq, BinPcsCCoins.wordsOk_model (Xw := b :: wcWords wc) pf claims ms r hr,
    BinPcsCAlgebra.room_true (Xw := b :: wcWords wc) ms r pf claims tk (by omega) (by omega),
    BinPcsCChecks.claimsOk_model (Xw := b :: wcWords wc) ms r hr pf claims hcs.1 hcs.2,
    wcOk_model ms r pf claims wc b hr' hcs.1 hwc.1 hwc.2,
    BinPcsCFits.shapeOk_model_of_decode (Xw := b :: wcWords wc) ms r hr claims ms.db bytes pf hdec hcs.1]
  cases hcb : claimsBad r claims
  · cases hv : wc.valid r claims.length
    · have hwb : wcBad r claims.length (some wc) = true := by simp [wcBad, hv]
      simp only [Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
      simp [verifyWordsAt, hcb, hwb, Except.isOk, Except.toBool]
    · have hwb : wcBad r claims.length (some wc) = false := by simp [wcBad, hv]
      cases hsb : shapeBad r claims pf
      · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [verifyWordsAt_isOk ms r root claims wc pf _ hcb hwb hsb, hb hcb]
        have hfinal : pf.final.length = 2 ^ r.finalVars + 1 := by
          have h := hsb
          simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
          exact h.1.2
        obtain ⟨tk0, htk0⟩ : ∃ tk0 : Tok, tk0 = { tk with tr := T } := ⟨_, rfl⟩
        rw [← htk0]
        have hl0 : tk0.s.length < 2 ^ 29 := by rw [htk0]; exact hl
        have hw0 : tk0.ws.length < 2 ^ 29 := by rw [htk0]; exact hw
        have hds0 : tk0.ds.length < 2 ^ 29 := by rw [htk0]; exact hds
        have hrh0 : rh.toNat < tk0.ds.length := by rw [htk0]; exact hrh
        have hroot0 : tk0.ds.getD rh.toNat [] = root := by rw [htk0]; exact hroot
        have hok0 : tk0.ok = tk.ok := by rw [htk0]
        have htr0 : tk0.tr = T := by rw [htk0]
        obtain ⟨tr', last', sx, wsx, hsxl, hwxl, he⟩ := algebraWC_model ms r pf claims wc b hr hdb bytes hdec hcs
          hcb hsb hwc tk0 hl0 hw0
        rw [htr0] at he
        have hcrs := (BinPcsCAlgebra.coinsFrom_facts ms r pf hr T).1
        have hql : (coinsFrom ms r pf T).qIdx.length = r.queries := by
          rw [BinPcsCCoins.coinsFrom_eq (pf := pf)]; exact BinPcsCCoins.sampleQueries_length _ _ _
        have hqlt : ∀ q ∈ (coinsFrom ms r pf T).qIdx, q < 2 ^ (d0 r - r.folds.headD 0) := by
          rw [BinPcsCCoins.coinsFrom_eq (pf := pf)]; exact BinPcsCVerify.sampleQueries_lt _ _ _
        rw [he, m_len, m_lenW, BinPcsCVerify.tail_model ms r pf claims hr hdb bytes hdec root tk0 hl0 hw0 hds0 rh hrh0 hroot0 _
          hcrs hql hqlt hfinal tr' last' sx wsx hsxl hwxl, Bool.and_assoc, hok0]
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
        simp [verifyWordsAt, hcb, hwb, hsb, Except.isOk, Except.toBool]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
    simp [verifyWordsAt, hcb, Except.isOk, Except.toBool]

/-- The statement `descriptorWords ms r ++ b :: wcWords wc` carries a word claim. -/
theorem wcPresent_words (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) : wcPresent WW = true := by
  rw [BinPcsCWords.wcPresent_model (Xw := b :: wcWords wc) ms r pf claims hr, List.getD_cons_succ, wcWords_head]
  apply bne_iff_ne.2
  intro h
  have := congrArg UInt64.toNat h
  rw [toNat_small (by omega)] at this
  simp at this

/-- **The one entry decides as the bound verifier with the word claim** on the statement of an
opening inside a proof with a word claim, `descriptorWords ms r ++ 0 :: wcWords wc` (the hiding
opening's statement words): the hypotheses of `verifyBoundWC_model` but its binding. -/
theorem verifyBoundAll_words_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hwc : wc.terms.length < 2 ^ 24 ∧ ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := V (descriptorWords ms r ++ 0 :: wcWords wc) pf claims) rh tk).ok =
      (tk.ok && (verifyBoundWords ms r root claims wc pf tk.tr).isOk) := by
  have hr' := RowOk.of hr
  have hbw : bindW (V (descriptorWords ms r ++ 0 :: wcWords wc) pf claims) = 0 := by
    rw [BinPcsCWords.bindW_model (Xw := 0 :: wcWords wc) ms r pf claims hr']; rfl
  unfold verifyBoundAll
  rw [hbw, ite_eq_left (show (0 : UInt64) ≤ 1 by decide), wcPresent_words ms r pf claims wc 0 hr' hwc.1, ite_eq_left rfl]
  exact verifyBoundWC_model ms r pf claims wc 0 hr hdb bytes hdec hcs hwc root tk hl hw hds rh hrh hroot
    (bindBound tk.tr) (fun _ => BinPcsCWords.bindC_inProof (Xw := 0 :: wcWords wc) ms r pf claims hr' rfl rh tk)

end entry

/-! ## What an accept with a word claim establishes, and how often it can happen

`verifyWordsAt` accepts only when the checks `Dsig.Spine.binPcsVerifyAt` counts accept with the
word claim batched in (`withWord`: `σ + η^K value` and `W~(r') + η^K V~(r')`), so
`Row.OpeningSound` bounds the coins on which the compiled entry with a word claim accepts. -/

section sound

open Dsig.Spine (binPcsVerifyAt withWord WordClaimOn BinPcsMember wordTrue wordCount
  CWYZ26_AffineBaseFoldSound coinPairs committedBitTable)
open Dsig.Piop.Twist (tuples)
open Dsig.ConcreteSecurity (Frac words)

/-- The word claim as the soundness model reads it: its terms and its value. -/
def wcOn (wc : WordClaim) : WordClaimOn E := (wc.terms, wc.value)

/-- `W~(r')` with the word claim, as `sumcheckOkWithWords` forms it: `wEvalOf` plus `η^K V~(r')`. -/
def wEvalOfWords (claims : List (List E × E)) (wc : WordClaim) (η α : E) (rp : List E) : E :=
  withWord claims.length η (wEvalOf claims η α rp) (some (wc.mle rp))

/-- **An accept of the verifier with a word claim is an accept of the soundness model.** If
`verifyWordsAt` accepts at a plan-table row `r` and the coins `c`, the grinding word passes and
`binPcsVerifyAt` accepts at the row's shape and those coins with the word claim (`wcOn wc`), the
prover strategy read from the proof (`ringPOf` from `σ + η^K value`) and the verifier's
`wEvalOfWords`. `BinPcsVerify.verifyAt_accept_binPcsVerifyAt` is the same statement without a
word claim; both are `BinPcsVerify.checks_accept_binPcsVerifyAt`. -/
theorem verifyWordsAt_accept [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes)
    (claims : List (List E × E)) (wc : WordClaim) (pf : Proof) (c : Coins)
    (h : verifyWordsAt ms r root claims wc pf c = .ok ()) :
    (c.powWord % 2 ^ r.powBits == 0 &&
      binPcsVerifyAt bin320 r.shape claims (some (wcOn wc)) (laneEvalsOf pf)
        (ringPOf r claims (some wc.value) pf) (finalOf pf) (finalEvalOf r.finalVars)
        (wEvalOfWords claims wc) (baseFoldOf ms r root pf) c.eta c.alpha c.rs c.qIdx) = true := by
  unfold verifyWordsAt at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hsh
  split at h; · cases h
  rename_i hcols
  split at h; · cases h
  rename_i hsc
  split at h; · cases h
  split at h; · cases h
  rename_i hpow
  split at h; · cases h
  have hsc' : sumcheckOkWithWords r claims (some wc) pf c = true := by simpa using hsc
  unfold sumcheckOkWithWords at hsc'
  exact checks_accept_binPcsVerifyAt ms r root claims (some (wcOn wc)) (wEvalOfWords claims wc) pf c
    (by simpa using hsh) (by simpa using hcols) (of_decide_eq_true hsc') (by simpa using hpow) h

/-- **The bound verifier with a word claim** (the hiding opening's): `verifyWordsAt_accept` at the
coins `coinsBound` draws. -/
theorem verifyBoundWords_accept [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes)
    (claims : List (List E × E)) (wc : WordClaim) (pf : Proof) (t : Transcript)
    (h : verifyBoundWords ms r root claims wc pf t = .ok ()) :
    let c := coinsBound ms r pf t
    (c.powWord % 2 ^ r.powBits == 0 &&
      binPcsVerifyAt bin320 r.shape claims (some (wcOn wc)) (laneEvalsOf pf)
        (ringPOf r claims (some wc.value) pf) (finalOf pf) (finalEvalOf r.finalVars)
        (wEvalOfWords claims wc) (baseFoldOf ms r root pf) c.eta c.alpha c.rs c.qIdx) = true :=
  verifyWordsAt_accept ms r root claims wc pf _ h

/-- The code's check of the word claim leaves room for it in the batch: `wcBad` false (`wcOk`,
`wcOk_model`) means fewer than `1024` evaluation claims, so `K + 1 ≤ Row.maxClaims`. -/
theorem batch_le_maxClaims_of_wcBad (r : Row) (claims : List (List E × E)) (wc : WordClaim)
    (h : wcBad r claims.length (some wc) = false) :
    claims.length + wordCount (some (wcOn wc)) ≤ Dsig.ConcreteSecurity.BinPcsPlan.Row.maxClaims := by
  simp only [wcBad, Bool.not_eq_false', WordClaim.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  show claims.length + 1 ≤ 1024
  omega

/-- **`binPcs_opening_sound` with a word claim, about the verifier that runs.** At every row
whose opening statement holds (`Row.OpeningSound`: the hiding rows, `hidingRows_opening`, and every
uniform plan's row, `uniformPlanCandidates_valid`) at `GF(2^320)`, for the evaluation claims and
the word claim of an opening (`hK`: `batch_le_maxClaims_of_wcBad`, the code's own `wcOk`), with
the verifier's pieces in `binPcsVerifyAt` (those `verifyWordsAt_accept` shows an accept reaches)
and the proof's messages as the prover strategy: the grinding check and the soundness model accept
on at most `2^-openingBits` of the joint grinding words and coins, under `[CWYZ26]` for the query
phase `baseFoldOf`, honest list members for `finalEvalOf` and `wEvalOfWords`, every member false on
some evaluation claim or on the word claim, and no Merkle collision. The batch is charged for
`K + 1` claims. -/
theorem verifyWords_opening_sound [Permutation] (ms : MerkleSuite) (r : Row) (hr : r.OpeningSound)
    (h320 : r.target.fieldBits = 320) (root : Bytes) (pf : Proof)
    (N : Nat) (hN : 0 < N) (claims : List (List E × E)) (wc : WordClaim)
    (hK : claims.length + wordCount (some (wcOn wc)) ≤ Dsig.ConcreteSecurity.BinPcsPlan.Row.maxClaims)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (merkleCollision : Prop) (members : List (BinPcsMember bin320))
    (hhonest : ∀ m ∈ members, m.Honest r.shape claims (some (wcOn wc)) (finalEvalOf r.finalVars)
      (wEvalOfWords claims wc))
    (hbf : ∀ η α, CWYZ26_AffineBaseFoldSound bin320 r.shape (baseFoldOf ms r root pf η α)
      (members.map BinPcsMember.trueFinal) merkleCollision)
    (hfalse : ∀ m ∈ members, (∃ cl ∈ claims, ¬ Dsig.Spine.Claim.Holds (committedBitTable m.wTable) cl) ∨
      wc.value ≠ wordTrue m.wTable wc.terms)
    (hnocoll : ¬ merkleCollision) :
    let p := r.shape
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let AllCoinsPow := coinPairs (List.range (N * 2 ^ r.powBits)) AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ r.powBits == 0) &&
      binPcsVerifyAt bin320 p claims (some (wcOn wc)) (laneEvalsOf pf)
        (ringPOf r claims (some wc.value) pf) (finalOf pf) (finalEvalOf r.finalVars)
        (wEvalOfWords claims wc) (baseFoldOf ms r root pf) c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg r.openingBits :=
  hr bin320 h320.symm N hN claims (some (wcOn wc)) hK hclLen
    (laneEvalsOf pf) (ringPOf r claims (some wc.value) pf) (finalOf pf) (finalEvalOf r.finalVars)
    (wEvalOfWords claims wc) (baseFoldOf ms r root pf) merkleCollision members hhonest hbf
    (fun m hm => (hfalse m hm).imp id fun h => ⟨wcOn wc, rfl, h⟩) hnocoll

/-! ### The honest member with a word claim

`hhonest` of `verifyWords_opening_sound` has an instance at every word: the member `pcs::open`
folds (`OpeningHonest.honestMember` with the deployed operator) against `claimWeight`, the
ring-switching weight with the word claim's terms batched in. Its sum starts at the verifier's
batch (`OpeningHonest.claimWeight_start`) and its weight extends to `wEvalOfWords`
(`mle_claimWeight`, through `eqAtIndex` being the extension of an index's indicator). -/

open Dsig.Spine.UniformZkByteCodec (eqAtIndex)
open LawfulCommRing
open Dsig.Crypto.RingSwitchSubfield (ind)
open Dsig.Spine (bitsNat)
open Dsig.Category (mle)
open Dsig.Spine.BinPcsVerifyEval (mle_add' mle_mul' mle_zero' wEvalOf_eq_mle)
open Dsig.Spine.OpeningHonest (wordInd claimWeight claimWeight_honest honestMember yOp yHigh leading)

/-- Factors of `eqAtIndex` from position `k`: `Π_t (if bit (k + t) of i then x_t else 1 + x_t)`. -/
theorem zipIdx_foldl_mul (i : Nat) : ∀ (l : List E) (k : Nat) (a : E),
    (l.zipIdx k).foldl (fun acc (p : E × Nat) => mul acc (if i.testBit p.2 then p.1 else add one p.1)) a =
      mul a ((l.zipIdx k).foldl (fun acc (p : E × Nat) => mul acc (if i.testBit p.2 then p.1 else add one p.1)) one)
  | [], _, a => by simp [mul_one]
  | x :: l, k, a => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [zipIdx_foldl_mul i l (k + 1), zipIdx_foldl_mul i l (k + 1) (mul one _), one_mul, mul_assoc]

theorem zipIdx_foldl_shift : ∀ (l : List E) (k i : Nat),
    (l.zipIdx (k + 1)).foldl (fun acc (p : E × Nat) => mul acc (if i.testBit p.2 then p.1 else add one p.1)) one =
      (l.zipIdx k).foldl (fun acc (p : E × Nat) => mul acc (if (i / 2).testBit p.2 then p.1 else add one p.1)) one
  | [], _, _ => rfl
  | x :: l, k, i => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [zipIdx_foldl_mul i l (k + 1 + 1), zipIdx_foldl_mul (i / 2) l (k + 1), zipIdx_foldl_shift l (k + 1) i,
      Nat.testBit_div_two]

theorem eqAtIndex_cons (r : E) (rs : List E) (i : Nat) :
    eqAtIndex (r :: rs) i = mul (if i.testBit 0 then r else add one r) (eqAtIndex rs (i / 2)) := by
  unfold eqAtIndex
  simp only [List.zipIdx, List.zipIdx_cons, List.foldl_cons]
  rw [zipIdx_foldl_mul i rs 1, zipIdx_foldl_shift rs 0 i, one_mul]

/-- **The indicator of `i` extends to `eqAtIndex`.** -/
theorem mle_ind_eqAtIndex : ∀ (rp : List E) (i : Nat), i < 2 ^ rp.length →
    mle rp (fun bs => ind (decide (bitsNat bs = i))) = eqAtIndex rp i
  | [], i, h => by
    have : i = 0 := by simp at h; omega
    subst this; rfl
  | r :: rs, i, h => by
    have hlt : i / 2 < 2 ^ rs.length := by rw [List.length_cons, Nat.pow_succ] at h; omega
    have ih := mle_ind_eqAtIndex rs (i / 2) hlt
    rw [eqAtIndex_cons]
    simp only [mle]
    by_cases hb : i % 2 = 1
    · have hf : (fun bs => (ind (decide (bitsNat (false :: bs) = i)) : E)) = fun _ => zero := funext fun bs => by
        simp only [bitsNat, Bool.false_eq_true, ↓reduceIte]
        rw [decide_eq_false (by omega)]; rfl
      have ht : (fun bs => (ind (decide (bitsNat (true :: bs) = i)) : E)) =
          fun bs => ind (decide (bitsNat bs = i / 2)) := funext fun bs => by
        simp only [bitsNat, ↓reduceIte]
        congr 1; exact decide_eq_decide.mpr ⟨fun e => by omega, fun e => by omega⟩
      rw [hf, ht, mle_zero', ih, show i.testBit 0 = true by simp [Nat.testBit_zero, hb]]
      simp only [↓reduceIte]
      field_alg
    · have hf : (fun bs => (ind (decide (bitsNat (false :: bs) = i)) : E)) =
          fun bs => ind (decide (bitsNat bs = i / 2)) := funext fun bs => by
        simp only [bitsNat, Bool.false_eq_true, ↓reduceIte]
        congr 1; exact decide_eq_decide.mpr ⟨fun e => by omega, fun e => by omega⟩
      have ht : (fun bs => (ind (decide (bitsNat (true :: bs) = i)) : E)) = fun _ => zero := funext fun bs => by
        simp only [bitsNat, ↓reduceIte]
        rw [decide_eq_false (by omega)]; rfl
      rw [hf, ht, mle_zero', ih, show i.testBit 0 = false by simp [Nat.testBit_zero]; omega]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hn : sub zero (eqAtIndex rs (i / 2)) = eqAtIndex rs (i / 2) := by
        rw [show sub zero (eqAtIndex rs (i / 2)) = neg (eqAtIndex rs (i / 2)) by field_alg, neg_eq]
      rw [hn]
      field_alg

theorem mle_wordInd (rp : List E) : ∀ (terms : List (Nat × E)) (A : List Bool → E),
    (∀ t ∈ terms, t.1 < 2 ^ rp.length) →
    mle rp (fun bs => terms.foldl (fun acc t => add acc (mul t.2 (ind (decide (bitsNat bs = t.1))))) (A bs)) =
      terms.foldl (fun acc t => add acc (mul t.2 (eqAtIndex rp t.1))) (mle rp A)
  | [], _, _ => rfl
  | t :: ts, A, h => by
    simp only [List.foldl_cons]
    rw [mle_wordInd rp ts (fun bs => add (A bs) (mul t.2 (ind (decide (bitsNat bs = t.1)))))
      (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')), mle_add', mle_mul',
      mle_ind_eqAtIndex rp t.1 (h t List.mem_cons_self)]

/-- **The weight with the word claim extends to the verifier's `wEvalOfWords`.** -/
theorem mle_claimWeight (claims : List (List E × E)) (wc : WordClaim) (rp : List E)
    (hidx : ∀ t ∈ wc.terms, t.1 < 2 ^ rp.length) (hcl : ∀ cl ∈ claims, cl.1.length = 6 + rp.length)
    (η α : E) :
    mle rp (claimWeight rp.length claims (some (wcOn wc)) η α) = wEvalOfWords claims wc η α rp := by
  show mle rp (fun bs => add (Dsig.Spine.BinPcsVerifySound.wf rp.length claims η α bs)
      (mul (Dsig.Spine.etaPow η claims.length) (wordInd wc.terms bs))) =
    add (wEvalOf claims η α rp) (mul (Dsig.Spine.etaPow η claims.length) (wc.mle rp))
  rw [mle_add', mle_mul', wEvalOf_eq_mle claims η α rp hcl]
  have h := mle_wordInd rp wc.terms (fun _ => zero) hidx
  rw [mle_zero'] at h
  exact congrArg (fun z => add _ (mul _ z)) h

/-- The code's check of the word claim puts its indices on the cube: `wcBad` false (`wcOk`). -/
theorem idx_lt_of_wcBad (r : Row) (claims : List (List E × E)) (wc : WordClaim)
    (h : wcBad r claims.length (some wc) = false) : ∀ t ∈ wc.terms, t.1 < 2 ^ r.shape.wordVars := by
  simp only [wcBad, Bool.not_eq_false', WordClaim.valid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  intro t ht
  exact h.1.2 t ht

/-- The member `pcs::open` folds for the word `w`, against the weight with the word claim. -/
def deployedWordMember (r : Row) (w : Nat → GF2_64) (claims : List (List E × E)) (wc : WordClaim) :
    Dsig.Spine.BinPcsMember bin320 :=
  honestMember (yOp (leading r)) (yHigh (wordVars r) (leading r)) r.shape.wordVars r.shape.totalFolds
    r.finalVars (claimWeight r.shape.wordVars claims (some (wcOn wc))) w

/-- **`hhonest` of `verifyWords_opening_sound` holds at the member of every word.** At a row
whose final polynomial has at most as many variables as the word (the hypothesis of
`OpeningHonest.honestMembers_deployed`), for claims on `6 + wordVars` variables and a word claim
the code accepts (`idx_lt_of_wcBad`). -/
theorem deployedWordMember_honest (r : Row) (hfv : r.finalVars ≤ r.shape.wordVars)
    (claims : List (List E × E)) (hcl : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars)
    (wc : WordClaim) (hidx : ∀ t ∈ wc.terms, t.1 < 2 ^ r.shape.wordVars) (w : Nat → GF2_64) :
    (deployedWordMember r w claims wc).Honest r.shape claims (some (wcOn wc)) (finalEvalOf r.finalVars)
      (wEvalOfWords claims wc) :=
  claimWeight_honest r.shape hfv claims (some (wcOn wc)) (fun x hx t ht => by cases hx; exact hidx t ht)
    (wEvalOfWords claims wc) (fun η α rs hrs => by
      have h := mle_claimWeight claims wc (rs.map Prod.fst) (by rw [List.length_map, hrs]; exact hidx)
        (by rw [List.length_map, hrs]; exact hcl) η α
      rw [List.length_map, hrs] at h
      exact h) _ _ w

end sound

#assert_std_axioms verifyBoundWords_turboShake verifyWordsAt_isOk sumcheckWC_model algebraWC_model
  verifyBoundWC_model wcPresent_words verifyBoundAll_words_model verifyWordsAt_accept
  verifyBoundWords_accept batch_le_maxClaims_of_wcBad verifyWords_opening_sound eqAtIndex_cons
  mle_ind_eqAtIndex mle_wordInd mle_claimWeight idx_lt_of_wcBad deployedWordMember_honest

end Dsig.Verifier.BinPcsCWcVerify
