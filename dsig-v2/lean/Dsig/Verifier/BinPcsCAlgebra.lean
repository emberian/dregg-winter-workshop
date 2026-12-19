import Dsig.Verifier.BinPcsCWEval

/-! # The compiled checks before the query phase are `BinPcsVerify.verifyAt`'s

At the model instance (`BinPcsCModel.instModel`, over any `Permutation`):

* `sumcheckC_model`: from a scratch list holding the coins (`eta`, `alpha`, then each round's
  pair), the compiled sum-check's last check conjoins `sumcheckOk` with `ok` and only appends to
  the scratch lists;
* `algebraChecked_model`: **the compiled evaluation up to the query phase** (`algebraChecked`,
  the export `bp_algebra`) is not refused exactly when every check `verifyAt` makes before
  its query phase passes (`verifyAt_ok_iff` without its last conjunct), at the coins
  `coinsFrom` draws from the transcript the statement's binding leaves, for every Merkle suite of a wire width, every
  row with `rowOk` (`descriptorRows_rowOk`), every claim list a machine holds and every proof
  `decodeProof` returns. -/

namespace Dsig.Verifier.BinPcsCAlgebra

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCoins (pairsFlat pairsFlat_length coinsFrom_eq foldStages_length runRounds_length drawWord_lt
  sampleQueries_length coinsAfter_model)
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul colsC_model)
open Dsig.Verifier.BinPcsCSigma (ofNat_add_one sigGo_model pushComb_model claimLoop_model)
open Dsig.Verifier.BinPcsCFinal (getD_block getD_prefix gd_lt finalEvalC_model)
open Dsig.Verifier.BinPcsCWEval (wEvalC_model)
open Dsig.Verifier.BinPcsCFits (Fits decodeProof_fits)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine (packedRow combinedProverLane)
open Dsig.Crypto.RingSwitchSubfield (sigma cl ofLimb0)
open Dsig.Piop.UniPoly (evalCoeffs)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

theorem pairsFlat_getD : ∀ (l : List (E × E)) (j : Nat), j < l.length →
    (pairsFlat l).getD (2 * j) zero = (l.getD j (zero, zero)).1 ∧
      (pairsFlat l).getD (2 * j + 1) zero = (l.getD j (zero, zero)).2
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | p :: l, j + 1, h => by
    obtain ⟨h1, h2⟩ := pairsFlat_getD l j (by simp at h; omega)
    refine ⟨?_, ?_⟩
    · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; simpa [pairsFlat] using h1
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega]; simpa [pairsFlat] using h2

/-- The coins' pair `j` on a scratch list that holds `eta`, `alpha` and the pairs after `pre`. -/
theorem coin_at (pre X : List E) (eta alpha : E) (rs : List (E × E)) (j : Nat) (hj : j < rs.length) :
    (pre ++ eta :: alpha :: pairsFlat rs ++ X).getD (pre.length + 2 + 2 * j) zero = (rs.getD j (zero, zero)).1 ∧
      (pre ++ eta :: alpha :: pairsFlat rs ++ X).getD (pre.length + 2 + 2 * j + 1) zero = (rs.getD j (zero, zero)).2 := by
  have hl : 2 * j + 1 < (pairsFlat rs).length := by rw [pairsFlat_length]; omega
  obtain ⟨h1, h2⟩ := pairsFlat_getD rs j hj
  rw [List.append_assoc, show pre.length + 2 + 2 * j = pre.length + (2 * j + 1 + 1) by omega,
    show pre.length + (2 * j + 1 + 1) + 1 = pre.length + (2 * j + 1 + 1 + 1) by omega, getD_block, getD_block]
  simp only [List.cons_append, List.getD_cons_succ]
  rw [getD_prefix _ _ _ (by omega), getD_prefix _ _ _ (by omega), h1, h2]
  exact ⟨rfl, rfl⟩

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

/-- The last value of a token's scratch list, read back at `len - 1`. -/
theorem get_last' (tk : Tok) (L : List E) (x : E) (hs : tk.s = L ++ [x]) (h : L.length + 1 < 2 ^ 64) :
    Ops.get (H := W) tk (Ops.len (H := W) tk - 1) = x := by
  rw [m_get, m_len, hs, List.length_append, List.length_singleton, (toNat_ofNat_succ_pred (n := L.length) h).2,
    toNat_small (by omega), show L.length = L.length + 0 from rfl, getD_block]
  rfl

omit [Permutation] in
theorem totalFolds_eq : totalFolds r = r.bitVars - 6 - r.finalVars := rfl

include ms in
/-- The statement's numbers and the coins `eta`, `alpha` as the sum-check reads them. -/
theorem sumcheck_nums (hr : rowOk r = true) (c : Coins) (pre : List E) (tk : Tok)
    (hs : tk.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs) (hl : tk.s.length < 2 ^ 29 + 2 ^ 20) :
    BinPcsC.wordVars W = UInt64.ofNat (r.bitVars - 6) ∧
    BinPcsC.totalFolds W = UInt64.ofNat (r.bitVars - 6 - r.finalVars) ∧
    finalVars W = UInt64.ofNat r.finalVars ∧ Ops.claim W 0 0 = UInt64.ofNat claims.length ∧
    Ops.get (H := W) tk (UInt64.ofNat pre.length) = c.eta ∧
    Ops.get (H := W) tk (UInt64.ofNat pre.length + 1) = c.alpha ∧
    UInt64.ofNat pre.length + 2 = UInt64.ofNat (pre.length + 2) ∧
    UInt64.ofNat (pre.length + 2) + 2 * UInt64.ofNat (r.bitVars - 6 - r.finalVars) =
      UInt64.ofNat (pre.length + 2 + 2 * (r.bitVars - 6 - r.finalVars)) ∧
    UInt64.ofNat (r.bitVars - 6) - UInt64.ofNat (r.bitVars - 6 - r.finalVars) = UInt64.ofNat r.finalVars := by
  have hr' := RowOk.of hr
  have hbv := hr'.bv70
  have hfv := hr'.fv
  have hpl : pre.length + 2 ≤ tk.s.length := by rw [hs]; simp
  have hwvU : BinPcsC.wordVars W = UInt64.ofNat (r.bitVars - 6) := by
    rw [← wordVars_model (Xw := Xw) ms r pf claims hr', UInt64.ofNat_toNat]
  have htfU : BinPcsC.totalFolds W = UInt64.ofNat (r.bitVars - 6 - r.finalVars) := by
    apply UInt64.toNat_inj.1
    rw [totalFolds_model (Xw := Xw) ms r pf claims hr', toNat_small (by omega)]; rfl
  have hfvU : finalVars W = UInt64.ofNat r.finalVars := by
    rw [← finalVars_model (Xw := Xw) ms r pf claims hr', UInt64.ofNat_toNat]
  have hKU : Ops.claim W 0 0 = UInt64.ofNat claims.length := rfl
  have heta : Ops.get (H := W) tk (UInt64.ofNat pre.length) = c.eta := by
    rw [m_get, toNat_small (by omega), hs, show pre.length = pre.length + 0 from rfl, getD_block]; rfl
  have halpha : Ops.get (H := W) tk (UInt64.ofNat pre.length + 1) = c.alpha := by
    rw [m_get, ofNat_add_one, toNat_small (by omega), hs, show pre.length + 1 = pre.length + 1 from rfl, getD_block]; rfl
  have hc2 : UInt64.ofNat pre.length + 2 = UInt64.ofNat (pre.length + 2) := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_add]
  have hrb : UInt64.ofNat (pre.length + 2) + 2 * UInt64.ofNat (r.bitVars - 6 - r.finalVars) =
      UInt64.ofNat (pre.length + 2 + 2 * (r.bitVars - 6 - r.finalVars)) := by
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add]
  have hnt : UInt64.ofNat (r.bitVars - 6) - UInt64.ofNat (r.bitVars - 6 - r.finalVars) = UInt64.ofNat r.finalVars := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [toNat_small (by omega), toNat_small (by omega)]; omega)),
      toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]
    omega
  exact ⟨hwvU, htfU, hfvU, hKU, heta, halpha, hc2, hrb, hnt⟩

include ms in
/-- **The compiled sum-check's parts.** On a row with `rowOk`, claims and a proof the code takes
(`claimsBad`, `shapeBad` false), and a token whose scratch list holds after `pre` the coins `c`
(`eta`, `alpha`, a pair per round, as `BinPcsC.coinsAfter` pushes them): the combined lanes are
pushed (`tk2`) and `sigGo` reads `sigmaOf` from them; `claimLoop` from any claim `x` is the
model's `claimGo` from `x`; `finalEvalC` (`tk3`) pushes `P_low~(r_tail)` last; `wEvalC` (`tk4`)
pushes `W~(r')` last; and `tk4` only appends to the token's two scratch lists. `sumcheckC_model`
and the word claim's `sumcheckWC` are both assembled from these. -/
theorem sumcheck_parts (hr : rowOk r = true) (hcl : claimsBad r claims = false) (hsh : shapeBad r claims pf = false)
    (c : Coins) (hcrs : c.rs.length = r.bitVars - 6) (pre : List E) (tk : Tok)
    (hs : tk.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs) (hl : tk.s.length < 2 ^ 29 + 2 ^ 20)
    (hw : tk.ws.length < 2 ^ 29 + 2 ^ 25) :
    ∃ (tk2 tk3 tk4 : Tok) (sx : List E) (wsx : List UInt64),
      pushComb (H := W) c.eta (UInt64.ofNat claims.length) 0 64 tk = tk2 ∧
      sigGo (H := W) tk2 (UInt64.ofNat tk.s.length) c.alpha 0 320 = sigmaOf pf claims.length c.eta c.alpha ∧
      (∀ x : E, claimLoop (H := W) tk2 (UInt64.ofNat (pre.length + 2))
          (UInt64.ofNat (r.bitVars - 6 - r.finalVars)) 0 (UInt64.ofNat (r.bitVars - 6)) x =
        claimGo pf (r.bitVars - 6 - r.finalVars) 0 x c.rs) ∧
      finalEvalC (H := W) (UInt64.ofNat (pre.length + 2 + 2 * (r.bitVars - 6 - r.finalVars))) (UInt64.ofNat r.finalVars)
        (UInt64.ofNat r.finalVars) tk2 = tk3 ∧
      Ops.get (H := W) tk3 (Ops.len (H := W) tk3 - 1) =
        finalEvalOf r.finalVars pf.final ((c.rs.map Prod.fst).drop (totalFolds r)) ∧
      wEvalC (H := W) c.eta c.alpha (UInt64.ofNat (pre.length + 2)) (UInt64.ofNat (r.bitVars - 6)) tk3 = tk4 ∧
      Ops.get (H := W) tk4 (Ops.len (H := W) tk4 - 1) = wEvalOf claims c.eta c.alpha (c.rs.map Prod.fst) ∧
      tk4 = { tk with s := tk.s ++ sx, ws := tk.ws ++ wsx } ∧ sx.length < 2 ^ 26 ∧ wsx.length = 4160 := by
  have hr' := RowOk.of hr
  have hbv := hr'.bv70
  have hfv := hr'.fv
  have hfv16 := hr'.fv16
  -- the claims and the proof's lengths
  simp only [claimsBad, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false, bne_iff_ne, ne_eq,
    Decidable.not_not] at hcl
  obtain ⟨⟨_, hK⟩, hclb⟩ := hcl
  have hK : claims.length ≤ 1024 := by omega
  have hcl6 : ∀ cl ∈ claims, cl.1.length = 6 + (r.bitVars - 6) := fun cl h => by rw [hclb cl h]; have := hr'.bv6; omega
  have hfin : pf.final.length = 2 ^ r.finalVars + 1 := by
    simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsh
    exact hsh.1.2
  have hsl : tk.s.length = pre.length + 2 + 2 * (r.bitVars - 6) := by
    rw [hs]; simp [pairsFlat_length, hcrs]; omega
  -- the combined lanes
  have hpc := pushComb_model (descriptorWords ms r ++ Xw) pf claims c.eta claims.length (by omega) 0 64 (by omega) tk
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, show (UInt64.ofNat 64 : UInt64) = 64 from rfl] at hpc
  generalize hcomb : (List.range' 0 64).map (combinedProverLane claims.length (laneEvalsOf pf) (show E from c.eta)) = comb at hpc
  have hcombl : comb.length = 64 := by rw [← hcomb]; simp
  generalize htk2 : ({ tk with s := tk.s ++ comb } : Tok) = tk2 at hpc
  have hs2l : tk2.s.length = tk.s.length + 64 := by rw [← htk2]; simp [hcombl]
  have hs2 : tk2.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs ++ comb := by rw [← htk2]; show tk.s ++ comb = _; rw [hs]
  -- the claim the rounds end at
  have hsig := sigGo_model (descriptorWords ms r ++ Xw) pf claims tk2 tk.s.length (by omega) c.alpha 320 0 (by omega)
  have hsig' : (show E from sigGo (H := W) tk2 (UInt64.ofNat tk.s.length) c.alpha (UInt64.ofNat 0) (UInt64.ofNat 320)) =
      sigmaOf pf claims.length c.eta c.alpha := by
    rw [hsig, sigmaOf_eq]
    unfold sigma
    have hcl : cl 320 (fun j => (ofLimb0 (packedRow (fun u => tk2.s.getD (tk.s.length + u) zero) (0 + j)) : E)) =
        cl 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length (laneEvalsOf pf) c.eta) k)) := by
      apply congrArg (cl 320)
      funext j
      rw [Nat.zero_add]
      apply congrArg ofLimb0
      apply packedRow_congr
      intro u hu
      rw [hs2, show tk.s.length + u = (pre ++ c.eta :: c.alpha :: pairsFlat c.rs).length + u by rw [hs], getD_block, ← hcomb,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hu]
      simp only [Option.map_some, Option.getD_some, Nat.zero_add, Nat.one_mul]
    rw [hcl]
  have hrs : ((List.range' 0 (r.bitVars - 6)).map fun j =>
      (tk2.s.getD (pre.length + 2 + 2 * j) zero, tk2.s.getD (pre.length + 2 + 2 * j + 1) zero)) = c.rs := by
    conv => rhs; rw [← Dsig.Verifier.BinPcsCCoins.map_range_getD c.rs (zero, zero)]
    rw [hcrs, ← List.range_eq_range']
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    obtain ⟨a1, a2⟩ := coin_at pre comb c.eta c.alpha c.rs j (by omega)
    rw [hs2, a1, a2]
  -- `P_low~(r_tail)`
  obtain ⟨mf, hmfl, hfe⟩ := finalEvalC_model (descriptorWords ms r ++ Xw) pf claims r.finalVars hfv16 (by omega)
    (pre.length + 2 + 2 * (r.bitVars - 6 - r.finalVars)) r.finalVars
    (fun j => (c.rs.getD (r.bitVars - 6 - r.finalVars + j) (zero, zero)).1) tk2
    (fun j hj => by
      obtain ⟨a1, -⟩ := coin_at pre comb c.eta c.alpha c.rs (r.bitVars - 6 - r.finalVars + j) (by omega)
      refine ⟨by rw [hs2]; simp [pairsFlat_length, hcrs]; omega, ?_⟩
      rw [hs2, ← a1]; congr 1; omega)
    (by rw [hs2]; simp [pairsFlat_length, hcrs, hcombl]; omega) (by omega)
  have hfev : (List.range r.finalVars).map (fun j => (c.rs.getD (r.bitVars - 6 - r.finalVars + j) (zero, zero)).1) =
      (c.rs.map Prod.fst).drop (totalFolds r) := by
    rw [totalFolds_eq]
    apply List.ext_getElem (by simp [hcrs]; omega)
    intro j h1 _
    have hj : j < r.finalVars := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hfev] at hfe
  generalize hFE : finalEvalOf r.finalVars pf.final ((c.rs.map Prod.fst).drop (totalFolds r)) = FE at hfe
  generalize htk3 : ({ tk2 with s := tk2.s ++ mf ++ [FE] } : Tok) = tk3 at hfe
  have hs3 : tk3.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs ++ (comb ++ mf ++ [FE]) := by
    rw [← htk3]; show tk2.s ++ mf ++ [FE] = _; rw [hs2]; simp only [List.append_assoc]
  have hs3l : tk3.s.length = tk.s.length + 64 + mf.length + 1 := by
    rw [← htk3, ← htk2]; simp [hcombl]; omega
  have hp16 : 2 ^ r.finalVars * (r.finalVars + 2) ≤ 2 ^ 16 * 18 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hfv16) (by omega)
  have hfe' : Ops.get (H := W) tk3 (Ops.len (H := W) tk3 - 1) = FE :=
    get_last' (Xw := Xw) ms r pf claims tk3 (tk2.s ++ mf) FE (by rw [← htk3]) (by rw [List.length_append, hs2l]; omega)
  -- `W~(r')`
  obtain ⟨mw, wsx, hmwl, hwxl, hwe⟩ := wEvalC_model (descriptorWords ms r ++ Xw) pf claims c.eta c.alpha (pre.length + 2) (r.bitVars - 6)
    (by omega) (c.rs.map Prod.fst) (by simp [hcrs]) hcl6 hK tk3
    (fun j hj => by
      obtain ⟨a1, -⟩ := coin_at pre (comb ++ mf ++ [FE]) c.eta c.alpha c.rs j (by omega)
      refine ⟨by rw [hs3l, hsl]; omega, ?_⟩
      rw [hs3, a1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      generalize c.rs[j]? = o
      cases o <;> rfl)
    (by
      rw [hs3l]
      have : 2 ^ 16 * 18 < 2 ^ 21 := by decide
      omega)
    (by rw [← htk3, ← htk2]; show tk.ws.length < 2 ^ 30; omega)
  generalize hWV : wEvalOf claims c.eta c.alpha (c.rs.map Prod.fst) = WV at hwe
  have hwe' : ∀ tk4 : Tok, tk4 = { tk3 with s := tk3.s ++ mw ++ [WV], ws := tk3.ws ++ wsx } →
      Ops.get (H := W) tk4 (Ops.len (H := W) tk4 - 1) = WV := by
    intro tk4 h4
    refine get_last' (Xw := Xw) ms r pf claims tk4 (tk3.s ++ mw) WV (by rw [h4]) ?_
    rw [List.length_append, hs3l]
    have hX : 30000 * claims.length ≤ 30000 * 1024 := Nat.mul_le_mul_left _ hK
    generalize 30000 * claims.length = X at hmwl hX
    omega
  have hf3 : tk3.tr = tk.tr ∧ tk3.ws = tk.ws ∧ tk3.last = tk.last ∧ tk3.ok = tk.ok ∧ tk3.ds = tk.ds := by
    rw [← htk3, ← htk2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨tk2, tk3, _, comb ++ mf ++ [FE] ++ mw ++ [WV], wsx, hpc, hsig', fun x => ?_, hfe, hfe', hwe,
    hwe' _ rfl, ?_, ?_, hwxl⟩
  · have hloop := claimLoop_model (descriptorWords ms r ++ Xw) pf claims tk2 (pre.length + 2) (r.bitVars - 6 - r.finalVars)
      (by omega) (r.bitVars - 6) 0 x (by omega)
    rw [hrs] at hloop
    exact hloop
  · rw [← htk3, ← htk2]
    simp only [List.append_assoc]
  · simp only [List.length_append, List.length_singleton, hcombl]
    have hX : 30000 * claims.length ≤ 30000 * 1024 := Nat.mul_le_mul_left _ hK
    generalize 30000 * claims.length = X at hmwl hX
    generalize 2 ^ r.finalVars * (r.finalVars + 2) = Y at hmfl hp16
    omega

include ms in
/-- **The compiled sum-check's last check is `sumcheckOk`.** On a row with `rowOk`, claims and a
proof the code takes (`claimsBad`, `shapeBad` false), and a token whose scratch list holds after
`pre` the coins `c` (`eta`, `alpha`, a pair per round, as `BinPcsC.coinsAfter` pushes them), the
compiled `sumcheckC` conjoins `sumcheckOk r claims pf c` with `ok`, only appends to the two
scratch lists, and leaves the transcript. -/
theorem sumcheckC_model (hr : rowOk r = true) (hcl : claimsBad r claims = false) (hsh : shapeBad r claims pf = false)
    (c : Coins) (hcrs : c.rs.length = r.bitVars - 6) (pre : List E) (tk : Tok)
    (hs : tk.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs) (hl : tk.s.length < 2 ^ 29 + 2 ^ 20)
    (hw : tk.ws.length < 2 ^ 29 + 2 ^ 25) :
    ∃ sx wsx, sx.length < 2 ^ 26 ∧ wsx.length = 4160 ∧ sumcheckC (H := W) (UInt64.ofNat pre.length) tk =
      { tk with s := tk.s ++ sx, ws := tk.ws ++ wsx, ok := tk.ok && sumcheckOk r claims pf c } := by
  obtain ⟨tk2, tk3, tk4, sx, wsx, h1, hsig, hloop, h3, hfe, h4, hwe, h4e, hsxl, hwxl⟩ :=
    sumcheck_parts (Xw := Xw) ms r pf claims hr hcl hsh c hcrs pre tk hs hl hw
  obtain ⟨hwvU, htfU, hfvU, hKU, heta, halpha, hc2, hrb, hnt⟩ := sumcheck_nums (Xw := Xw) ms r pf claims hr c pre tk hs hl
  refine ⟨sx, wsx, hsxl, hwxl, ?_⟩
  unfold sumcheckC
  dsimp only
  rw [heta, halpha, hwvU, htfU, hfvU, hKU, hc2, hrb, hnt, h1, m_len (descriptorWords ms r ++ Xw) pf claims tk]
  rw [h3, h4, m_assertZero]
  have hz : Ops.add (H := W) (claimLoop (H := W) tk2 (UInt64.ofNat (pre.length + 2))
      (UInt64.ofNat (r.bitVars - 6 - r.finalVars)) 0 (UInt64.ofNat (r.bitVars - 6))
      (sigGo (H := W) tk2 (UInt64.ofNat tk.s.length) c.alpha 0 320))
      (Ops.mul (Ops.get (H := W) tk3 (Ops.len (H := W) tk3 - 1)) (Ops.get (H := W) tk4 (Ops.len (H := W) tk4 - 1))) =
      add (claimGo pf (r.bitVars - 6 - r.finalVars) 0 (sigmaOf pf claims.length c.eta c.alpha) c.rs)
        (mul (finalEvalOf r.finalVars pf.final ((c.rs.map Prod.fst).drop (totalFolds r)))
          (wEvalOf claims c.eta c.alpha (c.rs.map Prod.fst))) := by
    rw [hsig, hloop, hfe, hwe]; rfl
  rw [hz, decide_add_eq_zero, h4e]
  unfold sumcheckOk
  dsimp only
  rw [totalFolds_eq]

/-- `room` holds on lists shorter than `2^30`. -/
theorem room_true (tk : Tok) (hl : tk.s.length < 2 ^ 30) (hw : tk.ws.length < 2 ^ 30) : room (H := W) tk = true := by
  simp only [room, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  rw [m_len, m_lenW, toNat_small (by omega), toNat_small (by omega)]
  exact ⟨hl, hw⟩

omit [Permutation] in
theorem one_ne_zero_E : (one : E) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm

/-- The coins `coinsFrom` draws: a pair per word variable, a grinding word below `2^64`. -/
theorem coinsFrom_facts (hr : rowOk r = true) (t : Transcript) :
    (coinsFrom ms r pf t).rs.length = r.bitVars - 6 ∧ (coinsFrom ms r pf t).powWord < 2 ^ 64 := by
  have hr' := RowOk.of hr
  rw [coinsFrom_eq (pf := pf)]
  dsimp only
  refine ⟨?_, drawWord_lt _⟩
  simp only [List.length_append, foldStages_length, runRounds_length, hr'.sum]
  have := hr'.fv
  show r.bitVars - 6 - r.finalVars + r.finalVars = r.bitVars - 6
  omega

variable (Xw) in
/-- The checks before the query phase with the sum-check's last check `sc` (`algebra` with
`sumcheckC`, `algebraWC` with `sumcheckWC`), at the model. -/
def algebraWith (sc : UInt64 → Tok → Tok) (tk : Tok) : Tok :=
  let c0 := Ops.len (H := W) tk
  let w0 := Ops.lenW (H := W) tk
  let t := colsC (H := W) (BinPcsC.coinsAfter (H := W) tk)
  let t := sc c0 t
  if powOk W (Ops.getW (H := W) t w0) then t else Ops.assertZero t (Ops.one : W)

theorem algebra_eq (tk : Tok) : algebra (H := W) tk = algebraWith ms r pf claims Xw (sumcheckC (H := W)) tk := rfl

theorem algebraWC_eq (tk : Tok) : algebraWC (H := W) tk = algebraWith ms r pf claims Xw (sumcheckWC (H := W)) tk := rfl

/-- **What the compiled checks before the query phase leave, for any last check of the
sum-check** `sc` that conjoins a verdict `B` of the coins and only appends to the scratch lists
(`sumcheckC_model`, and the word claim's `sumcheckWC`). At the model instance over any
`Permutation`, on a row with `rowOk`, a Merkle suite of a wire width, claims and a proof the code
takes (`claimsBad`, `shapeBad` false; the proof one `decodeProof` returns) and a token whose
scratch lists are shorter than `2^29`: `algebra` pushes the coins `coinsFrom` draws (`eta`,
`alpha`, every round's pair) then fewer than `2^26` other values, appends the grinding word, the
drawn indices and 4,160 other words, leaves the digest list, and sets `ok` exactly when it was set
and the column checks, `B` and the grinding checks pass. -/
theorem algebraWith_model (sc : UInt64 → Tok → Tok) (B : Coins → Bool)
    (hsc : ∀ (c : Coins) (pre : List E) (tk : Tok), c.rs.length = r.bitVars - 6 →
      tk.s = pre ++ c.eta :: c.alpha :: pairsFlat c.rs → tk.s.length < 2 ^ 29 + 2 ^ 20 → tk.ws.length < 2 ^ 29 + 2 ^ 25 →
      ∃ sx wsx, sx.length < 2 ^ 26 ∧ wsx.length = 4160 ∧
        sc (UInt64.ofNat pre.length) tk = { tk with s := tk.s ++ sx, ws := tk.ws ++ wsx, ok := tk.ok && B c })
    (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hcb : claimsBad r claims = false)
    (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) :
    ∃ (tr' : Transcript) (last' : UInt64) (sx : List E) (wsx : List UInt64), sx.length < 2 ^ 26 ∧ wsx.length = 4160 ∧
      algebraWith ms r pf claims Xw sc tk =
        { tr := tr',
          s := tk.s ++ (coinsFrom ms r pf tk.tr).eta :: (coinsFrom ms r pf tk.tr).alpha ::
            pairsFlat (coinsFrom ms r pf tk.tr).rs ++ sx,
          ws := tk.ws ++ ((coinsFrom ms r pf tk.tr).powWord :: (coinsFrom ms r pf tk.tr).qIdx).map UInt64.ofNat ++ wsx,
          last := last',
          ok := tk.ok && decide (colsOk claims pf = true ∧ B (coinsFrom ms r pf tk.tr) = true ∧
            (r.powBits = 0 → pf.nonce = 0) ∧ (coinsFrom ms r pf tk.tr).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []),
          ds := tk.ds } := by
  have hr' := RowOk.of hr
  have hcb' := hcb
  simp only [claimsBad, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false, bne_iff_ne, ne_eq,
    Decidable.not_not] at hcb'
  obtain ⟨⟨_, hK⟩, hclb⟩ := hcb'
  have h6 : ∀ cl ∈ claims, 6 ≤ cl.1.length := fun cl h => by rw [hclb cl h]; exact hr'.bv6
  obtain ⟨hcrs, hpw⟩ := coinsFrom_facts ms r pf hr tk.tr
  have hql : (coinsFrom ms r pf tk.tr).qIdx.length = r.queries := by
    rw [coinsFrom_eq (pf := pf)]; exact sampleQueries_length _ _ _
  have hcb0 := BinPcsCFits.coinsAfter_model_of_decode (Xw := Xw) ms r hr claims ms.db bytes pf hdec hdb tk
  dsimp only at hcb0
  obtain ⟨hs1, hws1, hok1, hds1⟩ := hcb0
  generalize coinsFrom ms r pf tk.tr = c at hcrs hpw hs1 hws1 hql ⊢
  generalize htk1 : BinPcsC.coinsAfter (H := W) tk = tk1 at hs1 hws1 hok1 hds1
  have hcols := colsC_model (descriptorWords ms r ++ Xw) pf claims (by omega) h6 tk1
  have hrq := hr'.q
  obtain ⟨sx, wsx, hsxl, hwxl, hsc⟩ := hsc c tk.s ({ tk1 with ok := tk1.ok && colsOk claims pf } : Tok) hcrs hs1
    (by show tk1.s.length < _; rw [hs1]; simp [pairsFlat_length, hcrs]; have := hr'.bv70; omega)
    (by show tk1.ws.length < _; rw [hws1]; simp [hql]; omega)
  refine ⟨tk1.tr, tk1.last, sx, wsx, hsxl, hwxl, ?_⟩
  unfold algebraWith
  dsimp only
  rw [m_len (descriptorWords ms r ++ Xw) pf claims tk, m_lenW (descriptorWords ms r ++ Xw) pf claims tk, htk1, hcols, hsc]
  have hgw : ∀ T : Tok, T.ws = tk1.ws ++ wsx → Ops.getW (H := W) T (UInt64.ofNat tk.ws.length) = UInt64.ofNat c.powWord := by
    intro T hT
    rw [m_getW, toNat_small (by omega), hT, hws1, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp
  rw [hgw _ rfl, BinPcsCFits.powOk_model_of_decode (Xw := Xw) ms r hr claims ms.db bytes pf hdec, toNat_small hpw]
  split
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hp
    obtain ⟨⟨hA, hB⟩, hC⟩ := hp
    have hA' : ¬ r.powBits = 0 ∨ pf.nonce = 0 := hA
    show ({ tr := tk1.tr, s := tk1.s ++ sx, ws := tk1.ws ++ wsx, last := tk1.last, ok := tk1.ok && colsOk claims pf && B c, ds := tk1.ds } : Tok) = _
    rw [hs1, hws1, hok1, hds1]
    congr 1
    cases colsOk claims pf <;> cases B c <;> simp [hA', hB, hC]
  · rename_i hp
    have hn : ¬ ((r.powBits = 0 → pf.nonce = 0) ∧ c.powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []) := by
      rintro ⟨a, b, c'⟩
      apply hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
      refine ⟨⟨?_, b⟩, c'⟩
      by_cases h0 : r.powBits = 0
      · exact Or.inr (a h0)
      · exact Or.inl h0
    show ({ tr := tk1.tr, s := tk1.s ++ sx, ws := tk1.ws ++ wsx, last := tk1.last, ok := tk1.ok && colsOk claims pf && B c && decide ((one : E) = zero), ds := tk1.ds } : Tok) = _
    rw [hs1, hws1, hok1, hds1, decide_eq_false one_ne_zero_E,
      decide_eq_false (fun h => hn ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
    simp

/-- **What the compiled checks before the query phase leave** (`algebraWith_model` at
`sumcheckC`, `B = sumcheckOk`): every check `verifyBound` makes before its query phase. -/
theorem algebra_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hcb : claimsBad r claims = false) (hsb : shapeBad r claims pf = false)
    (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) :
    ∃ (tr' : Transcript) (last' : UInt64) (sx : List E) (wsx : List UInt64), sx.length < 2 ^ 26 ∧ wsx.length = 4160 ∧
      algebra (H := W) tk =
        { tr := tr',
          s := tk.s ++ (coinsFrom ms r pf tk.tr).eta :: (coinsFrom ms r pf tk.tr).alpha ::
            pairsFlat (coinsFrom ms r pf tk.tr).rs ++ sx,
          ws := tk.ws ++ ((coinsFrom ms r pf tk.tr).powWord :: (coinsFrom ms r pf tk.tr).qIdx).map UInt64.ofNat ++ wsx,
          last := last',
          ok := tk.ok && decide (colsOk claims pf = true ∧ sumcheckOk r claims pf (coinsFrom ms r pf tk.tr) = true ∧
            (r.powBits = 0 → pf.nonce = 0) ∧ (coinsFrom ms r pf tk.tr).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []),
          ds := tk.ds } := by
  rw [algebra_eq]
  exact algebraWith_model ms r pf claims (sumcheckC (H := W)) (sumcheckOk r claims pf)
    (fun c pre tk hcrs hs hl hw => sumcheckC_model (Xw := Xw) ms r pf claims hr hcb hsb c hcrs pre tk hs hl hw)
    hr hdb bytes hdec hcs hcb tk hl hw

/-- **The compiled evaluation up to the query phase is `verifyAt`'s checks before it.** At the
model instance over any `Permutation`, for every Merkle suite of a wire width, every row with
`rowOk` (every row a descriptor names, `descriptorRows_rowOk`), every claim list a machine holds
(fewer than `2^64` claims and coordinates: the Rust passes slices), every proof `decodeProof`
returns (`BinPcsProof::from_bytes`, the named precondition the Rust discharges), every token
whose scratch lists are shorter than `2^29` (the compiled entry starts from empty lists) and the
transcript `T` the statement's binding leaves on claims the code takes (`hb`: `bindC_inProof` or
`BinPcsCBare.bindC_bare` give it): the compiled `algebraChecked` (export `bp_algebra`) leaves `ok`
set exactly when it was set and every check `verifyAt` makes before its query phase passes, at the
coins `coinsFrom` draws from `T` (`verifyAt_ok_iff` without its last conjunct). -/
theorem algebraChecked_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (rh : UInt64) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (T : Transcript)
    (hb : claimsBad r claims = false → bindC (H := W) rh tk = { tk with tr := T }) :
    (algebraChecked (H := W) rh tk).ok =
      (tk.ok && decide (claimsBad r claims = false ∧ shapeBad r claims pf = false ∧ colsOk claims pf = true ∧
        sumcheckOk r claims pf (coinsFrom ms r pf T) = true ∧ (r.powBits = 0 → pf.nonce = 0) ∧
        (coinsFrom ms r pf T).powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = [])) := by
  unfold algebraChecked
  rw [BinPcsCCoins.wordsOk_model (Xw := Xw) pf claims ms r hr, room_true (Xw := Xw) ms r pf claims tk (by omega) (by omega),
    BinPcsCChecks.claimsOk_model (Xw := Xw) ms r hr pf claims hcs.1 hcs.2,
    BinPcsCFits.shapeOk_model_of_decode (Xw := Xw) ms r hr claims ms.db bytes pf hdec hcs.1]
  cases hcb : claimsBad r claims
  · cases hsb : shapeBad r claims pf
    · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      rw [hb hcb]
      obtain ⟨_, _, _, _, -, -, he⟩ := algebra_model (Xw := Xw) ms r pf claims hr hdb bytes hdec hcs hcb hsb
        { tk with tr := T } hl hw
      rw [he]
      simp
    · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      show (tk.ok && decide ((one : E) = zero)) = _
      simp [one_ne_zero_E]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    show (tk.ok && decide ((one : E) = zero)) = _
    simp [one_ne_zero_E]

#assert_std_axioms pairsFlat_getD coin_at get_last' sumcheckC_model room_true coinsFrom_facts algebra_eq algebraWC_eq algebraWith_model algebra_model sumcheck_nums sumcheck_parts
  algebraChecked_model

end Dsig.Verifier.BinPcsCAlgebra
