import Dsig.Verifier.BinPcsCWcVerify

/-!
# The compiled `BinPcsC` verifier with the bare binding

A bare opening (`pcs::verify`, `pcs::verify_with_words`) runs `bp_verify_bound` on the statement
`descriptorWords ms r ++ 1 :: Yw` (`lean_arena::statement_words`: binding word `1`, then `Yw`
empty or the word claim `wcWords wc`). Its binding (`BinPcsC.bindC` at binding word `1`, that is
`bindBare`) absorbs what `bind_pcs_statement` absorbs, in its order: the descriptor's words, the
number of claims, each claim's point and value, the word claim's number of terms, terms and
value, and the commitment root at the suite's width, read off the digest `rh` the receiver
compares the opening against. At the model instance over any `Permutation`:

* `absorbStmt_model`, `absorbPt_model`, `absorbClaims_model`, `absorbDig_model`: the loops of the
  binding absorb the model's words;
* `bindC_bare`, `bindC_bare_words`: **the compiled binding is `BinPcsVerify.bindStatementWith`**
  (`bindStatement` without a word claim, `wcBindWords wc` with one) at the root the digest `rh`
  names;
* **`verifyBoundAll_bare_model`**: on `descriptorWords ms r ++ [1]` the entry decides as
  `BinPcsVerify.verify`, the bare verifier whose accept `verify_accept_binPcsVerifyAt` takes to the
  soundness model;
* **`verifyBoundAll_bare_words_model`**: on `descriptorWords ms r ++ 1 :: wcWords wc` the entry
  decides as `BinPcsCWcVerify.verifyWords`.

Each theorem is about the definition the native code runs. -/

namespace Dsig.Verifier.BinPcsCBare

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCCoins (toNat_pred pos_toNat toNat_succ not_pos absorbWord_ofNat_toNat absorbExts_cons
  absorbWords_cons map_range_getD m_absorbWord)
open Dsig.Verifier.BinPcsCCols (toNat_small)
open Dsig.Verifier.BinPcsCWcLoops (wcWords wcWords_head limbsOf_length term_length)
open Dsig.Verifier.BinPcsCWcVerify (verifyWords wcBindWords verifyWordsAt wcPresent_words)
open Dsig.Spine.BinPcsVerify
open Dsig.Spine.UniformZkByteVerify (WordClaim)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-! ## The binding's loops -/

section loops

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- The statement's words `i, …, i + n - 1`: the model absorbs them in order. -/
theorem absorbStmt_model (i n : UInt64) (tk : Tok) (hb : i.toNat + n.toNat < 2 ^ 64) :
    absorbStmt (H := W) i n tk =
      { tk with tr := tk.tr.absorbWords ((List.range' i.toNat n.toNat).map (words.getD · 0)) } := by
  rw [absorbStmt]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [absorbStmt_model (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.range'_succ]
    simp only [List.map_cons, absorbWords_cons]
    show { tk with tr := (tk.tr.absorbWord (UInt64.ofNat (words.getD i.toNat 0)).toNat).absorbWords _ } = _
    rw [absorbWord_ofNat_toNat]
  · simp only [h, ↓reduceDIte, not_pos h, List.range'_zero, List.map_nil]
    rfl
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Coordinates `j, …, j + n - 1` of claim `i`'s point: the model absorbs them in order. -/
theorem absorbPt_model (i j n : UInt64) (tk : Tok) (hb : j.toNat + n.toNat < 2 ^ 64) :
    absorbPt (H := W) i j n tk =
      { tk with tr := tk.tr.absorbExts ((List.range' j.toNat n.toNat).map fun m =>
          (claims.getD i.toNat ([], zero)).1.getD m zero) } := by
  rw [absorbPt]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [absorbPt_model i (j + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.range'_succ]
    simp only [List.map_cons, absorbExts_cons]
    rfl
  · simp only [h, ↓reduceDIte, not_pos h, List.range'_zero, List.map_nil]
    rfl
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Claims `i, …, i + n - 1`, each one's point then its value: the model's fold over them. -/
theorem absorbClaims_model (i n : UInt64) (tk : Tok) (hK : i.toNat + n.toNat ≤ claims.length)
    (hlen : ∀ cl ∈ claims, cl.1.length < 2 ^ 32) (hKl : claims.length < 2 ^ 32) :
    absorbClaims (H := W) i n tk =
      { tk with tr := (((claims.drop i.toNat).take n.toNat).foldl (fun t cl => (t.absorbExts cl.1).absorbExt cl.2) tk.tr) } := by
  rw [absorbClaims]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    have hi : i.toNat < claims.length := by omega
    rw [absorbClaims_model (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega) hlen hKl]
    have hcl : claims.getD i.toNat ([], zero) = claims[i.toNat] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hL : (claims[i.toNat]).1.length < 2 ^ 32 := hlen _ (List.getElem_mem hi)
    have hc1 : (Ops.claim W 1 i).toNat = (claims[i.toNat]).1.length := by
      show (UInt64.ofNat (claims.getD i.toNat ([], zero)).1.length).toNat = _
      rw [hcl, toNat_ofNat_lt (by omega)]
    rw [absorbPt_model words pf claims i 0 (Ops.claim W 1 i) tk (by rw [hc1]; simp; omega), hc1]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.drop_eq_getElem_cons hi,
      List.take_succ_cons, List.foldl_cons]
    have hpt : (List.range' (0 : UInt64).toNat (claims[i.toNat]).1.length).map
        (fun m => (claims.getD i.toNat ([], zero)).1.getD m zero) = (claims[i.toNat]).1 := by
      rw [hcl, show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range', map_range_getD]
    have hcv : Ops.cval (H := W) i = (claims[i.toNat]).2 := by
      show (claims.getD i.toNat ([], zero)).2 = _
      rw [hcl]
    rw [hpt, hcv]
    rfl
  · simp only [h, ↓reduceDIte, not_pos h, List.take_zero, List.foldl_nil]
    all_goals rfl
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Words `i, …, i + n - 1` of the digest `rh`: the model absorbs them as `absorbDigest` reads a
digest. -/
theorem absorbDig_model (rh i n : UInt64) (tk : Tok) (hb : i.toNat + n.toNat < 2 ^ 64) :
    absorbDig (H := W) rh i n tk =
      { tk with tr := tk.tr.absorbWords ((List.range' i.toNat n.toNat).map fun j =>
          leNat (((tk.ds.getD rh.toNat []).drop (8 * j)).take 8)) } := by
  rw [absorbDig]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [absorbDig_model rh (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.range'_succ]
    simp only [List.map_cons, absorbWords_cons]
    show { tk with tr := (tk.tr.absorbWord (UInt64.ofNat (leNat (((tk.ds.getD rh.toNat []).drop
      (8 * i.toNat)).take 8))).toNat).absorbWords _ } = _
    rw [absorbWord_ofNat_toNat]
    rfl
  · simp only [h, ↓reduceDIte, not_pos h, List.range'_zero, List.map_nil]
    rfl
termination_by n.toNat
decreasing_by exact pred_lt h

end loops

/-! ## The bare binding -/

section bind

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

/-- The descriptor's words, read in order from the statement, are the descriptor. -/
theorem descriptor_read (hr : RowOk r) :
    (List.range' (0 : UInt64).toNat (10 + nStages W).toNat).map ((descriptorWords ms r ++ Xw).getD · 0) =
      descriptorWords ms r := by
  have hn : (10 + nStages W).toNat = (descriptorWords ms r).length := by
    rw [UInt64.toNat_add, nStages_model (Xw := Xw) ms r pf claims hr, descriptorWords_length]
    have := hr.nst
    simp only [UInt64.reduceToNat]
    omega
  rw [hn, show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range']
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h1), List.getElem?_eq_getElem h2]
  rfl

/-- **The compiled bare binding is `BinPcsVerify.bindStatementWith`**, for the words `extra` the
word claim's step absorbs (`hw`): on a row with `rowOk`, a suite of a wire width and claims the
code takes (`claimsBad` false, which the compiled entry checks before the binding), `bindBare`
absorbs the descriptor, the claims, `extra` and the root the digest `rh` names. -/
theorem bindBare_model (hr : RowOk r) (hdb : ms.db ∈ digestWidths) (hcb : claimsBad r claims = false)
    (extra : List Nat)
    (hw : ∀ t : Tok, (if wcPresent W then absorbStmt (H := W) (wcBase W + 1) (6 * wcTerms W + 5)
        (Ops.absorbWord (H := W) t (wcTerms W)) else t) = { t with tr := t.tr.absorbWords extra })
    (rh : UInt64) (tk : Tok) :
    bindBare (H := W) rh tk =
      { tk with tr := bindStatementWith ms r (tk.ds.getD rh.toNat []) claims extra tk.tr } := by
  have hcb' := hcb
  simp only [claimsBad, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false, bne_iff_ne, ne_eq,
    Decidable.not_not] at hcb'
  obtain ⟨⟨_, hK⟩, hclb⟩ := hcb'
  have hlen : ∀ cl ∈ claims, cl.1.length < 2 ^ 32 := fun cl h => by rw [hclb cl h]; have := hr.bv70; omega
  have hKt : (Ops.claim W 0 0).toNat = claims.length :=
    show (UInt64.ofNat claims.length).toNat = _ from toNat_ofNat_lt (by omega)
  unfold bindBare
  dsimp only
  rw [hw]
  have hd : (10 + nStages W).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_add, nStages_model (Xw := Xw) ms r pf claims hr]
    have := hr.nst
    simp only [UInt64.reduceToNat]
    omega
  rw [absorbStmt_model (descriptorWords ms r ++ Xw) pf claims 0 (10 + nStages W) tk
      (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega),
    descriptor_read ms r pf claims hr]
  rw [m_absorbWord, absorbClaims_model (descriptorWords ms r ++ Xw) pf claims 0 (Ops.claim W 0 0) _
    (by rw [hKt]; simp) hlen (by omega), hKt]
  simp only [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero, List.take_length]
  rw [absorbDig_model (descriptorWords ms r ++ Xw) pf claims rh 0 (digestBytes W >>> 3) _
    (by rw [BinPcsCCoins.digestWords_model (Xw := Xw) pf claims ms r hdb]; have := le_48_of_mem_digestWidths hdb; simp; omega),
    BinPcsCCoins.digestWords_model (Xw := Xw) pf claims ms r hdb]
  show { tk with tr := _ } = { tk with tr := _ }
  congr 1
  simp only [bindStatementWith, Transcript.absorbDigest, show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range']

/-- On a statement without a word claim (`Xw = [1]`) the word claim's step absorbs nothing. -/
theorem wcStep_none (hr : RowOk r) (t : Tok) :
    (if wcPresent (V (descriptorWords ms r ++ [1]) pf claims) then
        absorbStmt (H := V (descriptorWords ms r ++ [1]) pf claims) (wcBase (V (descriptorWords ms r ++ [1]) pf claims) + 1)
          (6 * wcTerms (V (descriptorWords ms r ++ [1]) pf claims) + 5)
          (Ops.absorbWord (H := V (descriptorWords ms r ++ [1]) pf claims) t (wcTerms (V (descriptorWords ms r ++ [1]) pf claims)))
      else t) = { t with tr := t.tr.absorbWords [] } := by
  have hp : wcPresent (V (descriptorWords ms r ++ [1]) pf claims) = false := by
    rw [BinPcsCWords.wcPresent_model (Xw := [1]) ms r pf claims hr]; rfl
  rw [hp, ite_eq_right (show ¬ (false = true) by decide)]
  rfl

/-- **The compiled binding of a bare opening without a word claim is `bindStatement`**: on
`descriptorWords ms r ++ [1]`, a row with `rowOk`, a suite of a wire width and claims the code
takes, `bindC` absorbs the statement at the root the digest `rh` names. -/
theorem bindC_bare (hr : RowOk r) (hdb : ms.db ∈ digestWidths) (hcb : claimsBad r claims = false)
    (rh : UInt64) (tk : Tok) :
    bindC (H := V (descriptorWords ms r ++ [1]) pf claims) rh tk =
      { tk with tr := bindStatement ms r (tk.ds.getD rh.toNat []) claims tk.tr } := by
  have hb : bindW (V (descriptorWords ms r ++ [1]) pf claims) = 1 := by
    rw [BinPcsCWords.bindW_model (Xw := [1]) ms r pf claims hr]; rfl
  unfold bindC
  rw [hb, ite_eq_left (show (((1 : UInt64) == 1) = true) by decide)]
  exact bindBare_model (Xw := [1]) ms r pf claims hr hdb hcb [] (wcStep_none ms r pf claims hr) rh tk

end bind

theorem flat_length : ∀ (l : List (Nat × E)), (l.flatMap fun x => x.1 :: BinPcsCWcLoops.limbsOf x.2).length = 6 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, flat_length l, term_length, List.length_cons]
    omega

section bindWords

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) (wc : WordClaim)

local notation "WB" => V (descriptorWords ms r ++ 1 :: wcWords wc) pf claims

/-- The words after the word claim's first, read in order from the statement, are the claim's
section after its first word. -/
theorem wcTail_read (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) :
    (List.range' (wcBase WB + 1).toNat (6 * wcTerms WB + 5).toNat).map
        ((descriptorWords ms r ++ 1 :: wcWords wc).getD · 0) = (wcWords wc).tail := by
  have hb := BinPcsCWords.wcBase_model (Xw := 1 :: wcWords wc) ms r pf claims hr
  have ht := BinPcsCWcLoops.wcTerms_model ms r pf claims wc 1 hr hn
  have hnst := hr.nst
  have hb1 : (wcBase WB + 1).toNat = 11 + r.folds.length + 1 := by
    rw [UInt64.toNat_add, hb]; simp only [UInt64.reduceToNat]; omega
  have htl : (wcWords wc).tail.length = 6 * wc.terms.length + 5 := by
    rw [wcWords, List.tail_cons, List.length_append, flat_length, limbsOf_length]
  have hc : (6 * wcTerms WB + 5).toNat = 6 * wc.terms.length + 5 := by
    rw [ht, UInt64.toNat_add, UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  rw [hb1, hc]
  apply List.ext_getElem (by simp [htl])
  intro m h1 h2
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [descriptorWords_length]; omega), descriptorWords_length,
    show 11 + r.folds.length + 1 + m - (10 + r.folds.length) = (m + 1) + 1 by omega,
    List.getElem?_cons_succ]
  have h3 : m + 1 < (wcWords wc).length := by rw [List.length_tail] at h2; omega
  rw [List.getElem?_eq_getElem h3, List.getElem_tail]
  rfl

/-- On a statement with a word claim the word claim's step absorbs `wcBindWords wc`. -/
theorem wcStep_words (hr : RowOk r) (hn : wc.terms.length < 2 ^ 24) (t : Tok) :
    (if wcPresent WB then absorbStmt (H := WB) (wcBase WB + 1) (6 * wcTerms WB + 5)
        (Ops.absorbWord (H := WB) t (wcTerms WB)) else t) = { t with tr := t.tr.absorbWords (wcBindWords wc) } := by
  rw [ite_eq_left (wcPresent_words ms r pf claims wc 1 hr hn)]
  have ht := BinPcsCWcLoops.wcTerms_model ms r pf claims wc 1 hr hn
  have hb := BinPcsCWords.wcBase_model (Xw := 1 :: wcWords wc) ms r pf claims hr
  have hnst := hr.nst
  have hb1 : (wcBase WB + 1).toNat = 11 + r.folds.length + 1 := by
    rw [UInt64.toNat_add, hb]; simp only [UInt64.reduceToNat]; omega
  have hc : (6 * wcTerms WB + 5).toNat = 6 * wc.terms.length + 5 := by
    rw [ht, UInt64.toNat_add, UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  rw [m_absorbWord, absorbStmt_model (descriptorWords ms r ++ 1 :: wcWords wc) pf claims _ _ _
    (by rw [hb1, hc]; omega),
    wcTail_read ms r pf claims wc hr hn, ht, absorbWord_ofNat_toNat]
  rfl

/-- **The compiled binding of a bare opening with a word claim is `bindStatementWith`** at the
claim's words (`wcBindWords`): on `descriptorWords ms r ++ 1 :: wcWords wc`, a row with `rowOk`,
a suite of a wire width, claims the code takes and a word claim of fewer than `2^24` terms. -/
theorem bindC_bare_words (hr : RowOk r) (hdb : ms.db ∈ digestWidths) (hcb : claimsBad r claims = false)
    (hn : wc.terms.length < 2 ^ 24) (rh : UInt64) (tk : Tok) :
    bindC (H := WB) rh tk =
      { tk with tr := bindStatementWith ms r (tk.ds.getD rh.toNat []) claims (wcBindWords wc) tk.tr } := by
  have hb : bindW WB = 1 := by
    rw [BinPcsCWords.bindW_model (Xw := 1 :: wcWords wc) ms r pf claims hr]; rfl
  unfold bindC
  rw [hb, ite_eq_left (show (((1 : UInt64) == 1) = true) by decide)]
  exact bindBare_model (Xw := 1 :: wcWords wc) ms r pf claims hr hdb hcb (wcBindWords wc)
    (wcStep_words ms r pf claims wc hr hn) rh tk

end bindWords

/-! ## The one entry with the bare binding -/

section entry

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E))

/-- **The one entry decides as the bare verifier** (`BinPcsVerify.verify`, `pcs::verify`) on the
statement of a bare opening without a word claim, `descriptorWords ms r ++ [1]`. At the model
instance over any `Permutation`, for every Merkle suite of a wire width, every row with `rowOk`
(`descriptorRows_rowOk`), every claim list a machine holds, every proof `decodeProof` returns
(`BinPcsProof::from_bytes`), every token with lists shorter than `2^29` (the Rust starts from
empty lists and the root) and the root the digest `rh` names (`lean_arena::compiled_verify_bound`
puts the commitment's root there): the entry keeps `ok` exactly when it was set and `verify`
accepts on the token's transcript. -/
theorem verifyBoundAll_bare_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := V (descriptorWords ms r ++ [1]) pf claims) rh tk).ok =
      (tk.ok && (verify ms r root claims pf tk.tr).isOk) := by
  have hr' := RowOk.of hr
  have h := BinPcsCVerify.verifyBoundC_model (Xw := [1]) ms r pf claims hr hdb bytes hdec hcs root tk hl hw hds rh hrh hroot
    (bindStatement ms r root claims tk.tr) (fun hcb => by rw [bindC_bare ms r pf claims hr' hdb hcb rh tk, hroot])
  have hbw : bindW (V (descriptorWords ms r ++ [1]) pf claims) = 1 := by
    rw [BinPcsCWords.bindW_model (Xw := [1]) ms r pf claims hr']; rfl
  have hp : wcPresent (V (descriptorWords ms r ++ [1]) pf claims) = false := by
    rw [BinPcsCWords.wcPresent_model (Xw := [1]) ms r pf claims hr']; rfl
  unfold verifyBoundAll
  rw [hbw, hp, ite_eq_left (show (1 : UInt64) ≤ 1 by decide), ite_eq_right (show ¬ (false = true) by decide)]
  exact h

/-- **The one entry decides as the bare verifier with a word claim** (`BinPcsCWcVerify.verifyWords`,
`pcs::verify_with_words`) on the statement `descriptorWords ms r ++ 1 :: wcWords wc`: the
hypotheses of `verifyBoundAll_bare_model` and `hwc` (a word claim of fewer than `2^24` terms whose
indices are words: the Rust's `WordClaim`, a `Vec` of `usize` indices). -/
theorem verifyBoundAll_bare_words_model (wc : WordClaim) (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths)
    (bytes : Bytes) (hdec : decodeProof ms.db bytes = some pf)
    (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (hwc : wc.terms.length < 2 ^ 24 ∧ ∀ x ∈ wc.terms, x.1 < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) :
    (verifyBoundAll (H := V (descriptorWords ms r ++ 1 :: wcWords wc) pf claims) rh tk).ok =
      (tk.ok && (verifyWords ms r root claims wc pf tk.tr).isOk) := by
  have hr' := RowOk.of hr
  have hbw : bindW (V (descriptorWords ms r ++ 1 :: wcWords wc) pf claims) = 1 := by
    rw [BinPcsCWords.bindW_model (Xw := 1 :: wcWords wc) ms r pf claims hr']; rfl
  unfold verifyBoundAll
  rw [hbw, ite_eq_left (show (1 : UInt64) ≤ 1 by decide), wcPresent_words ms r pf claims wc 1 hr' hwc.1, ite_eq_left rfl]
  exact BinPcsCWcVerify.verifyBoundWC_model ms r pf claims wc 1 hr hdb bytes hdec hcs hwc root tk hl hw hds rh hrh hroot
    (bindStatementWith ms r root claims (wcBindWords wc) tk.tr)
    (fun hcb => by rw [bindC_bare_words ms r pf claims wc hr' hdb hcb hwc.1 rh tk, hroot])

end entry

#assert_std_axioms absorbStmt_model absorbPt_model absorbClaims_model absorbDig_model descriptor_read
  bindBare_model wcStep_none bindC_bare wcTail_read wcStep_words bindC_bare_words
  verifyBoundAll_bare_model verifyBoundAll_bare_words_model

end Dsig.Verifier.BinPcsCBare
