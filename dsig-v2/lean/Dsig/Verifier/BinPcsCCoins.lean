import Dsig.Verifier.BinPcsCModel

/-! # The compiled replay of the opening's transcript is `BinPcsVerify.coinsBound`

At the model instance (`BinPcsCModel.instModel`: the transcript `BinPcsVerify.Transcript` over any
`Permutation`, the proof a `BinPcsVerify.Proof`, the statement the descriptor
`descriptorWords ms r`), the compiled `BinPcsC.coinsBound` does what `BinPcsVerify.coinsBound`
does, and pushes what it draws:

* `coinsBound_model`: for every Merkle suite of a digest width the wire has, every row with
  `rowOk` (every row a descriptor may name, `descriptorRows_rowOk`), every proof whose lane lists
  hold 64 values each and whose lane and final-polynomial counts are below `2^24`, and every
  token: the scratch list gains `eta`, `alpha` and every round's pair of
  `(coinsBound ms r pf t).rs` (`pairsFlat`), the word list gains the grinding word and the query
  indices `qIdx`, and no check is made.
* `coinsBoundChecked_model`: the export's form: on a token with `room` the code's own check
  (`wordsOk`) takes the descriptor of such a row, so the export runs `coinsBound`.

The proof's hypotheses are what `BinPcsProof::from_bytes` (`decodeProof`) gives: 64 lanes per
claim by its type (`[BinExt; 64]`), counts below its limits (1,024 claims, 4,097 coefficients);
the verifier's own shape checks (`shapeBad`, the next phase) also refuse anything else before the
coins are used. -/

namespace Dsig.Verifier.BinPcsCCoins

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- A list of pairs, each pair's two entries in turn: what the compiled replay pushes. -/
def pairsFlat : List (E × E) → List E
  | [] => []
  | p :: ps => p.1 :: p.2 :: pairsFlat ps

theorem pairsFlat_append (a b : List (E × E)) : pairsFlat (a ++ b) = pairsFlat a ++ pairsFlat b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp [pairsFlat, ih]

theorem toNat_pred {n : UInt64} (h : 0 < n) : (n - 1).toNat = n.toNat - 1 := by
  have : 1 ≤ n.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using this))]; rfl

theorem pos_toNat {n : UInt64} (h : 0 < n) : 0 < n.toNat := UInt64.lt_iff_toNat_lt.1 h

theorem toNat_succ {i : UInt64} (h : i.toNat + 1 < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]; simp; omega

theorem not_pos {n : UInt64} (h : ¬ 0 < n) : n.toNat = 0 := by
  have : ¬ (0 < n.toNat) := fun h' => h (UInt64.lt_iff_toNat_lt.2 h')
  omega

/-- `Transcript.absorbWord` reads its word modulo `2^64`. -/
theorem absorbWord_ofNat_toNat [Permutation] (t : Transcript) (x : Nat) :
    t.absorbWord (UInt64.ofNat x).toNat = t.absorbWord x := by
  cases t <;> simp only [Transcript.absorbWord, UInt64.ofNat_toNat]

theorem absorbExts_cons [Permutation] (t : Transcript) (a : E) (l : List E) :
    t.absorbExts (a :: l) = (t.absorbExt a).absorbExts l := rfl

theorem absorbWords_cons [Permutation] (t : Transcript) (a : Nat) (l : List Nat) :
    t.absorbWords (a :: l) = (t.absorbWord a).absorbWords l := rfl

/-- A list read entry by entry. -/
theorem map_range_getD {α : Type} (l : List α) (d : α) : (List.range l.length).map (l.getD · d) = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V words pf claims

/-! ## The model's operations -/

theorem m_pext (k i : UInt64) : Ops.pext (H := W) k i = pextM pf k i := rfl
theorem m_pword (k i : UInt64) : Ops.pword (H := W) k i = pwordM pf k i := rfl
theorem m_zero : (Ops.zero : W) = (zero : E) := rfl
theorem m_push (tk : Tok) (h : W) : Ops.push tk h = { tk with s := tk.s ++ [show E from h] } := rfl
theorem m_pushW (tk : Tok) (w : UInt64) : Ops.pushW (H := W) tk w = { tk with ws := tk.ws ++ [w] } := rfl
theorem m_absorbExt (tk : Tok) (h : W) : Ops.absorbExt tk h = { tk with tr := tk.tr.absorbExt h } := rfl
theorem m_absorbWord (tk : Tok) (w : UInt64) :
    Ops.absorbWord (H := W) tk w = { tk with tr := tk.tr.absorbWord w.toNat } := rfl
theorem m_drawExt (tk : Tok) :
    Ops.drawExt (H := W) tk = { tk with tr := tk.tr.challengeExt.2, s := tk.s ++ [tk.tr.challengeExt.1] } := rfl
theorem m_drawWord (tk : Tok) :
    Ops.drawWord (H := W) tk = { tk with tr := tk.tr.drawWord.2, last := UInt64.ofNat tk.tr.drawWord.1 } := rfl
theorem m_drawn (tk : Tok) : Ops.drawn (H := W) tk = tk.last := rfl
theorem m_align (tk : Tok) : Ops.align (H := W) tk = { tk with tr := tk.tr.align } := rfl

/-! ## The loops -/

/-- Absorbing the proof's values `pext k i ..`: the model absorbs them in order. -/
theorem absorbExts_model (k : UInt64) (i n : UInt64) (tk : Tok) (hb : i.toNat + n.toNat < 2 ^ 64) :
    absorbExts (H := W) k i n tk =
      { tk with tr := tk.tr.absorbExts ((List.range' i.toNat n.toNat).map fun m => pextM pf k (UInt64.ofNat m)) } := by
  rw [absorbExts]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [absorbExts_model k (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.range'_succ]
    simp only [List.map_cons, absorbExts_cons, UInt64.ofNat_toNat]
    rfl
  · simp only [h, ↓reduceDIte, not_pos h, List.range'_zero, List.map_nil]
    rfl
termination_by n.toNat
decreasing_by exact pred_lt h

omit [Permutation] in
/-- One claim's 64 lanes, read as `pext 0 (64 c + u)`, are the proof's lane list `c`. -/
theorem lanes_read (hfit : ∀ l ∈ pf.lanes, l.length = 64) (hL : pf.lanes.length < 2 ^ 24) (c : Nat) (hc : c < pf.lanes.length) :
    (List.range' (64 * c) 64).map (fun m => pextM pf 0 (UInt64.ofNat m)) = pf.lanes.getD c [] := by
  have hlen : (pf.lanes.getD c []).length = 64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    exact hfit _ (List.getElem_mem hc)
  apply List.ext_getElem (by simp only [List.length_map, List.length_range']; exact hlen.symm)
  intro j h1 h2
  simp only [List.length_map, List.length_range'] at h1
  have hm : 64 * c + j < 2 ^ 64 := by have : c < 2 ^ 58 := by omega
                                      omega
  simp only [List.getElem_map, List.getElem_range', pextM, ↓reduceIte, Nat.one_mul]
  rw [toNat_ofNat_lt hm, show (64 * c + j) / 64 = c by omega, show (64 * c + j) % 64 = j by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen] at h2; omega)]
  rfl

/-- The lane lists absorbed in turn (`coinsBound`'s `pf.lanes.foldl`). -/
def absorbLaneLists (t : Transcript) (ls : List (List E)) : Transcript := ls.foldl (fun t s => t.absorbExts s) t

/-- Absorbing the lanes of claims `i ..`: the model absorbs each claim's lane list in turn. -/
theorem absorbLanes_model (hfit : ∀ l ∈ pf.lanes, l.length = 64) (hL : pf.lanes.length < 2 ^ 24)
    (i n : UInt64) (tk : Tok) (hb : i.toNat + n.toNat ≤ pf.lanes.length) :
    absorbLanes (H := W) i n tk =
      { tk with tr := absorbLaneLists tk.tr ((List.range' i.toNat n.toNat).map (pf.lanes.getD · [])) } := by
  rw [absorbLanes]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    have h64 : (64 * i).toNat = 64 * i.toNat := by
      rw [UInt64.toNat_mul]; simp; omega
    rw [absorbExts_model words pf claims 0 (64 * i) 64 tk (by rw [h64]; simp; omega), h64]
    rw [absorbLanes_model hfit hL (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.range'_succ]
    simp only [List.map_cons, absorbLaneLists, List.foldl_cons]
    rw [show ((64 : UInt64)).toNat = 64 from rfl, lanes_read pf hfit hL i.toNat (by omega)]
  · simp only [h, ↓reduceDIte, not_pos h, List.range'_zero, List.map_nil, absorbLaneLists, List.foldl_nil]
termination_by n.toNat
decreasing_by exact pred_lt h

/-- Inner root `s`'s words from `w`: the model absorbs them as `absorbDigest` reads them. -/
theorem absorbRoot_model (s w n : UInt64) (tk : Tok) (hs : s.toNat < 2 ^ 32) (hb : w.toNat + n.toNat ≤ 8) :
    absorbRoot (H := W) s w n tk =
      { tk with tr := tk.tr.absorbWords ((List.range' w.toNat n.toNat).map fun j =>
          leNat (((pf.roots.getD s.toNat []).drop (8 * j)).take 8)) } := by
  rw [absorbRoot]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [absorbRoot_model s (w + 1) (n - 1) _ hs (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega, List.range'_succ]
    have hix : (8 * s + w).toNat = 8 * s.toNat + w.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
    simp only [List.map_cons, absorbWords_cons]
    show { tk with tr := (tk.tr.absorbWord (pwordM pf 2 (8 * s + w)).toNat).absorbWords _ } = _
    simp only [pwordM, show (2 : UInt64) ≠ 0 by decide, show (2 : UInt64) ≠ 1 by decide, ↓reduceIte,
      hix, absorbWord_ofNat_toNat, show (8 * s.toNat + w.toNat) / 8 = s.toNat by omega,
      show (8 * s.toNat + w.toNat) % 8 = w.toNat by omega]
  · simp only [h, ↓reduceDIte, not_pos h, List.range'_zero, List.map_nil]
    rfl
termination_by n.toNat
decreasing_by exact pred_lt h

omit [Permutation] in
theorem sumcheck_read (i : Nat) (hi : 2 * i + 1 < 2 ^ 64) :
    pextM pf 1 (UInt64.ofNat (2 * i)) = (pf.sumcheck.getD i (zero, zero)).1 ∧
      pextM pf 1 (UInt64.ofNat (2 * i + 1)) = (pf.sumcheck.getD i (zero, zero)).2 := by
  simp only [pextM, show (1 : UInt64) ≠ 0 by decide, ↓reduceIte, toNat_ofNat_lt (show 2 * i < 2 ^ 64 by omega),
    toNat_ofNat_lt hi]
  rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, show (2 * i + 1) / 2 = i by omega,
    show (2 * i + 1) % 2 = 1 by omega]
  exact ⟨rfl, rfl⟩

omit [Permutation] in
theorem terms_read (i : Nat) (hi : 2 * i + 1 < 2 ^ 64) :
    pextM pf 2 (UInt64.ofNat (2 * i)) = (pf.terms.getD i (zero, zero)).1 ∧
      pextM pf 2 (UInt64.ofNat (2 * i + 1)) = (pf.terms.getD i (zero, zero)).2 := by
  simp only [pextM, show (2 : UInt64) ≠ 0 by decide, show (2 : UInt64) ≠ 1 by decide, ↓reduceIte,
    toNat_ofNat_lt (show 2 * i < 2 ^ 64 by omega), toNat_ofNat_lt hi]
  rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, show (2 * i + 1) / 2 = i by omega,
    show (2 * i + 1) % 2 = 1 by omega]
  exact ⟨rfl, rfl⟩

omit [Permutation] in
theorem two_i (i : UInt64) (_hi : 2 * i.toNat + 1 < 2 ^ 64) :
    2 * i = UInt64.ofNat (2 * i.toNat) ∧ 2 * i + 1 = UInt64.ofNat (2 * i.toNat + 1) := by
  constructor <;> apply UInt64.toNat_inj.1 <;>
    simp [UInt64.toNat_add, UInt64.toNat_mul] <;> omega

/-- `n` fold rounds from round `i`: the model's `runRounds (foldRound pf)`, its pairs pushed. -/
theorem foldRounds_model (i n : UInt64) (tk : Tok) (hb : i.toNat + n.toNat < 2 ^ 62) :
    foldRounds (H := W) i n tk =
      { tk with tr := (runRounds (foldRound pf) i.toNat n.toNat tk.tr).2,
                s := tk.s ++ pairsFlat (runRounds (foldRound pf) i.toNat n.toNat tk.tr).1 } := by
  rw [foldRounds]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [foldRounds_model (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega]
    obtain ⟨h2a, h2b⟩ := two_i i (by omega)
    obtain ⟨hs0, hs1⟩ := sumcheck_read pf i.toNat (by omega)
    obtain ⟨ht0, ht1⟩ := terms_read pf i.toNat (by omega)
    simp only [runRounds, foldRound]
    rcases hsc : pf.sumcheck.getD i.toNat (zero, zero) with ⟨c0, c2⟩
    rcases hte : pf.terms.getD i.toNat (zero, zero) with ⟨e0, e1⟩
    rw [hsc] at hs0 hs1
    rw [hte] at ht0 ht1
    show { tk with tr := _, s := _ } = _
    rw [h2b, h2a]
    simp only [m_drawExt, m_pext, hs0, hs1, ht0, ht1, pairsFlat, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · simp only [h, ↓reduceDIte, not_pos h, runRounds, pairsFlat, List.append_nil]
termination_by n.toNat
decreasing_by exact pred_lt h

/-- `n` tail rounds from round `i`: the model's `runRounds (tailRound pf)`, each pair `(r, 0)`
pushed. -/
theorem tailRounds_model (i n : UInt64) (tk : Tok) (hb : i.toNat + n.toNat < 2 ^ 62) :
    tailRounds (H := W) i n tk =
      { tk with tr := (runRounds (tailRound pf) i.toNat n.toNat tk.tr).2,
                s := tk.s ++ pairsFlat (runRounds (tailRound pf) i.toNat n.toNat tk.tr).1 } := by
  rw [tailRounds]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hn := toNat_pred h
    have hp := pos_toNat h
    rw [tailRounds_model (i + 1) (n - 1) _ (by rw [toNat_succ (by omega), hn]; omega)]
    rw [toNat_succ (by omega), show n.toNat = (n - 1).toNat + 1 by omega]
    obtain ⟨h2a, h2b⟩ := two_i i (by omega)
    obtain ⟨hs0, hs1⟩ := sumcheck_read pf i.toNat (by omega)
    simp only [runRounds, tailRound]
    rcases hsc : pf.sumcheck.getD i.toNat (zero, zero) with ⟨c0, c2⟩
    rw [hsc] at hs0 hs1
    show { tk with tr := _, s := _ } = _
    rw [h2b, h2a]
    simp only [m_pext, hs0, hs1]
    erw [m_absorbExt, m_absorbExt, m_drawExt, m_push]
    simp [pairsFlat, Transcript.absorbExts]
    rfl
  · simp only [h, ↓reduceDIte, not_pos h, runRounds, pairsFlat, List.append_nil]
termination_by n.toNat
decreasing_by exact pred_lt h

omit [Permutation] in
/-- `allFrom` holds when its predicate holds on the range. -/
theorem allFrom_true (n : UInt64) (p : UInt64 → Bool) (i : UInt64)
    (h : ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < n.toNat → p j = true) : allFrom n p i = true := by
  rw [allFrom]
  by_cases hi : i < n
  · have hi' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 hi
    simp only [hi, ↓reduceDIte, h i (Nat.le_refl _) hi', ↓reduceIte]
    exact allFrom_true n p (i + 1) fun j hj hjn => h j (by rw [toNat_succ (by have := n.toNat_lt; omega)] at hj; omega) hjn
  · simp only [hi, ↓reduceDIte]
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt hi

/-- The word `Transcript.drawWord` returns is below `2^64`. -/
theorem drawWord_lt (t : Transcript) : t.drawWord.1 < 2 ^ 64 := by
  cases t <;> simp only [Transcript.drawWord] <;> exact UInt64.toNat_lt _

omit [Permutation] in
/-- The index `challengeIndex` takes, as the compiled code computes it from the drawn word. -/
theorem index_ofNat (bits : UInt64) (hb : bits.toNat < 64) (w : Nat) (hw : w < 2 ^ 64) :
    (if bits == 0 then (0 : UInt64) else UInt64.ofNat w % (1 <<< bits)) =
      UInt64.ofNat (if bits.toNat = 0 then 0 else w % 2 ^ bits.toNat) := by
  by_cases h0 : bits = 0
  · subst h0; rfl
  · have h0' : bits.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.1 (by simpa using h))
    simp only [beq_iff_eq, h0, ↓reduceIte, h0']
    apply UInt64.toNat_inj.1
    have hp : (2 : Nat) ^ bits.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have e1 : (2 : Nat) ^ bits.toNat % 2 ^ 64 = 2 ^ bits.toNat := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_mod, UInt64.toNat_shiftLeft, toNat_ofNat_lt hw,
      toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.mod_le w _) hw), UInt64.toNat_one, Nat.mod_eq_of_lt hb,
      Nat.one_shiftLeft, e1]

/-- `n` query indices of `bits` bits: the model's `sampleQueries`, pushed on the word list. -/
theorem sampleQueries_model (bits : UInt64) (hb : bits.toNat < 64) (n : UInt64) (tk : Tok) :
    ∃ l, sampleQueries (H := W) bits n tk =
      { tk with tr := (Spine.BinPcsVerify.sampleQueries bits.toNat n.toNat tk.tr).2,
                ws := tk.ws ++ (Spine.BinPcsVerify.sampleQueries bits.toNat n.toNat tk.tr).1.map UInt64.ofNat,
                last := l } := by
  rw [BinPcsC.sampleQueries]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    have hp := pos_toNat h
    obtain ⟨l, hl⟩ := sampleQueries_model bits hb (n - 1) _
    refine ⟨l, ?_⟩
    rw [hl, show n.toNat = (n - 1).toNat + 1 by have := toNat_pred h; omega]
    simp only [m_drawWord, m_drawn, m_pushW, index_ofNat bits hb _ (drawWord_lt tk.tr)]
    simp [Spine.BinPcsVerify.sampleQueries, Transcript.challengeIndex]
  · simp only [h, ↓reduceDIte, not_pos h, Spine.BinPcsVerify.sampleQueries, List.map_nil, List.append_nil]
    exact ⟨tk.last, rfl⟩
termination_by n.toNat
decreasing_by exact pred_lt h

/-! ## The stages and the whole replay -/

section row

variable (ms : MerkleSuite) (r : Row) (hr : RowOk r) (hdb : ms.db ∈ digestWidths)
include hr hdb

local notation "WR" => V (descriptorWords ms r ++ Xw) pf claims

omit hr in
theorem digestWords_model : (digestBytes WR >>> 3).toNat = ms.db / 8 := by
  rw [UInt64.toNat_shiftRight, widthOf_model ms r pf claims Xw hdb]
  simp [Nat.shiftRight_eq_div_pow]

/-- The stages from `j` on (the suffix `L` of the row's schedule): the model's `foldStages`, its
pairs pushed. -/
theorem stages_model : ∀ (L : List Nat) (j i n : UInt64) (tk : Tok),
    L = r.folds.drop j.toNat → n.toNat = L.length → j.toNat + n.toNat = r.folds.length →
    i.toNat ≤ 64 * j.toNat →
    stages (H := WR) j i n tk =
      { tk with tr := (foldStages ms.db pf r.folds.length L j.toNat i.toNat tk.tr).2,
                s := tk.s ++ pairsFlat (foldStages ms.db pf r.folds.length L j.toNat i.toNat tk.tr).1 }
  | [], j, i, n, tk, _, hn, _, _ => by
    rw [stages]
    have h : ¬ 0 < n := fun h => by have := pos_toNat h; simp at hn; omega
    simp only [h, ↓reduceDIte, foldStages, pairsFlat, List.append_nil]
  | k :: ks, j, i, n, tk, hL, hn, hjn, hi => by
    have hnst := hr.nst
    have h : 0 < n := UInt64.lt_iff_toNat_lt.2 (by simp at hn; simp; omega)
    have hpred := toNat_pred h
    have hp := pos_toNat h
    have hk : (fold WR j).toNat = k := by
      rw [fold_model (Xw := Xw) ms r pf claims hr j (by omega), List.getD_eq_getElem?_getD]
      have : r.folds[j.toNat]? = some k := by
        rw [← List.head?_drop, ← hL]; rfl
      rw [this]; rfl
    have hk64 : k ≤ 64 := by have := hr.folds k (List.mem_of_mem_drop (hL ▸ List.mem_cons_self)); omega
    rw [stages]
    simp only [h, ↓reduceDIte]
    rw [foldRounds_model (descriptorWords ms r ++ Xw) pf claims _ _ _ (by rw [hk]; omega), hk]
    have hik : (i + fold WR j).toNat = i.toNat + k := by
      rw [UInt64.toNat_add, hk]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_succ (by omega)
    have hL' : ks = r.folds.drop (j + 1).toNat := by
      rw [hj1, ← List.drop_drop, ← hL]; rfl
    have hn' : (n - 1).toNat = ks.length := by rw [hpred, hn]; simp
    have hjn' : (j + 1).toNat + (n - 1).toNat = r.folds.length := by rw [hj1, hpred]; omega
    have hi' : (i + fold WR j).toNat ≤ 64 * (j + 1).toNat := by
      rw [hik, hj1, Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add hi hk64
    simp only [foldStages]
    by_cases h1 : 1 < n
    · have h1' : j.toNat + 1 < r.folds.length := by
        have := UInt64.lt_iff_toNat_lt.1 h1; simp at this; omega
      simp only [h1, ↓reduceIte, h1']
      rw [absorbRoot_model (descriptorWords ms r ++ Xw) pf claims j 0 _ _ (by omega) (by have := le_48_of_mem_digestWidths hdb; rw [digestWords_model (Xw := Xw) pf claims ms r hdb]; simp; omega)]
      rw [stages_model ks (j + 1) (i + fold WR j) (n - 1) _ hL' hn' hjn' hi']
      rw [hj1, hik, digestWords_model (Xw := Xw) pf claims ms r hdb]
      simp only [Transcript.absorbDigest, List.range_eq_range', pairsFlat_append, List.append_assoc]
      rfl
    · have h1' : ¬ j.toNat + 1 < r.folds.length := by
        have : ¬ 1 < n.toNat := fun h' => h1 (UInt64.lt_iff_toNat_lt.2 (by simpa using h'))
        omega
      simp only [h1, ↓reduceIte, h1']
      rw [stages_model ks (j + 1) (i + fold WR j) (n - 1) _ hL' hn' hjn' hi']
      rw [hj1, hik]
      simp only [pairsFlat_append, List.append_assoc]

end row

/-! ## The whole replay -/

/-- `BinPcsVerify.coinsBound` with its intermediate transcripts named. -/
theorem coinsBound_eq (ms : MerkleSuite) (r : Row) (t : Transcript) :
    Spine.BinPcsVerify.coinsBound ms r pf t =
      let e := (absorbLaneLists (bindBound t) pf.lanes).challengeExt
      let a := e.2.challengeExt
      let fs := foldStages ms.db pf r.folds.length r.folds 0 0 a.2
      let ts := runRounds (tailRound pf) (Spine.BinPcsVerify.totalFolds r) r.finalVars (fs.2.absorbExts pf.final)
      let w := (ts.2.absorbWord pf.nonce).drawWord
      let qs := Spine.BinPcsVerify.sampleQueries (Spine.BinPcsVerify.d0 r - r.folds.headD 0) r.queries w.2
      ⟨e.1, a.1, fs.1 ++ ts.1, w.1, qs.1⟩ := rfl

/-- **The compiled replay is `BinPcsVerify.coinsBound`.** At the model instance, for every Merkle
suite of a wire width, every row with `rowOk` (`descriptorRows_rowOk`: every row a descriptor may
name), every proof whose lane lists hold 64 values each and whose lane and final-polynomial counts
are below `2^24` (what `BinPcsProof::from_bytes` gives; the shape checks refuse anything else
before the coins are used), and every token: `BinPcsC.coinsBound` pushes `eta`, `alpha` and every
round's pair of the coins `BinPcsVerify.coinsBound` draws from the token's transcript, appends the
grinding word and the query indices to the word list, checks nothing and leaves the digest list. -/
theorem coinsBound_model (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths)
    (hfit : ∀ l ∈ pf.lanes, l.length = 64) (hL : pf.lanes.length < 2 ^ 24) (hF : pf.final.length < 2 ^ 24)
    (tk : Tok) :
    let c := Spine.BinPcsVerify.coinsBound ms r pf tk.tr
    let tk' := BinPcsC.coinsBound (H := V (descriptorWords ms r ++ Xw) pf claims) tk
    tk'.s = tk.s ++ c.eta :: c.alpha :: pairsFlat c.rs ∧
      tk'.ws = tk.ws ++ (c.powWord :: c.qIdx).map UInt64.ofNat ∧ tk'.ok = tk.ok ∧ tk'.ds = tk.ds := by
  have hr' := RowOk.of hr
  have hnst := hr'.nst
  have hK : (pwordM pf 0 0).toNat = pf.lanes.length :=
    show (UInt64.ofNat pf.lanes.length).toNat = _ from toNat_ofNat_lt (by omega)
  have hFl : (pwordM pf 0 4).toNat = pf.final.length :=
    show (UInt64.ofNat pf.final.length).toNat = _ from toNat_ofNat_lt (by omega)
  have hN : (pwordM pf 1 0) = UInt64.ofNat pf.nonce := rfl
  -- the tokens `BinPcsC.coinsBound` passes through, at the model
  let t1 : Tok := { tk with tr := tk.tr.align }
  have e1 : Ops.align (H := (V (descriptorWords ms r ++ Xw) pf claims)) tk = t1 := rfl
  have e2 : absorbLanes (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 (pwordM pf 0 0) t1 = { t1 with tr := absorbLaneLists t1.tr pf.lanes } := by
    have := absorbLanes_model (descriptorWords ms r ++ Xw) pf claims hfit hL 0 (pwordM pf 0 0) t1 (by rw [hK]; simp)
    rw [hK, show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range', map_range_getD] at this
    exact this
  let ee := (absorbLaneLists t1.tr pf.lanes).challengeExt
  let aa := ee.2.challengeExt
  let t3 : Tok := { tk with tr := aa.2, s := tk.s ++ [ee.1] ++ [aa.1] }
  have e3 : Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) { t1 with tr := absorbLaneLists t1.tr pf.lanes }) = t3 := rfl
  let fs := foldStages ms.db pf r.folds.length r.folds 0 0 aa.2
  have e4 : stages (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 0 (nStages (V (descriptorWords ms r ++ Xw) pf claims)) t3 = { t3 with tr := fs.2, s := t3.s ++ pairsFlat fs.1 } :=
    stages_model (Xw := Xw) pf claims ms r hr' hdb r.folds 0 0 (nStages (V (descriptorWords ms r ++ Xw) pf claims)) t3 rfl (by rw [nStages_model (Xw := Xw) ms r pf claims hr'])
      (by rw [nStages_model (Xw := Xw) ms r pf claims hr']; simp) (by decide)
  let t4 : Tok := { t3 with tr := fs.2, s := t3.s ++ pairsFlat fs.1 }
  have e5 : absorbExts (H := (V (descriptorWords ms r ++ Xw) pf claims)) 3 0 (pwordM pf 0 4) t4 = { t4 with tr := fs.2.absorbExts pf.final } := by
    have := absorbExts_model (descriptorWords ms r ++ Xw) pf claims 3 0 (pwordM pf 0 4) t4 (by rw [hFl]; simp; omega)
    rw [hFl, show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range'] at this
    rw [this]
    have hl : (List.range pf.final.length).map (fun m => pextM pf 3 (UInt64.ofNat m)) = pf.final := by
      conv => rhs; rw [← map_range_getD pf.final zero]
      apply List.map_congr_left
      intro m hm
      have hm' : m < 2 ^ 64 := by simp at hm; omega
      simp only [pextM, show (3 : UInt64) ≠ 0 by decide, show (3 : UInt64) ≠ 1 by decide,
        show (3 : UInt64) ≠ 2 by decide, ↓reduceIte, toNat_ofNat_lt hm']
    rw [hl]
  let t5 : Tok := { t4 with tr := fs.2.absorbExts pf.final }
  let ts := runRounds (tailRound pf) (Spine.BinPcsVerify.totalFolds r) r.finalVars t5.tr
  have e6 : tailRounds (H := (V (descriptorWords ms r ++ Xw) pf claims)) (BinPcsC.totalFolds (V (descriptorWords ms r ++ Xw) pf claims)) (finalVars (V (descriptorWords ms r ++ Xw) pf claims)) t5 =
      { t5 with tr := ts.2, s := t5.s ++ pairsFlat ts.1 } := by
    have := tailRounds_model (descriptorWords ms r ++ Xw) pf claims (BinPcsC.totalFolds (V (descriptorWords ms r ++ Xw) pf claims)) (finalVars (V (descriptorWords ms r ++ Xw) pf claims)) t5
      (by have h1 : r.wordVars ≤ 64 := (show r.bitVars - 6 ≤ 64 by have := hr'.bv70; omega)
          have h2 : r.finalVars ≤ r.wordVars := hr'.fv
          rw [totalFolds_model (Xw := Xw) ms r pf claims hr', finalVars_model (Xw := Xw) ms r pf claims hr']; omega)
    rw [totalFolds_model (Xw := Xw) ms r pf claims hr', finalVars_model (Xw := Xw) ms r pf claims hr'] at this
    exact this
  let t6 : Tok := { t5 with tr := ts.2, s := t5.s ++ pairsFlat ts.1 }
  let ww := (ts.2.absorbWord pf.nonce).drawWord
  have e7 : Ops.drawWord (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.absorbWord (H := (V (descriptorWords ms r ++ Xw) pf claims)) t6 (pwordM pf 1 0)) =
      { t6 with tr := ww.2, last := UInt64.ofNat ww.1 } := by
    erw [m_absorbWord, m_drawWord]
    simp only [hN, absorbWord_ofNat_toNat]
    rfl
  let t7 : Tok := { t6 with tr := ww.2, last := UInt64.ofNat ww.1 }
  have e8 : Ops.pushW (H := (V (descriptorWords ms r ++ Xw) pf claims)) t7 (Ops.drawn (H := (V (descriptorWords ms r ++ Xw) pf claims)) t7) = { t7 with ws := tk.ws ++ [UInt64.ofNat ww.1] } := rfl
  let t8 : Tok := { t7 with ws := tk.ws ++ [UInt64.ofNat ww.1] }
  have hqb : (queryBits (V (descriptorWords ms r ++ Xw) pf claims)).toNat = Spine.BinPcsVerify.d0 r - r.folds.headD 0 := queryBits_model (Xw := Xw) ms r pf claims hr'
  obtain ⟨l, e9⟩ := sampleQueries_model (descriptorWords ms r ++ Xw) pf claims (queryBits (V (descriptorWords ms r ++ Xw) pf claims)) (by rw [hqb]; exact hr'.bits)
    (queries (V (descriptorWords ms r ++ Xw) pf claims)) t8
  have hT : (Ops.drawWord (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.absorbWord (H := (V (descriptorWords ms r ++ Xw) pf claims))
        (tailRounds (H := (V (descriptorWords ms r ++ Xw) pf claims)) (BinPcsC.totalFolds (V (descriptorWords ms r ++ Xw) pf claims)) (finalVars (V (descriptorWords ms r ++ Xw) pf claims))
          (absorbExts (H := (V (descriptorWords ms r ++ Xw) pf claims)) 3 0 (pwordM pf 0 4) (stages (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 0 (nStages (V (descriptorWords ms r ++ Xw) pf claims))
            (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (absorbLanes (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 (pwordM pf 0 0) (Ops.align (H := (V (descriptorWords ms r ++ Xw) pf claims)) tk)))))))
        (pwordM pf 1 0))) = t7 := by
    rw [e1, e2, e3, e4, e5, e6, e7]
  have hcb : BinPcsC.coinsBound (H := (V (descriptorWords ms r ++ Xw) pf claims)) tk =
      sampleQueries (H := (V (descriptorWords ms r ++ Xw) pf claims)) (queryBits (V (descriptorWords ms r ++ Xw) pf claims)) (queries (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.pushW (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.drawWord (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.absorbWord (H := (V (descriptorWords ms r ++ Xw) pf claims))
        (tailRounds (H := (V (descriptorWords ms r ++ Xw) pf claims)) (BinPcsC.totalFolds (V (descriptorWords ms r ++ Xw) pf claims)) (finalVars (V (descriptorWords ms r ++ Xw) pf claims))
          (absorbExts (H := (V (descriptorWords ms r ++ Xw) pf claims)) 3 0 (pwordM pf 0 4) (stages (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 0 (nStages (V (descriptorWords ms r ++ Xw) pf claims))
            (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (absorbLanes (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 (pwordM pf 0 0) (Ops.align (H := (V (descriptorWords ms r ++ Xw) pf claims)) tk)))))))
        (pwordM pf 1 0))) (Ops.drawn (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.drawWord (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.absorbWord (H := (V (descriptorWords ms r ++ Xw) pf claims))
        (tailRounds (H := (V (descriptorWords ms r ++ Xw) pf claims)) (BinPcsC.totalFolds (V (descriptorWords ms r ++ Xw) pf claims)) (finalVars (V (descriptorWords ms r ++ Xw) pf claims))
          (absorbExts (H := (V (descriptorWords ms r ++ Xw) pf claims)) 3 0 (pwordM pf 0 4) (stages (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 0 (nStages (V (descriptorWords ms r ++ Xw) pf claims))
            (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (Ops.drawExt (H := (V (descriptorWords ms r ++ Xw) pf claims)) (absorbLanes (H := (V (descriptorWords ms r ++ Xw) pf claims)) 0 (pwordM pf 0 0) (Ops.align (H := (V (descriptorWords ms r ++ Xw) pf claims)) tk)))))))
        (pwordM pf 1 0))))) := rfl
  rw [hT] at hcb
  rw [coinsBound_eq]
  dsimp only
  rw [hcb, e8, e9, hqb, queries_model (Xw := Xw) ms r pf claims hr']
  refine ⟨?_, ?_, rfl, rfl⟩
  · show tk.s ++ [ee.1] ++ [aa.1] ++ pairsFlat fs.1 ++ pairsFlat ts.1 = _
    rw [pairsFlat_append]
    simp only [List.append_assoc, List.cons_append]
    rfl
  · show tk.ws ++ [UInt64.ofNat ww.1] ++ _ = _
    simp only [List.append_assoc, List.singleton_append, List.map_cons]
    rfl

/-! ## The code's own check, and the scratch lists' lengths -/

/-- The compiled sum of the folds of stages `j, …, j + n - 1`. -/
theorem sumFolds_model (ms : MerkleSuite) (r : Row) (hr' : RowOk r) :
    ∀ (n : Nat) (j acc : UInt64), j.toNat + n ≤ r.folds.length → acc.toNat + 64 * n < 2 ^ 64 →
      (sumFolds (V (descriptorWords ms r ++ Xw) pf claims) j (UInt64.ofNat n) acc).toNat =
        acc.toNat + ((r.folds.drop j.toNat).take n).sum
  | 0, j, acc, _, _ => by
    rw [sumFolds]; simp
  | n + 1, j, acc, hj, hacc => by
    have hn : (0 : UInt64) < UInt64.ofNat (n + 1) :=
      UInt64.lt_iff_toNat_lt.2 (by rw [toNat_ofNat_lt (by omega)]; simp)
    have hpred : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
      apply UInt64.toNat_inj.1
      rw [toNat_pred hn, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; rfl
    have hlt : j.toNat < r.folds.length := by omega
    have hnst := hr'.nst
    have hf := fold_model (Xw := Xw) ms r pf claims hr' j (by have := hr'.nst; omega)
    have hk : r.folds.getD j.toNat 0 = r.folds[j.toNat] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have hk64 : r.folds[j.toNat] ≤ 64 := by have := hr'.folds _ (List.getElem_mem hlt); omega
    rw [hk] at hf
    rw [sumFolds, dite_cond_eq_true (eq_true hn), hpred]
    have hacc' : (acc + fold (V (descriptorWords ms r ++ Xw) pf claims) j).toNat = acc.toNat + r.folds[j.toNat] := by
      rw [UInt64.toNat_add, hf]; exact Nat.mod_eq_of_lt (by omega)
    rw [sumFolds_model ms r hr' n (j + 1) _ (by rw [toNat_succ (by omega)]; omega)
      (by rw [hacc']; omega), hacc', toNat_succ (by omega)]
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.sum_cons]
    omega

/-- **The code's own check takes the descriptor of every row with `rowOk`.** -/
theorem wordsOk_model (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) :
    wordsOk (V (descriptorWords ms r ++ Xw) pf claims) = true := by
  have hr' := RowOk.of hr
  have hbv := bitVars_model (Xw := Xw) ms r pf claims hr'
  have hwv := wordVars_model (Xw := Xw) ms r pf claims hr'
  have hd0 := d0_model (Xw := Xw) ms r pf claims hr'
  have hf0 := fold_model (Xw := Xw) ms r pf claims hr' 0 (by have := hr'.nst1; simp; omega)
  have hhd : r.folds.getD (0 : UInt64).toNat 0 = r.folds.headD 0 := by cases r.folds <;> rfl
  rw [hhd] at hf0
  have hqb := queryBits_model (Xw := Xw) ms r pf claims hr'
  have hns := nStages_model (Xw := Xw) ms r pf claims hr'
  have c1 : (6 : UInt64) ≤ bitVars (V (descriptorWords ms r ++ Xw) pf claims) := UInt64.le_iff_toNat_le.2 (by rw [hbv]; exact hr'.bv6)
  have c2 : bitVars (V (descriptorWords ms r ++ Xw) pf claims) ≤ 70 := UInt64.le_iff_toNat_le.2 (by rw [hbv]; exact hr'.bv70)
  have c3 : logInvRate (V (descriptorWords ms r ++ Xw) pf claims) ≤ 63 :=
    UInt64.le_iff_toNat_le.2 (by rw [logInvRate_model (Xw := Xw) ms r pf claims hr']; exact hr'.lir)
  have c4 : finalVars (V (descriptorWords ms r ++ Xw) pf claims) ≤ BinPcsC.wordVars (V (descriptorWords ms r ++ Xw) pf claims) :=
    UInt64.le_iff_toNat_le.2 (by rw [finalVars_model (Xw := Xw) ms r pf claims hr', hwv]; exact hr'.fv)
  have c4b : finalVars (V (descriptorWords ms r ++ Xw) pf claims) ≤ 16 :=
    UInt64.le_iff_toNat_le.2 (by rw [finalVars_model (Xw := Xw) ms r pf claims hr']; exact hr'.fv16)
  have c6b : (sumFolds (V (descriptorWords ms r ++ Xw) pf claims) 0 (nStages (V (descriptorWords ms r ++ Xw) pf claims)) 0 ==
      BinPcsC.totalFolds (V (descriptorWords ms r ++ Xw) pf claims)) = true := by
    have hsum := sumFolds_model (Xw := Xw) pf claims ms r hr' r.folds.length 0 0 (by simp)
      (by have := hr'.nst; simp; omega)
    have hn : nStages (V (descriptorWords ms r ++ Xw) pf claims) = UInt64.ofNat r.folds.length := rfl
    rw [hn]
    apply beq_iff_eq.2
    apply UInt64.toNat_inj.1
    rw [hsum, totalFolds_model (Xw := Xw) ms r pf claims hr']
    simp only [UInt64.toNat_zero, Nat.zero_add, List.drop_zero, List.take_length]
    rw [hr'.sum]; rfl
  have c4c : powBits (V (descriptorWords ms r ++ Xw) pf claims) ≤ 63 :=
    UInt64.le_iff_toNat_le.2 (by rw [powBits_model (Xw := Xw) ms r pf claims hr']; exact hr'.pow)
  have c4d : (1 : UInt64) ≤ nStages (V (descriptorWords ms r ++ Xw) pf claims) := UInt64.le_iff_toNat_le.2 (by rw [hns]; exact hr'.nst1)
  have c5 : nStages (V (descriptorWords ms r ++ Xw) pf claims) ≤ 64 := UInt64.le_iff_toNat_le.2 (by rw [hns]; exact hr'.nst)
  have c6 : allFrom (nStages (V (descriptorWords ms r ++ Xw) pf claims)) (fun j => fold (V (descriptorWords ms r ++ Xw) pf claims) j ≤ 16) 0 = true := by
    apply allFrom_true
    intro j _ hj
    rw [hns] at hj
    have hle : (fold (V (descriptorWords ms r ++ Xw) pf claims) j).toNat ≤ 16 := by
      rw [fold_model (Xw := Xw) ms r pf claims hr' j (by have := hr'.nst; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj]
      exact hr'.folds _ (List.getElem_mem hj)
    exact decide_eq_true (UInt64.le_iff_toNat_le.2 hle)
  have c7 : fold (V (descriptorWords ms r ++ Xw) pf claims) 0 ≤ BinPcsC.d0 (V (descriptorWords ms r ++ Xw) pf claims) := UInt64.le_iff_toNat_le.2 (by rw [hf0, hd0]; exact hr'.f0)
  have c8 : BinPcsC.d0 (V (descriptorWords ms r ++ Xw) pf claims) < 64 := UInt64.lt_iff_toNat_lt.2 (by rw [hd0]; exact hr'.d0)
  have c9 : queries (V (descriptorWords ms r ++ Xw) pf claims) < 0x1000000 :=
    UInt64.lt_iff_toNat_lt.2 (by rw [queries_model (Xw := Xw) ms r pf claims hr']; exact hr'.q)
  simp only [wordsOk, c1, c2, c3, c4, c4b, c4c, c4d, c5, c6, c6b, c7, c8, c9, decide_true, Bool.and_self]

omit [Permutation] in
theorem runRounds_length (f : Nat → Transcript → (E × E) × Transcript) :
    ∀ (i n : Nat) (t : Transcript), (runRounds f i n t).1.length = n
  | _, 0, _ => rfl
  | i, n + 1, t => by simp [runRounds, runRounds_length f (i + 1) n]

theorem foldStages_length (db : Nat) (nSt : Nat) :
    ∀ (L : List Nat) (s i : Nat) (t : Transcript), (foldStages db pf nSt L s i t).1.length = L.sum
  | [], _, _, _ => rfl
  | k :: ks, s, i, t => by
    simp [foldStages, runRounds_length, foldStages_length db nSt ks]

theorem sampleQueries_length (bits : Nat) : ∀ (n : Nat) (t : Transcript),
    (Spine.BinPcsVerify.sampleQueries bits n t).1.length = n
  | 0, _ => rfl
  | n + 1, t => by simp [Spine.BinPcsVerify.sampleQueries, sampleQueries_length bits n]

omit [Permutation] in
theorem pairsFlat_length (l : List (E × E)) : (pairsFlat l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [pairsFlat, ih]; omega

omit [Permutation] in
theorem sum_le_of_le (L : List Nat) (m : Nat) (h : ∀ k ∈ L, k ≤ m) : L.sum ≤ m * L.length := by
  induction L with
  | nil => simp
  | cons k ks ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h k List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem k hx)
    rw [Nat.mul_add, Nat.mul_one]; omega

omit [Permutation] in
/-- At the model, `room` on lists shorter than `2^64` (every token the compiled instance can
name) is that both are shorter than `2^30`. -/
theorem room_model (words : List Nat) (tk : Tok) (hs : tk.s.length < 2 ^ 64) (hws : tk.ws.length < 2 ^ 64)
    [Permutation] (h : room (H := V words pf claims) tk = true) : tk.s.length < 2 ^ 30 ∧ tk.ws.length < 2 ^ 30 := by
  simp only [room, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (UInt64.ofNat tk.s.length).toNat = tk.s.length := toNat_ofNat_lt hs
  have e2 : (UInt64.ofNat tk.ws.length).toNat = tk.ws.length := toNat_ofNat_lt hws
  exact ⟨by have : (Ops.len (H := V words pf claims) tk).toNat = tk.s.length := e1
            rw [this] at h1; exact h1,
         by have : (Ops.lenW (H := V words pf claims) tk).toNat = tk.ws.length := e2
            rw [this] at h2; exact h2⟩

/-- **The packed token never carries.** From a token whose lists are shorter than `2^30` (what
`room` checks, `room_model`), on a row with `rowOk`, the compiled replay leaves both lists shorter
than `2^31`, so the compiled instance's token `len + 2^32 lenW` is exact throughout. -/
theorem coinsBound_room (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths)
    (hfit : ∀ l ∈ pf.lanes, l.length = 64) (hL : pf.lanes.length < 2 ^ 24) (hF : pf.final.length < 2 ^ 24)
    (tk : Tok) (h1 : tk.s.length < 2 ^ 30) (h2 : tk.ws.length < 2 ^ 30) :
    (BinPcsC.coinsBound (H := V (descriptorWords ms r ++ Xw) pf claims) tk).s.length < 2 ^ 31 ∧
      (BinPcsC.coinsBound (H := V (descriptorWords ms r ++ Xw) pf claims) tk).ws.length < 2 ^ 31 := by
  have hr' := RowOk.of hr
  obtain ⟨hs, hws, -⟩ := coinsBound_model (Xw := Xw) pf claims ms r hr hdb hfit hL hF tk
  rw [hs, hws, coinsBound_eq]
  dsimp only
  have hsum := sum_le_of_le r.folds 64 (fun k hk => by have := hr'.folds k hk; omega)
  have := hr'.nst; have := hr'.q; have := hr'.fv; have := hr'.bv70
  have hwv : r.wordVars = r.bitVars - 6 := rfl
  simp only [List.length_append, List.length_cons, pairsFlat_length, foldStages_length, runRounds_length,
    List.length_map, sampleQueries_length]
  constructor <;> omega

/-- **The export runs the replay**: on the descriptor of a row with `rowOk` and a token with
`room`, `coinsBoundChecked` (the export `bp_coins_bound`) is `coinsBound`. -/
theorem coinsBoundChecked_model (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) (tk : Tok)
    (hroom : room (H := V (descriptorWords ms r ++ Xw) pf claims) tk = true) :
    coinsBoundChecked (H := V (descriptorWords ms r ++ Xw) pf claims) tk = BinPcsC.coinsBound (H := V (descriptorWords ms r ++ Xw) pf claims) tk := by
  unfold coinsBoundChecked
  rw [wordsOk_model (Xw := Xw) pf claims ms r hr, hroom]
  rfl

#assert_std_axioms absorbExts_model absorbLanes_model absorbRoot_model foldRounds_model tailRounds_model
  sampleQueries_model stages_model coinsBound_model sumFolds_model wordsOk_model room_model coinsBound_room
  coinsBoundChecked_model

end Dsig.Verifier.BinPcsCCoins
