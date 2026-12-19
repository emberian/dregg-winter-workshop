import Dsig.Verifier.BinPcsCStages
import Dsig.Verifier.BinPcsCFits

/-! # The compiled stages after `0` decide as `rebuildGo`, `merkleGo` and the final check

`BinPcsC.stagesC` runs the stages after `0` one at a time (its fiber indices, its symbols, its
Merkle check, its folds), then the final codeword's check (`finalCheck`).
`BinPcsVerify.queryPhase` runs them as `rebuildGo` (every stage's indices, symbols and folds),
then `merkleGo` (every stage's Merkle check), then the final check. `stagesOk` is that verdict on
the stages from `s`.

* `stagesOk_nil`, `stagesOk_cons`: the verdict on no stage is the final check's; on a stage and
  the rest it is the stage's shape, its Merkle check and the verdict on the rest.
* **`stagesC_model`**: at the model instance (`instModel`, any `Permutation`), the compiled
  stages keep the evaluation's verdict exactly when `stagesOk` holds, for every row the code takes
  (`RowOk`) and every proof `decodeProof` returns (`Fits`), given the final check's statement
  `FinalCheckSpec` (what `finalCheck_model` proves). -/

namespace Dsig.Verifier.BinPcsCQuery

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add)
open Dsig.Verifier.BinPcsCTwiddle (rowWords)
open Dsig.Verifier.BinPcsCStages (flatPos)
open Dsig.Verifier.BinPcsCFits (Fits)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-! ## The model's verdict on the stages from `s` -/

/-- `queryPhase`'s verdict on the stages from `s` (their folds `ks`, height `d` before stage `s`,
first round `step`), from the previous stage's positions `prev` and folds: `rebuildGo`, then
`merkleGo`, then `fin` of the last stage's positions and folds. -/
def stagesOk [Permutation] (ms : MerkleSuite) (tws : Subspaces) (fc : Array (E × E)) (pf : Proof)
    (fin : List Nat → List E → Bool) (ks : List Nat) (s d step : Nat) (prev : List Nat) (folds : List E) : Bool :=
  match rebuildGo tws fc pf ks s step prev folds with
  | .error _ => false
  | .ok (st, lq, lf) =>
    match merkleGo ms pf ks s d st with
    | .error _ => false
    | .ok () => fin lq lf

theorem stagesOk_nil [Permutation] (ms : MerkleSuite) (tws : Subspaces) (fc : Array (E × E)) (pf : Proof)
    (fin : List Nat → List E → Bool) (s d step : Nat) (prev : List Nat) (folds : List E) :
    stagesOk ms tws fc pf fin [] s d step prev folds = fin prev folds := by
  simp [stagesOk, rebuildGo, merkleGo]

/-- A stage's fibers (`rebuildGo`'s `fibers`). -/
abbrev fibersOf (pf : Proof) (k s : Nat) (prev : List Nat) (folds : List E) : List E :=
  fill ((dedupSorted (prev.map (· >>> k))).flatMap fun q => (List.range (2 ^ k)).map fun x => q * 2 ^ k + x)
    (prev.zip folds) (pf.openings.getD s default).ext

/-- A stage's folds (`rebuildGo`'s `folds'`). -/
abbrev foldsOf (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) (k s step : Nat) (prev : List Nat)
    (folds : List E) : List E :=
  ((dedupSorted (prev.map (· >>> k))).zip (chunks (2 ^ k) (fibersOf pf k s prev folds))).map
    fun x => foldFiber tws fc x.1 k step x.2

/-- A stage's Merkle verdict (`merkleGo`'s check of stage `s` at height `d - k`). -/
abbrev rootOkOf [Permutation] (ms : MerkleSuite) (pf : Proof) (k s d : Nat) (prev : List Nat) (folds : List E) : Bool :=
  decide (rootFromOpening ms s (d - k)
    (((dedupSorted (prev.map (· >>> k))).zip (chunks (2 ^ k) (fibersOf pf k s prev folds))).map
      fun x => (x.1, hashLeafExt ms s x.1 x.2)) (pf.openings.getD s default).sibs = some (pf.roots.getD (s - 1) []))

/-- **The verdict on a stage and the rest**: its shape (no base symbols, as many extension
symbols as its fibers have positions the previous stage did not fold), its Merkle check against
inner root `s - 1`, and the verdict on the rest. -/
theorem stagesOk_cons [Permutation] (ms : MerkleSuite) (tws : Subspaces) (fc : Array (E × E)) (pf : Proof)
    (fin : List Nat → List E → Bool) (k : Nat) (ks : List Nat) (s d step : Nat) (prev : List Nat) (folds : List E) :
    stagesOk ms tws fc pf fin (k :: ks) s d step prev folds =
      ((pf.openings.getD s default).base.isEmpty &&
        (pf.openings.getD s default).ext.length == (dedupSorted (prev.map (· >>> k))).length * 2 ^ k - prev.length &&
        rootOkOf ms pf k s d prev folds &&
        stagesOk ms tws fc pf fin ks (s + 1) (d - k) (step + k) (dedupSorted (prev.map (· >>> k)))
          (foldsOf tws fc pf k s step prev folds)) := by
  unfold stagesOk
  rw [rebuildGo]
  simp only []
  by_cases h1 : (pf.openings.getD s default).base.isEmpty = true
  · by_cases h2 : (pf.openings.getD s default).ext.length = (dedupSorted (prev.map (· >>> k))).length * 2 ^ k - prev.length
    · have hc : (!(pf.openings.getD s default).base.isEmpty ||
          (pf.openings.getD s default).ext.length != (dedupSorted (prev.map (· >>> k))).length * 2 ^ k - prev.length) = false := by
        rw [h1, h2]; simp
      rw [if_neg (by rw [hc]; decide), h1, h2, beq_self_eq_true, Bool.true_and, Bool.true_and]
      cases hr : rebuildGo tws fc pf ks (s + 1) (step + k) (dedupSorted (prev.map (· >>> k)))
          (foldsOf tws fc pf k s step prev folds) with
      | error e =>
        simp only [Bool.and_false]
      | ok v =>
        obtain ⟨st, lq, lf⟩ := v
        simp only []
        rw [merkleGo]
        by_cases hm : rootOkOf ms pf k s d prev folds = true
        · have hm' := of_decide_eq_true hm
          simp only [hm, Bool.true_and]
          rw [if_neg (by intro h; rw [hm', bne_self_eq_false] at h; exact Bool.false_ne_true h)]
        · have hm' : ¬ (rootFromOpening ms s (d - k)
              (((dedupSorted (prev.map (· >>> k))).zip (chunks (2 ^ k) (fibersOf pf k s prev folds))).map
                fun x => (x.1, hashLeafExt ms s x.1 x.2)) (pf.openings.getD s default).sibs =
                some (pf.roots.getD (s - 1) [])) := fun h => hm (decide_eq_true h)
          simp only [Bool.not_eq_true] at hm
          simp only [hm, Bool.false_and]
          rw [if_pos (by rw [bne_iff_ne]; exact hm')]
    · have hc : (!(pf.openings.getD s default).base.isEmpty ||
          (pf.openings.getD s default).ext.length != (dedupSorted (prev.map (· >>> k))).length * 2 ^ k - prev.length) = true := by
        rw [h1]; simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq]; exact h2
      have h2' : ((pf.openings.getD s default).ext.length ==
          (dedupSorted (prev.map (· >>> k))).length * 2 ^ k - prev.length) = false := beq_eq_false_iff_ne.2 h2
      rw [if_pos hc, h2']
      simp only [Bool.and_false, Bool.false_and]
  · have hc : (!(pf.openings.getD s default).base.isEmpty ||
        (pf.openings.getD s default).ext.length != (dedupSorted (prev.map (· >>> k))).length * 2 ^ k - prev.length) = true := by
      simp only [Bool.not_eq_true] at h1; rw [h1]; simp only [Bool.not_false, Bool.true_or]
    simp only [Bool.not_eq_true] at h1
    rw [if_pos hc, h1]
    simp only [Bool.false_and]

/-! ## List facts -/

theorem length_fill : ∀ (ps : List Nat) (known : List (Nat × E)) (sent : List E), (fill ps known sent).length = ps.length
  | [], _, _ => by simp [fill]
  | p :: ps, known, sent => by
    rw [fill]
    cases h : known.dropWhile (fun e => decide (e.1 < p)) with
    | nil => simp only [List.length_cons, length_fill ps]
    | cons e r =>
      simp only []
      split <;> simp only [List.length_cons, length_fill ps]

theorem mem_ds_sub : ∀ (l : List Nat) (x : Nat), x ∈ dedupSorted l → x ∈ l
  | [], _, h => by rw [BinPcsCQuerySort.ds_nil] at h; exact h
  | [a], _, h => by rw [BinPcsCQuerySort.ds_single] at h; exact h
  | a :: b :: t, x, h => by
    rw [BinPcsCQuerySort.ds_cons_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_ds_sub (b :: t) x h)
    · rcases List.mem_cons.1 h with e | h
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_ds_sub (b :: t) x h)

theorem length_ds_le : ∀ l : List Nat, (dedupSorted l).length ≤ l.length
  | [] => by rw [BinPcsCQuerySort.ds_nil]; exact Nat.le_refl _
  | [a] => by rw [BinPcsCQuerySort.ds_single]; exact Nat.le_refl _
  | a :: b :: t => by
    have ih := length_ds_le (b :: t)
    rw [BinPcsCQuerySort.ds_cons_cons]
    split
    · simp only [List.length_cons] at ih ⊢; omega
    · simp only [List.length_cons] at ih ⊢; omega

theorem ws_split (ws : List UInt64) (pq : Nat) (P : List UInt64) (h : ∀ i < P.length, ws.getD (pq + i) 0 = P.getD i 0)
    (hl : pq + P.length ≤ ws.length) : ws = ws.take pq ++ P ++ ws.drop (pq + P.length) := by
  have hP : (ws.drop pq).take P.length = P := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    have := h i h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
    simp only [List.getElem_take, List.getElem_drop]
    exact this
  conv => lhs; rw [← List.take_append_drop pq ws, ← List.take_append_drop P.length (ws.drop pq)]
  rw [hP, List.drop_drop, List.append_assoc]

theorem getD_zip_chunks {α β : Type} (n : Nat) (hn : 0 < n) (G : Nat → List α → β) (dflt : β) :
    ∀ (Q : List Nat) (xs : List α), xs.length = Q.length * n → ∀ j < Q.length,
      ((Q.zip (chunks n xs)).map fun x => G x.1 x.2).getD j dflt = G (Q.getD j 0) ((xs.drop (j * n)).take n)
  | [], _, _, j, hj => by simp at hj
  | q :: Q, xs, hl, j, hj => by
    simp only [List.length_cons] at hl hj
    rw [BinPcsCMerkle.chunks_cons n hn xs (by rw [hl, Nat.add_mul]; omega), List.zip_cons_cons, List.map_cons]
    rcases j with _ | j
    · simp
    · rw [List.getD_cons_succ, getD_zip_chunks n hn G dflt Q (xs.drop n) (by simp [hl, Nat.add_mul]) j (by omega),
        List.getD_cons_succ, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm n]

theorem length_zip_chunks {α β : Type} (n : Nat) (hn : 0 < n) (G : Nat → List α → β) :
    ∀ (Q : List Nat) (xs : List α), xs.length = Q.length * n → ((Q.zip (chunks n xs)).map fun x => G x.1 x.2).length = Q.length
  | [], _, _ => by simp
  | q :: Q, xs, hl => by
    simp only [List.length_cons] at hl
    rw [BinPcsCMerkle.chunks_cons n hn xs (by rw [hl, Nat.add_mul]; omega), List.zip_cons_cons, List.map_cons,
      List.length_cons, length_zip_chunks n hn G Q (xs.drop n) (by simp [hl, Nat.add_mul])]
    rfl

theorem map_shr (prev : List Nat) (hp : ∀ x ∈ prev, x < 2 ^ 64) (k : Nat) :
    (prev.map UInt64.ofNat).map (fun p => p.toNat >>> k) = prev.map (· >>> k) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]
  rw [toNat_small (hp x hx)]

/-- A fiber index of the next stage, `p >>> k` for `p < 2^64`, has `(q + 1) 2^k ≤ 2^64`. -/
theorem shr_succ_mul {p k : Nat} (hp : p < 2 ^ 64) (hk : k ≤ 64) : (p >>> k + 1) * 2 ^ k ≤ 2 ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have : p / 2 ^ k < 2 ^ (64 - k) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← h2]; exact hp)
  rw [h2]
  exact Nat.mul_le_mul_right _ this

/-! ## The compiled stages -/

section model

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

theorem m_pword45 (s : Nat) (hs : s < 2 ^ 64) :
    Ops.pword W 4 (UInt64.ofNat s) = UInt64.ofNat (pf.openings.getD s default).base.length ∧
      Ops.pword W 5 (UInt64.ofNat s) = UInt64.ofNat (pf.openings.getD s default).ext.length := by
  constructor
  · show pwordM pf 4 (UInt64.ofNat s) = _
    simp [pwordM, toNat_small hs, List.getD_eq_getElem?_getD]
  · show pwordM pf 5 (UInt64.ofNat s) = _
    simp [pwordM, toNat_small hs, List.getD_eq_getElem?_getD]

variable (Xw) in
/-- **What `finalCheck_model` states**, in the form `stagesC_model` takes it: the final check at
the last stage's positions `lq` (words from `pq`, below `2^(finalVars + logInvRate)`, the final
codeword's length) and folds `lf` (scratch indices
from `pfi`), with the twiddle table `rowWords D L` from word `pre.length`, keeps the evaluation's
verdict exactly when `fin lq lf`. `BinPcsCFinalWhole.finalCheck_model` discharges it with `fin` the
model's check against `finalCodeword`. -/
def FinalCheckSpec (pre : List UInt64) (D : Nat) (L : List (GF2_64 × List GF2_64))
    (fin : List Nat → List E → Bool) : Prop :=
  ∀ (t : Tok) (X : List UInt64) (pq pfi : Nat) (lq : List Nat) (lf : List E),
    t.ws = pre ++ rowWords D L ++ X →
    (∀ i < lq.length, t.ws.getD (pq + i) 0 = UInt64.ofNat (lq.getD i 0)) → (∀ x ∈ lq, x < 2 ^ 64) →
    (∀ x ∈ lq, x < 2 ^ (r.finalVars + r.logInvRate)) → pq + lq.length ≤ t.ws.length →
    (∀ i < lq.length, (t.ws.getD (pfi + i) 0).toNat < t.s.length) →
    (∀ i < lq.length, t.s.getD (t.ws.getD (pfi + i) 0).toNat zero = lf.getD i zero) →
    pfi + lq.length ≤ t.ws.length → lf.length = lq.length → lq.length < 2 ^ 24 →
    t.s.length < 2 ^ 40 → t.ws.length < 2 ^ 55 →
    (finalCheck (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat L.length) (UInt64.ofNat pq)
      (UInt64.ofNat lq.length) (UInt64.ofNat pfi) t).ok = (t.ok && fin lq lf)

/-- **The compiled stages after `0` decide as `queryPhase`'s `rebuildGo`, `merkleGo` and final
check.** From stage `s ≥ 1` (the row's folds from `s` are `ks`, the height before it `d`, its
first round `step`), with the previous stage's positions `prev` on the word list from `pq` and
their folds at the scratch indices from `pfi`, the twiddle table `rowWords (d0 r) L` from word
`pre.length` and the fold challenges of rounds below `T` at `c0 + 2 + 2 rr`, `c0 + 3 + 2 rr`,
`stagesC` keeps the evaluation's verdict exactly when `stagesOk` holds. Hypotheses: `RowOk r`
and `Fits pf` (from `wordsOk` and `decodeProof`, discharged by `queryStages_model`), the token's
layout (established by the stage before, or by `queryStages` for stage `1`), list lengths
within the lemmas' ceilings, and `FinalCheckSpec` (`finalCheck_model`). -/
theorem stagesC_model (hr : RowOk r) (hfit : Fits pf) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d0 r) (hLn : L.length < 2 ^ 20) (pre : List UInt64) (hpre : pre.length < 2 ^ 40)
    (c0 T : Nat) (fc : Array (E × E)) (hT : c0 + 3 + 2 * T < 2 ^ 40) (hT20 : T + 1 < 2 ^ 20)
    (fin : List Nat → List E → Bool) (hfin : FinalCheckSpec ms r pf claims Xw pre (d0 r) L fin) :
    ∀ (ks : List Nat) (s d step pq pfi : Nat) (prev : List Nat) (folds : List E) (t : Tok) (X : List UInt64),
      ks = r.folds.drop s → 1 ≤ s → step + ks.sum ≤ T → ks.sum ≤ d → d < 64 →
      d = r.finalVars + r.logInvRate + ks.sum → (∀ x ∈ prev, x < 2 ^ d) →
      t.ws = pre ++ rowWords (d0 r) L ++ X →
      (∀ rr < T, c0 + 3 + 2 * rr < t.s.length ∧ t.s.getD (c0 + 2 + 2 * rr) zero = (fc.getD rr (zero, zero)).1 ∧
        t.s.getD (c0 + 3 + 2 * rr) zero = (fc.getD rr (zero, zero)).2) →
      (∀ i < prev.length, t.ws.getD (pq + i) 0 = UInt64.ofNat (prev.getD i 0)) → pq + prev.length ≤ t.ws.length →
      (∀ x ∈ prev, x < 2 ^ 64) → prev.length < 2 ^ 24 →
      (∀ i < prev.length, (t.ws.getD (pfi + i) 0).toNat < t.s.length) →
      (∀ i < prev.length, t.s.getD (t.ws.getD (pfi + i) 0).toNat zero = folds.getD i zero) →
      pfi + prev.length ≤ t.ws.length → folds.length = prev.length →
      t.s.length + ks.length * 2 ^ 27 < 2 ^ 40 → t.ws.length + t.ds.length + ks.length * 2 ^ 37 < 2 ^ 55 →
      (stagesC (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat L.length) (UInt64.ofNat s)
          (UInt64.ofNat ks.length) (UInt64.ofNat d) (UInt64.ofNat step) (UInt64.ofNat pq) (UInt64.ofNat prev.length)
          (UInt64.ofNat pfi) t).ok =
        (t.ok && stagesOk (suiteW (descriptorWords ms r ++ Xw)) L.toArray fc pf fin ks s d step prev folds) := by
  have hd0 : BinPcsC.d0 W = UInt64.ofNat (d0 r) := by
    apply UInt64.toNat_inj.1
    have hd0e : Spine.BinPcsVerify.d0 r = r.bitVars - 6 + r.logInvRate := rfl
    rw [d0_model (Xw := Xw) ms r pf claims hr, toNat_small (by have := hr.d0; omega), hd0e]
  intro ks
  induction ks with
  | nil =>
    intro s d step pq pfi prev folds t X _ _ _ _ _ hdF hpd hws _ hpv hpq hp64 hp24 hfi hfo hpfi hfl hsz hwz
    rw [stagesC]
    simp only [List.length_nil, not_lt_zero', ↓reduceDIte]
    rw [stagesOk_nil]
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hsz hwz
    simp only [List.sum_nil, Nat.add_zero] at hdF
    exact hfin t X pq pfi prev folds hws hpv hp64 (by rw [← hdF]; exact hpd) hpq hfi hfo hpfi hfl hp24 hsz (by omega)
  | cons k ks ih =>
    intro s d step pq pfi prev folds t X hks hs hT' hd hd64 hdF hpd hws hco hpv hpq hp64 hp24 hfi hfo hpfi hfl hsz hwz
    simp only [List.length_cons, List.sum_cons] at hT' hd hsz hwz hdF
    have hmem : k ∈ r.folds := List.mem_of_mem_drop (by rw [← hks]; exact List.mem_cons_self)
    have hk16 : k ≤ 16 := hr.folds k hmem
    have hslt : s < r.folds.length := by
      have := congrArg List.length hks
      simp only [List.length_cons, List.length_drop] at this; omega
    have hs64 : s < 64 := by have := hr.nst; omega
    have hkget : r.folds.getD s 0 = k := by
      have h1 : (r.folds.drop s).head? = some k := by rw [← hks]; rfl
      rw [List.head?_drop] at h1
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have hks' : ks = r.folds.drop (s + 1) := by
      have := congrArg List.tail hks
      rw [List.tail_cons, List.tail_drop] at this; exact this
    have hfold : fold W (UInt64.ofNat s) = UInt64.ofNat k := by
      apply UInt64.toNat_inj.1
      rw [fold_model (Xw := Xw) ms r pf claims hr _ (by rw [toNat_small (by omega)]; omega), toNat_small (by omega),
        toNat_small (by omega), hkget]
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := ks.length) (by omega)
    rw [stagesC]
    simp only [List.length_cons, hp, ↓reduceDIte]
    rw [hfold, hsub]
    -- the next stage's fiber indices
    have hsplit := ws_split t.ws pq (prev.map UInt64.ofNat) (fun i hi => by
      simp only [List.length_map] at hi
      rw [hpv i hi, BinPcsCStages.getD_at _ _ _ hi, BinPcsCStages.getD_at _ _ _ (by simpa using hi), List.getElem_map])
      (by simp; omega)
    have hnq := BinPcsCStages.nextQGo_model (descriptorWords ms r ++ Xw) pf claims t (t.ws.take pq) (prev.map UInt64.ofNat)
      (t.ws.drop (pq + (prev.map UInt64.ofNat).length)) hsplit k (by omega) (by simp; omega) prev.length 0 t (by simp)
    simp only [List.length_take, List.length_map, List.drop_zero, Nat.min_eq_left (show pq ≤ t.ws.length by omega)] at hnq
    rw [map_shr prev hp64 k, show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hnq
    rw [hnq]
    generalize hQ : dedupSorted (prev.map (· >>> k)) = Q at *
    have hQl : Q.length ≤ prev.length := by rw [← hQ]; exact Nat.le_trans (length_ds_le _) (by simp)
    have hQmem : ∀ q ∈ Q, ∃ p ∈ prev, q = p >>> k := by
      intro q hq; rw [← hQ] at hq
      obtain ⟨p, hp', e⟩ := List.mem_map.1 (mem_ds_sub _ _ hq)
      exact ⟨p, hp', e.symm⟩
    have hQd : ∀ q ∈ Q, q < 2 ^ (d - k) := by
      intro q hq; obtain ⟨p, hp', rfl⟩ := hQmem q hq
      rw [Nat.shiftRight_eq_div_pow]
      have h2 : 2 ^ d = 2 ^ (d - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← h2]; exact hpd p hp')
    have hQ64 : ∀ q ∈ Q, q < 2 ^ 64 := by
      intro q hq; obtain ⟨p, hp', rfl⟩ := hQmem q hq
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (hp64 p hp')
    have hQb : ∀ q ∈ Q, (q + 1) * 2 ^ k ≤ 2 ^ 64 := by
      intro q hq; obtain ⟨p, hp', rfl⟩ := hQmem q hq
      exact shr_succ_mul (hp64 p hp') (by omega)
    have hk2 : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk16
    have hQk : Q.length * 2 ^ k < 2 ^ 41 := by
      have := Nat.mul_le_mul hQl hk2; omega
    simp only [m_lenW, m_len, List.length_append, List.length_map]
    rw [BinPcsCClimb.sub_ofNat (a := t.ws.length + Q.length) (b := t.ws.length) (by omega) (by omega),
      Nat.add_sub_cancel_left, BinPcsCMerkle.shl_ofNat' (by omega) (by omega)]
    obtain ⟨hpw4, hpw5⟩ := m_pword45 (Xw := Xw) ms r pf claims s (by omega)
    have hop : pf.openings.getD s default ∈ pf.openings ∨ pf.openings.getD s default = default := by
      rw [List.getD_eq_getElem?_getD]
      cases h : pf.openings[s]? with
      | none => exact Or.inr rfl
      | some o => exact Or.inl (List.mem_of_getElem? h)
    have hobnd : (pf.openings.getD s default).base.length ≤ 2 ^ 20 ∧ (pf.openings.getD s default).ext.length ≤ 2 ^ 20 ∧
        (pf.openings.getD s default).sibs.length ≤ 2 ^ 20 := by
      rcases hop with h | h
      · exact hfit.opens _ h
      · rw [h]; exact ⟨by decide, by decide, by decide⟩
    have hcond : (Ops.pword W 4 (UInt64.ofNat s) == 0 &&
        Ops.pword W 5 (UInt64.ofNat s) == if UInt64.ofNat prev.length ≤ UInt64.ofNat (Q.length * 2 ^ k) then
          UInt64.ofNat (Q.length * 2 ^ k) - UInt64.ofNat prev.length else 0) =
        ((pf.openings.getD s default).base.isEmpty &&
          (pf.openings.getD s default).ext.length == Q.length * 2 ^ k - prev.length) := by
      rw [hpw4, hpw5, BinPcsCClimb.beq0_ofNat (by omega)]
      have he : (if UInt64.ofNat prev.length ≤ UInt64.ofNat (Q.length * 2 ^ k) then
          UInt64.ofNat (Q.length * 2 ^ k) - UInt64.ofNat prev.length else 0) = UInt64.ofNat (Q.length * 2 ^ k - prev.length) := by
        by_cases hle : prev.length ≤ Q.length * 2 ^ k
        · rw [if_pos (UInt64.le_iff_toNat_le.2 (by rw [toNat_small (by omega), toNat_small (by omega)]; exact hle)),
            BinPcsCClimb.sub_ofNat hle (by omega)]
        · rw [if_neg (fun h => hle (by have := UInt64.le_iff_toNat_le.1 h; rwa [toNat_small (by omega), toNat_small (by omega)] at this)),
            show Q.length * 2 ^ k - prev.length = 0 by omega]; rfl
      rw [he, BinPcsCClimb.beq_ofNat (by omega) (by omega)]
      cases (pf.openings.getD s default).base <;> simp
    rw [hcond, stagesOk_cons, hQ]
    by_cases hsh : ((pf.openings.getD s default).base.isEmpty &&
        (pf.openings.getD s default).ext.length == Q.length * 2 ^ k - prev.length) = true
    · rw [if_pos hsh]
      simp only [Bool.and_eq_true, beq_iff_eq] at hsh
      obtain ⟨hbase, hext⟩ := hsh
      have hm25 : Q.length * 2 ^ k < 2 ^ 25 := by omega
      have hrdQ : ∀ i < Q.length, (t.ws ++ Q.map UInt64.ofNat).getD (t.ws.length + i) 0 = UInt64.ofNat (Q.getD i 0) := by
        intro i hi
        have := BinPcsCClimb.getD_append_at t.ws (Q.map UInt64.ofNat) [] 0 i (by simpa using hi)
        rw [List.append_nil] at this
        rw [this, BinPcsCStages.getD_at _ _ _ (by simpa using hi), BinPcsCStages.getD_at _ _ _ hi, List.getElem_map]
      have hfill := BinPcsCStages.fillGo_model (descriptorWords ms r ++ Xw) pf claims
        { t with ws := t.ws ++ Q.map UInt64.ofNat } s k t.ws.length pq pfi Q prev folds hs (by omega) (by omega)
        hrdQ hQb (by omega) (by omega)
        (fun i hi => by
          show (t.ws ++ _).getD _ _ = _
          rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]; exact hpv i hi)
        hp64 (by omega)
        (fun i hi => by
          show t.s.getD ((t.ws ++ _).getD _ _).toNat _ = _
          rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]; exact hfo i hi)
        (by omega) hfl { t with ws := t.ws ++ Q.map UInt64.ofNat }
      rw [hfill]
      generalize hF : fill (Q.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)) (prev.zip folds)
        (pf.openings.getD s default).ext = F at *
      have hFl : F.length = Q.length * 2 ^ k := by
        rw [← hF, length_fill]; have := BinPcsCStages.flatPos_length k Q; unfold BinPcsCStages.flatPos at this; exact this
      simp only [BinPcsCClimb.m_lenD, BinPcsCMerkle.m_iroot]
      rw [BinPcsCClimb.sub_ofNat (a := d) (b := k) (by omega) (by omega),
        show (UInt64.ofNat s - 1).toNat = s - 1 by rw [BinPcsCFold.sub1_ofNat hs (by omega), toNat_small (by omega)]]
      obtain ⟨ws1, ds1, hms, hb1⟩ := BinPcsCMerkle.merkleStage_model (descriptorWords ms r ++ Xw) pf claims s (d - k) k t.s.length
        (by omega) (by omega) (by omega) (by simp only [BinPcsCClimb.sibsOf]; omega) t.ws (Q.map UInt64.ofNat) []
        { tr := t.tr, s := t.s ++ F, ws := t.ws ++ List.map UInt64.ofNat Q, last := t.last, ok := t.ok,
          ds := t.ds ++ [pf.roots.getD (s - 1) []] } (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
        (UInt64.ofNat t.ds.length) (by simp only [List.length_append, List.length_singleton]; rw [toNat_small (by omega)]; omega)
      simp only [List.length_map] at hms
      rw [hms]
      have hroot : (t.ds ++ [pf.roots.getD (s - 1) []]).getD (UInt64.ofNat t.ds.length).toNat [] = pf.roots.getD (s - 1) [] := by
        rw [toNat_small (by omega)]; simp
      have hrok : decide (BinPcsCMerkle.stageRootOk (descriptorWords ms r ++ Xw) pf s (d - k) t.s.length k (List.map UInt64.ofNat Q)
          (t.s ++ F) ((t.ds ++ [pf.roots.getD (s - 1) []]).getD (UInt64.ofNat t.ds.length).toNat [])) =
          rootOkOf (suiteW (descriptorWords ms r ++ Xw)) pf k s d prev folds := by
        unfold rootOkOf fibersOf
        rw [hQ, hF, hroot, BinPcsCMerkle.leaves_eq_model_ext (suiteW (descriptorWords ms r ++ Xw)) pf t.s F [] s k (by omega) Q hQ64 hFl,
          List.append_nil]
      rw [hrok, hd0, BinPcsCClimb.ofNat_p1, ofNat_add step k]
      generalize hok : (t.ok && rootOkOf (suiteW (descriptorWords ms r ++ Xw)) pf k s d prev folds) = okv
      have hfg := BinPcsCStages.foldsGo_model (descriptorWords ms r ++ Xw) pf claims (d0 r)
        (by have := hr.d0; show r.bitVars - 6 + r.logInvRate < 2 ^ 20; omega) L hL hLn pre hpre c0 k step fc hk16
        (by omega) (by omega) t.ws.length t.s.length Q (fun j => (F.drop (j * 2 ^ k)).take (2 ^ k))
        (fun q hq => by have h1 := hQb q hq; have h2 := Nat.two_pow_pos k; rw [Nat.add_mul, Nat.one_mul] at h1; omega)
        (fun j hj => by
          simp only [List.length_take, List.length_drop, hFl]
          have := BinPcsCStages.mul_succ_le (p := 2 ^ k) hj; omega)
        (by omega) (by omega) Q.length 0
        { tr := t.tr, s := t.s ++ F, ws := t.ws ++ List.map UInt64.ofNat Q ++ ws1, last := t.last, ok := okv,
          ds := t.ds ++ [pf.roots.getD (s - 1) []] ++ ds1 }
        (X ++ List.map UInt64.ofNat Q ++ ws1) (by omega) (by rw [hws]; simp)
        (by simp only [List.length_append, List.length_map]; omega)
        (fun j hj => by
          show (t.ws ++ List.map UInt64.ofNat Q ++ ws1).getD _ _ = _
          rw [BinPcsCClimb.getD_append_at _ _ _ _ _ (by simpa using hj), BinPcsCStages.getD_at _ _ _ (by simpa using hj),
            BinPcsCStages.getD_at _ _ _ hj, List.getElem_map])
        (fun j hj x hx => by
          show (t.s ++ F).getD _ _ = _
          have hjk := BinPcsCStages.mul_succ_le (p := 2 ^ k) hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hx, List.getElem?_drop]
          congr 2; omega)
        (by simp only [List.length_append, List.length_map]; omega)
        (fun rr h1 h2 => by
          obtain ⟨a1, a2, a3⟩ := hco rr (by omega)
          refine ⟨by simp; omega, ?_, ?_⟩
          · show (t.s ++ F).getD _ _ = _; rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a2]
          · show (t.s ++ F).getD _ _ = _; rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a3])
        (by
          simp only [List.length_append]
          have : Q.length * 2 ^ (k + 1) = Q.length * 2 ^ k * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k + 1 ≤ 17 by omega)
          omega)
        (by simp only [List.length_append, List.length_map]; omega)
      obtain ⟨s', ws', hwl', hsl', hfe, hfv⟩ := hfg
      rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hfe
      rw [hfe]
      simp only [List.length_append, List.length_map]
      simp only [Nat.zero_add] at hfv
      have hk1 : Q.length * 2 ^ (k + 1) = Q.length * 2 ^ k * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
      have hfl' := length_zip_chunks (2 ^ k) (Nat.two_pow_pos k) (fun q f => foldFiber L.toArray fc q k step f) Q F hFl
      rw [ih (s + 1) (d - k) (step + k) t.ws.length (t.ws.length + Q.length + ws1.length) Q
        (foldsOf L.toArray fc pf k s step prev folds)
        { tr := t.tr, s := t.s ++ F ++ s', ws := t.ws ++ List.map UInt64.ofNat Q ++ ws1 ++ ws', last := t.last, ok := okv,
          ds := t.ds ++ [pf.roots.getD (s - 1) []] ++ ds1 }
        (X ++ List.map UInt64.ofNat Q ++ ws1 ++ ws') hks' (by omega) (by omega) (by omega) (by omega) (by omega) hQd
        (by rw [hws]; simp)
        (fun rr hrr => by
          obtain ⟨a1, a2, a3⟩ := hco rr hrr
          refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
          · show (t.s ++ F ++ s').getD _ _ = _
            rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a2]
          · show (t.s ++ F ++ s').getD _ _ = _
            rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a3])
        (fun i hi => by
          show (t.ws ++ List.map UInt64.ofNat Q ++ ws1 ++ ws').getD _ _ = _
          rw [List.append_assoc (t.ws ++ List.map UInt64.ofNat Q),
            BinPcsCClimb.getD_append_at _ _ _ _ _ (by simpa using hi), BinPcsCStages.getD_at _ _ _ (by simpa using hi),
            BinPcsCStages.getD_at _ _ _ hi, List.getElem_map])
        (by simp only [List.length_append, List.length_map]; omega) hQ64 (by omega)
        (fun i hi => by
          show ((t.ws ++ List.map UInt64.ofNat Q ++ ws1 ++ ws').getD _ 0).toNat < (t.s ++ F ++ s').length
          have hA := BinPcsCClimb.getD_append_at (t.ws ++ List.map UInt64.ofNat Q ++ ws1) ws' [] 0 i (by omega)
          simp only [List.append_nil, List.length_append, List.length_map] at hA
          rw [hA]
          have := (hfv i (by omega)).1
          simp only [List.length_append] at this ⊢
          omega)
        (fun i hi => by
          show (t.s ++ F ++ s').getD ((t.ws ++ List.map UInt64.ofNat Q ++ ws1 ++ ws').getD _ 0).toNat zero = _
          have hA := BinPcsCClimb.getD_append_at (t.ws ++ List.map UInt64.ofNat Q ++ ws1) ws' [] 0 i (by omega)
          simp only [List.append_nil, List.length_append, List.length_map] at hA
          rw [hA]
          refine (hfv i (by omega)).2.trans ?_
          unfold foldsOf fibersOf
          rw [hQ, hF, getD_zip_chunks (2 ^ k) (Nat.two_pow_pos k) (fun q f => foldFiber L.toArray fc q k step f) zero Q F
            hFl i hi])
        (by simp only [List.length_append, List.length_map]; omega)
        (by unfold foldsOf fibersOf; rw [hQ, hF]; exact hfl')
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append, List.length_map, List.length_singleton]; omega)]
      rw [← hok]
      simp only [hbase, hext, beq_self_eq_true, Bool.true_and, Bool.and_assoc]
    · simp only [Bool.not_eq_true] at hsh
      rw [if_neg (by rw [hsh]; decide), BinPcsCClimb.m_refuse]
      simp only [hsh, Bool.false_and, Bool.and_false]

end model

#assert_std_axioms stagesOk_nil stagesOk_cons length_fill getD_zip_chunks length_zip_chunks ws_split shr_succ_mul
  stagesC_model

end Dsig.Verifier.BinPcsCQuery
