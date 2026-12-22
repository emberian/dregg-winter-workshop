import PanZk.Zkvm.TransparentOpeningLaterChain
import PanZk.Zkvm.TransparentOpeningFcChain

/-! # The stages after `0` from the derivation

`opening_later`: for the book the emitter writes, in an accepted run over the real sponge, the
stages after `0` rebuild (`TransparentQueryModel.LaterOk`) and reach their roots (`MerkleLater`),
with `laterL s` the queries of stage `s` (stage `0`'s query list, then each stage's deduplicated
shifts of the stage before's) and `laterV s` its folds (stage `0`'s `fold0Tab`; a later stage's
fold table, or on the last stage the final codeword's cells at its queries).

Stage by stage: the entry calls stage `s`'s leaf chain on the count the chain before returned
(`TransparentOpeningClimb.opening_roots`, `StageCall`), its lanes put the queries in the stage's
query list, the leaves in the queue and the folds in the table
(`TransparentOpeningLaterChain.leaf_chain0`), so the chain returns `|laterL s|`, the stage sends
`|laterL s| 2^k - |laterL (s - 1)|` symbols, the table holds the folds of `fill`'s fibers, and the
climb chain makes `rootFromOpening` of the leaves the stage's inner root. -/

namespace PanZk.Zkvm.TransparentOpeningLater

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentOpening (openingBook openingPlan bindProg bindPairs stateWord rootWord claimWord)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentOpeningQuery (StageCall hv)
open PanZk.Zkvm.TransparentOpeningClimb (digW itemAt climbQ)
open PanZk.Zkvm.TransparentOpeningFold (chalArr)
open PanZk.Zkvm.TransparentOpeningSound (queryList arenaProof stageOpening digestW hdrWord coinsAt fold0Tab tabVal
  advVal pfcOf extW)
open PanZk.Zkvm.TransparentOpeningScan (Pn symsOf block chunks_append hashLeafExt_words ofNat_toNat64)
open PanZk.Zkvm.TransparentOpeningLaterChain (LaneOk addrWord fibPos leaf_chain0 shr_lt shifts_sorted dedupSorted_cons)
open PanZk.Zkvm.TransparentQueryModel (LaterOk MerkleLater stagesOf fibersOf foldsOf)
open Dsig.Spine.BinPcsVerify (E increasing rootFromOpening hashLeafExt chunks d0 foldFiber twBases wordVars totalFolds
  fill dedupSorted)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-! ## Stages, queries and folds -/

/-- **The queries of stage `s`**: stage `0`'s query list, then each stage's deduplicated shifts of
the stage before's queries by its fold. -/
def laterL (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) : Nat → List Nat
  | 0 => queryList r heap
  | s + 1 => dedupSorted ((laterL r heap s).map (· >>> r.folds.getD (s + 1) 0))

/-- **The folds of stage `s`** as the program's tables hold them: stage `0`'s `fold0Tab`; on the last
stage the final codeword's cells at its queries (the table at `pfcOf`), else the stage's fold table
(header word `7`), cell `j` for query `j`. -/
def laterV (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (s : Nat) : List E :=
  if s = 0 then fold0Tab r heap
  else if s + 1 = r.folds.length then (laterL r heap s).map (tabVal heap (pfcOf r heap))
  else (List.range (laterL r heap s).length).map (tabVal heap (hv heap (openingPlan r).arena s 7))

theorem fill_length : ∀ (ps : List Nat) (kn : List (Nat × E)) (sent : List E), (fill ps kn sent).length = ps.length
  | [], _, _ => rfl
  | p :: ps, kn, sent => by
    simp only [fill]
    split
    · split <;> simp [fill_length]
    · simp [fill_length]

theorem chunks_length {α : Type} (n : Nat) (hn : 0 < n) : ∀ (m : Nat) (xs : List α), xs.length = m * n →
    (chunks n xs).length = m
  | 0, xs, h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    rfl
  | m + 1, xs, h => by
    have hx : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
    rw [hx, chunks_append n hn _ _ (by simp [h]; rw [Nat.succ_mul]; omega), List.length_cons,
      chunks_length n hn m _ (by simp [h, Nat.succ_mul])]

theorem fibPos_length (k : Nat) (qs : List Nat) : (fibPos k qs).length = qs.length * 2 ^ k := by
  unfold fibPos
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [block, List.length_map, List.length_range, List.length_cons, Nat.succ_mul]
    omega

theorem flatMap_two_even {α β : Type} (f g : α → β) : ∀ (l : List α) (i : Nat) (hi : i < l.length),
    (l.flatMap fun a => [f a, g a])[2 * i]? = some (f l[i])
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => rfl
  | a :: l, i + 1, hi => by
    rw [List.flatMap_cons, show 2 * (i + 1) = 2 * i + 2 by omega, List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
    first
      | exact flatMap_two_even f g l i (by simpa using hi)
      | simpa using flatMap_two_even f g l i (by simpa using hi)

#assert_std_axioms fill_length chunks_length fibPos_length flatMap_two_even

/-- The opening's source for stage `s`'s leaf chain, `s ≥ 1`. -/
theorem openingBook_leaf (r : Row) (desc : List Nat) (o s : Nat) (hs : s < r.folds.length) (h1 : 1 ≤ s) :
    (openingBook r desc o).srcs[3 + 2 * s]? =
      some (leafSrc (o + 3 + 2 * s) s (twBases r.shape.d0 (r.shape.wordVars + 1))
        ((qpStages r (openingPlan r)).getD s default) (decide (s + 1 = (qpStages r (openingPlan r)).length)) {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  have hl : s < (qpStages r (openingPlan r)).zipIdx.length := by
    rw [List.length_zipIdx, TransparentOpeningEntry.qpStages_length]; exact hs
  rw [List.append_assoc, List.getElem?_append_right (by simp <;> omega), List.getElem?_append_left (by
    rw [TransparentOpeningEntry.flatMap_two_length]; simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, show 3 + 2 * s - (0 + 1 + 1 + 1) = 2 * s by omega]
  rw [flatMap_two_even _ _ _ s hl]
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, show s < (qpStages r (openingPlan r)).length by
    rw [TransparentOpeningEntry.qpStages_length]; exact hs, show s ≠ 0 by omega]

#assert_std_axioms openingBook_leaf

theorem foldl_add : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add l (a + x), List.sum_cons, Nat.add_assoc]

/-- Stage `s`'s fold, fold-round offset, height, challenge positions and root position. -/
theorem qpStages_getD (r : Row) (s : Nat) (hs : s < r.folds.length) :
    ((qpStages r (openingPlan r)).getD s default).k = r.folds.getD s 0 ∧
    ((qpStages r (openingPlan r)).getD s default).step = (r.folds.take s).sum ∧
    ((qpStages r (openingPlan r)).getD s default).h = r.shape.d0 - ((r.folds.take s).sum + r.folds.getD s 0) ∧
    ((qpStages r (openingPlan r)).getD s default).ab = ((List.range (r.folds.getD s 0)).map fun l =>
      ((chalWordPos (openingPlan r) "alpha_j").getD ((r.folds.take s).sum + l) 0,
        (chalWordPos (openingPlan r) "beta_j").getD ((r.folds.take s).sum + l) 0)) ∧
    (1 ≤ s → ((qpStages r (openingPlan r)).getD s default).rootPos =
      (openingPlan r).offsets.innerRoots.getD (s - 1) 0) := by
  have hsum : (r.folds.take s).foldl (· + ·) 0 = (r.folds.take s).sum := by
    rw [foldl_add, Nat.zero_add]
  simp only [qpStages, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs, Option.map_some,
    Option.getD_some, hsum]
  refine ⟨by trivial, by trivial, by trivial, by trivial, fun h1 => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp

#assert_std_axioms qpStages_getD

/-- Stage `s`'s opening in the arena's proof. -/
theorem arenaProof_opening (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (s : Nat) (hs : s < r.folds.length) :
    (arenaProof r heap).openings.getD s default = stageOpening r (heapStream heap 0#64)
      (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1.toNat ((qpStages r (openingPlan r)).getD s default).k s := by
  have hl : s < (qpStages r (openingPlan r)).length := by rw [TransparentOpeningEntry.qpStages_length]; exact hs
  simp [arenaProof, List.getD_eq_getElem?_getD, List.getElem?_zipIdx, hl, List.getElem?_eq_getElem hl]

#assert_std_axioms arenaProof_opening

/-! ## Stage by stage -/

/-- The cell of query `0` of stage `s`'s query list: the query list's `sCell` for stage `0`, else
header word `6`. -/
def cellP (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (s : Nat) : BitVec 64 :=
  if s = 0 then BitVec.ofNat 64 (openingPlan r).arena.sCell else hv heap (openingPlan r).arena s 6

/-- What stage `s`'s leaf chain leaves for the next: it returned `|laterL s|`, a nonempty, strictly
increasing list below `2 ^ h`, which its query list's cells hold. -/
def StageInv (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (Ks : Nat → BitVec 64) (s : Nat) : Prop :=
  (Ks s).toNat = (laterL r heap s).length ∧ 0 < (laterL r heap s).length ∧ (laterL r heap s).Pairwise (· < ·) ∧
    (∀ x ∈ laterL r heap s, x < 2 ^ ((qpStages r (openingPlan r)).getD s default).h) ∧
    ∀ j < (laterL r heap s).length, (heap (cellP r heap s + BitVec.ofNat 64 j)).1.toNat = (laterL r heap s).getD j 0

/-- **Stage `s` after `0` as `LaterOk` and `MerkleLater` take it**: no base symbols, the sent-symbol
count, the folds of the rebuilt fibers, and the opening of their leaves to inner root `s - 1`. -/
def StageOk (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (s : Nat) : Prop :=
  let pf := arenaProof r heap
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := ((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray
  let k := r.folds.getD s 0
  let step := (r.folds.take s).sum
  let fibers := fibersOf k (laterL r heap s) (laterL r heap (s - 1)) (laterV r heap (s - 1))
    (pf.openings.getD s default).ext
  (pf.openings.getD s default).base = [] ∧
    (pf.openings.getD s default).ext.length = (laterL r heap s).length * 2 ^ k - (laterL r heap (s - 1)).length ∧
    laterV r heap s = foldsOf tws fc k step (laterL r heap s) fibers ∧
    rootFromOpening (.turboShake r.target.digestBytes) s (d0 r - (step + k))
      (((laterL r heap s).zip (chunks (2 ^ k) fibers)).map
        fun (q, f) => (q, hashLeafExt (.turboShake r.target.digestBytes) s q f)) (pf.openings.getD s default).sibs =
        some (pf.roots.getD (s - 1) [])

theorem take_succ_sum (l : List Nat) (s : Nat) (hs : s < l.length) :
    (l.take (s + 1)).sum = (l.take s).sum + l.getD s 0 := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hs, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hs]
  simp

/-- **`LaterOk` and `MerkleLater` from every stage's `StageOk`.** -/
theorem later_of_stages (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (hok : ∀ s, 1 ≤ s → s < r.folds.length → StageOk r heap s) : ∀ (m s : Nat), s + m = r.folds.length → 1 ≤ s →
    LaterOk (twBases (d0 r) (wordVars r + 1)) (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray)
        (arenaProof r heap) (laterL r heap) (laterV r heap) (r.folds.drop s) s (r.folds.take s).sum ∧
      MerkleLater (.turboShake r.target.digestBytes) (arenaProof r heap) (r.folds.drop s) s (d0 r - (r.folds.take s).sum)
        (stagesOf (arenaProof r heap) (laterL r heap) (laterV r heap) (r.folds.drop s) s)
  | 0, s, hm, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨trivial, by simp [stagesOf, MerkleLater]⟩
  | m + 1, s, hm, h1 => by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hlt : t + 1 < r.folds.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    obtain ⟨hb, he, hV, hroot⟩ := hok (t + 1) h1 hlt
    have ih := later_of_stages r heap hok m (t + 1 + 1) (by omega) (by omega)
    rw [take_succ_sum _ _ hlt] at ih
    have hk : r.folds[t + 1] = r.folds.getD (t + 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hk]
    refine ⟨⟨rfl, hb, he, hV, ih.1⟩, ?_⟩
    simp only [stagesOf, MerkleLater]
    refine ⟨?_, by rw [Nat.sub_sub]; exact ih.2⟩
    rw [Nat.sub_sub]
    exact hroot

#assert_std_axioms take_succ_sum later_of_stages

theorem sum_take_le (l : List Nat) (s : Nat) : (l.take s).sum ≤ l.sum := by
  conv => rhs; rw [← List.take_append_drop s l]
  rw [List.sum_append]; omega

#assert_std_axioms sum_take_le

/-- **The stages after `0` from the derivation.** For the book the emitter writes, in an accepted run
over the real sponge, from any sponge state whose lanes are the arena's state words: with the
queries `laterL` and folds `laterV`, the stages after `0` rebuild (`LaterOk`) and reach their inner
roots (`MerkleLater`), and the last stage's folds are the final codeword's values at its queries
(`TransparentOpeningFcChain.obligations_fc`: the last stage's queries are below
`2 ^ (finalVars + logInvRate)`, its height). Hypotheses as
`TransparentOpeningStage0.opening_stage0`'s. -/
theorem opening_later (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) (r : Row) (desc : List Nat)
    (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec = heapStream heap 0#64 (stateWord r + j)) :
    TransparentOpeningSound.StagesLater r heap (laterL r heap) (laterV r heap) := by
  obtain ⟨hne, hsum, hk, hh, hnq, hnqq, -, -, -⟩ := TransparentOpeningQuery.queryChecked_facts _ _
    (TransparentOpeningQuery.opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  obtain ⟨k0, ks', hks'⟩ := List.exists_cons_of_ne_nil hne
  have hf0 : r.folds.headD 0 = k0 := by rw [hks']; rfl
  have hlen1 : (qpStages r (openingPlan r)).length = r.folds.length := TransparentOpeningEntry.qpStages_length _ _
  have hhs : ∀ s < r.folds.length, 1 ≤ ((qpStages r (openingPlan r)).getD s default).h ∧
      ((qpStages r (openingPlan r)).getD s default).h ≤ 56 := fun s hs => by
    apply hh
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen1]; exact hs)]
    exact List.getElem_mem _
  obtain ⟨Ks, hK0, hst⟩ := TransparentOpeningClimb.opening_roots steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, hsh, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have hinner : (openingPlan r).offsets.innerRoots.length = r.folds.length - 1 := by
    simp only [TransparentOpening.shapeChecked, Bool.and_eq_true, beq_iff_eq] at hsh
    exact hsh.1.2
  -- stage 0's queries
  have hq := TransparentOpeningQuery.obligations_queries steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  have hcoins := TransparentOpeningEntry.obligations_coins steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus ks hks
  obtain ⟨t', ht'⟩ := TransparentOpeningStage0.coinsBound_qIdx _ r (arenaProof r heap) (TransparentOpeningSound.resumed ks)
  have hqlt : ∀ q ∈ queryList r heap, q < 2 ^ (d0 r - k0) := fun q hq' => by
    rw [hq, SemVmTranscript.dedupSorted_mem, List.mem_mergeSort, ← hcoins, ht', hf0] at hq'
    exact TransparentOpeningStage0.sampleQueries_lt _ _ _ q hq'
  have hinc0 : (queryList r heap).Pairwise (· < ·) := by
    rw [hq]
    apply SemVmTranscript.dedupSorted_lt
    exact (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) _).imp
      fun h => by simpa using h
  have hqne : queryList r heap ≠ [] := by
    have hm : (heapStream heap 0#64 ((openingPlan r).arena.qW + 0)).toNat ∈ (coinsAt r (heapStream heap 0#64)).qIdx := by
      simp only [coinsAt, TransparentOpening.mkCoins]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
    rw [← List.mem_mergeSort (le := fun a b => decide (a ≤ b)), ← SemVmTranscript.dedupSorted_mem, ← hq] at hm
    exact List.ne_nil_of_mem hm
  clear hq hcoins ht'
  -- every stage
  have hstages : ∀ s, s < r.folds.length → StageInv r heap Ks s ∧ (1 ≤ s → StageOk r heap s) := by
    intro s
    induction s with
    | zero =>
      intro hs0
      refine ⟨⟨?_, ?_, hinc0, ?_, fun j hj => ?_⟩, fun h => absurd h (by omega)⟩
      · rw [hK0]; simp [laterL, queryList]
      · simpa [laterL] using List.length_pos_iff.mpr hqne
      · intro x hx
        rw [(qpStages_getD r 0 hs0).2.2.1]
        have := hqlt x hx
        simpa [hf0, hks', d0] using this
      · simp only [laterL, cellP, ↓reduceIte, queryList, List.length_map, List.length_range] at hj ⊢
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
          ← BitVec.ofNat_add]
    | succ t ih =>
      intro hs
      obtain ⟨⟨iK, ipos, iinc, ilt, icell⟩, -⟩ := ih (by omega)
      obtain ⟨st, hstd⟩ : ∃ st, st = (qpStages r (openingPlan r)).getD (t + 1) default := ⟨_, rfl⟩
      obtain ⟨hstk, hststep, hsth, hstab, hstroot⟩ := qpStages_getD r (t + 1) hs
      obtain ⟨-, -, hth, -, -⟩ := qpStages_getD r t (by omega)
      rw [← hstd] at hstk hststep hsth hstab hstroot
      have hstepS := take_succ_sum r.folds t (by omega)
      have hH1 := hhs (t + 1) hs
      have hH0 := hhs t (by omega)
      rw [← hstd] at hH1
      have hhk : st.h + st.k = ((qpStages r (openingPlan r)).getD t default).h := by
        have h1 := hH1.1
        rw [hsth, hstepS] at h1
        rw [hsth, hstk, hth, hstepS]; omega
      have hab : st.ab.length = st.k := by rw [hstab, hstk]; simp
      have hstdw : st.dw = SemVmTranscript.digestWords r := by
        rw [hstd]
        exact TransparentOpeningClimb.qpStages_getD_dw r _ _ (by rw [TransparentOpeningEntry.qpStages_length]; exact hs)
      -- the leaf chain's call
      obtain ⟨-, hcr, -⟩ := (hst (t + 1) hs).1
      obtain ⟨f, fuel, hrec⟩ := hcr (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      have hpP : (if t + 1 = 1 then BitVec.ofNat 64 (openingPlan r).arena.sCell else hv heap (openingPlan r).arena t 6) =
          cellP r heap t := by
        unfold cellP
        by_cases h0 : t = 0
        · simp [h0]
        · simp [h0]
      rw [hpP] at hrec
      -- its source
      have e := openingBook_leaf r desc (4 + nRegions steps) (t + 1) hs (by omega)
      rw [List.getElem?_eq_some_iff] at e
      obtain ⟨hlt3, e⟩ := e
      rw [← hstd] at e
      have hsrc : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
          BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * (t + 1)) →
          src = leafSrc (4 + nRegions steps + 3 + 2 * (t + 1)) (t + 1) (twBases r.shape.d0 (r.shape.wordVars + 1)) st
            (decide (t + 1 + 1 = (qpStages r (openingPlan r)).length)) {} := fun src hs' hid => by
        have := hb (3 + 2 * (t + 1)) (by rw [hop]; exact hlt3) src hs'
          (by rw [show 4 + nRegions steps + (3 + 2 * (t + 1)) = 4 + nRegions steps + 3 + 2 * (t + 1) by omega]; exact hid)
        rw [this]
        simp only [hop]
        rw [e]
      -- the sent symbols
      have hop1 := arenaProof_opening r heap (t + 1) hs
      rw [← hstd] at hop1
      generalize hext : ((arenaProof r heap).openings.getD (t + 1) default).ext = ext
      have hexte : ext = (List.range (hv heap (openingPlan r).arena (t + 1) 1).toNat).map fun i =>
          extW (heapStream heap 0#64) ((2 * (hv heap (openingPlan r).arena (t + 1) 4).toNat + 5 * i) % 2 ^ 64) := by
        rw [← hext, hop1]; simp [stageOpening, hdrWord, hv]
      have hextl : ext.length = (hv heap (openingPlan r).arena (t + 1) 1).toNat := by rw [hexte]; simp
      have hextv : ∀ e < ext.length, ext.getD e Dsig.Piop.CommRingOps.zero = extW (heapStream heap 0#64)
          ((((PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (hv heap (openingPlan r).arena (t + 1) 4)).toNat + 5 * e) %
            2 ^ 64) := fun e he => by
        rw [hextl] at he
        rw [hexte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he, Option.map_some,
          Option.getD_some]
        congr 1
        simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, show (1 : UInt8).toNat = 1 from rfl,
          show ¬ (1 ≥ 64) by omega, ↓reduceIte, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
        omega
      -- the previous stage's queries and folds
      have hVt : laterV r heap t = (List.range (Ks t).toNat).map (tabVal heap (hv heap (openingPlan r).arena t 7)) := by
        unfold laterV
        by_cases h0 : t = 0
        · subst h0
          have hn1 : r.folds.length ≠ 1 := by omega
          simp only [↓reduceIte, fold0Tab, hn1, hK0]
          have hpf : BitVec.ofNat 64 (hdrWord r (heapStream heap 0#64) 0 7) = hv heap (openingPlan r).arena 0 7 := by
            unfold hdrWord hv; simp
          rw [hpf]
        · simp only [h0, ↓reduceIte, show ¬ (t + 1 = r.folds.length) by omega, iK]
      have hcell : ∀ i < (Ks t).toNat, Pn heap (cellP r heap t) i = (laterL r heap t).getD i 0 := fun i hi =>
        icell i (by omega)
      have hltp : ∀ x ∈ laterL r heap t, x < 2 ^ (st.h + st.k) := fun x hx => by rw [hhk]; exact ilt x hx
      have hc := leaf_chain0 (book steps calls op) heap (4 + nRegions steps + 3 + 2 * (t + 1)) (t + 1)
        (twBases r.shape.d0 (r.shape.wordVars + 1)) st (decide (t + 1 + 1 = (qpStages r (openingPlan r)).length))
        hab (by omega) (by rw [hstdw]; exact (SemVmTranscript.digestWords_le r).2) hsrc (Ks t) (cellP r heap t) (hv heap (openingPlan r).arena t 7)
        (hv heap (openingPlan r).arena (t + 1) 6) (hv heap (openingPlan r).arena (t + 1) 4)
        (hv heap (openingPlan r).arena (t + 1) 5) (hv heap (openingPlan r).arena (t + 1) 1) _ ext hextv hextl
        (laterL r heap t) iK.symm hcell iinc hltp (by omega) f (Ks (t + 1)) fuel hrec
      have hL1 : dedupSorted ((laterL r heap t).map (· >>> st.k)) = laterL r heap (t + 1) := by
        rw [hstk]; rfl
      rw [hL1] at hc
      obtain ⟨c1, c2, c4⟩ := hc
      have hLdef : laterL r heap (t + 1) = dedupSorted ((laterL r heap t).map (· >>> st.k)) := hL1.symm
      have hLne : 0 < (laterL r heap (t + 1)).length := by
        obtain ⟨a, rest, hLt⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos ipos)
        rw [hLdef, hLt, List.map_cons]
        obtain ⟨u, hu⟩ := dedupSorted_cons (a >>> st.k) (rest.map (· >>> st.k))
        rw [hu]; simp
      have hFlen : (fill (fibPos st.k (laterL r heap (t + 1))) ((laterL r heap t).zip ((List.range (Ks t).toNat).map
          (tabVal heap (hv heap (openingPlan r).arena t 7)))) ext).length = (laterL r heap (t + 1)).length * 2 ^ st.k := by
        rw [fill_length, fibPos_length]
      generalize hF : fill (fibPos st.k (laterL r heap (t + 1))) ((laterL r heap t).zip ((List.range (Ks t).toNat).map
          (tabVal heap (hv heap (openingPlan r).arena t 7)))) ext = F at hFlen c4
      have hchl : (chunks (2 ^ st.k) F).length = (laterL r heap (t + 1)).length :=
        chunks_length _ (Nat.two_pow_pos _) _ _ hFlen
      have hLlt : ∀ x ∈ laterL r heap (t + 1), x < 2 ^ st.h := fun x hx => by
        rw [hLdef] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((SemVmTranscript.dedupSorted_mem _ _).mp hx)
        exact shr_lt _ _ _ (hltp y hy)
      have hgetD : ∀ {α : Type} (l : List α) (d : α) (i : Nat) (hi : i < l.length), l.getD i d = l[i] := fun l d i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      refine ⟨⟨c1, hLne, ?_, ?_, fun j hj => ?_⟩, fun _ => ?_⟩
      · rw [hLdef]; exact SemVmTranscript.dedupSorted_lt _ (shifts_sorted _ _ iinc)
      · rw [← hstd]; exact hLlt
      · have := (c4 j hj).1
        unfold cellP
        simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
        exact this
      -- the stage as `LaterOk` and `MerkleLater` take it
      unfold StageOk
      dsimp only
      rw [hext, ← hstk, Nat.add_sub_cancel]
      have hfib : fibersOf st.k (laterL r heap (t + 1)) (laterL r heap t) (laterV r heap t) ext = F := by
        rw [hVt, ← hF]; rfl
      rw [hfib]
      refine ⟨by rw [hop1]; simp [stageOpening], by rw [hextl]; omega, ?_, ?_⟩
      · -- the folds
        have hff : ∀ (q : Nat) (Y : List E), foldFiber (twBases r.shape.d0 (r.shape.wordVars + 1))
            (chalArr (heapStream heap 0#64) st) q st.k st.step Y = foldFiber (twBases (d0 r) (wordVars r + 1))
              (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray) q st.k (r.folds.take (t + 1)).sum Y := by
          intro q Y
          rw [← hststep]
          refine TransparentOpeningFold.foldFiber_congr _ _ _ _ _ _ _ fun l hl => ?_
          have hl' : l < r.folds.getD (t + 1) 0 := by rw [← hstk]; exact hl
          have hb2 : (r.folds.take (t + 1)).sum + l < r.folds.sum := by
            have := sum_take_le r.folds (t + 2)
            rw [take_succ_sum _ _ (by omega)] at this
            omega
          rw [TransparentOpeningFold.chalArr_getD _ st l hl, hststep,
            TransparentOpeningStage0.foldCoins_getD r _ hsum _ hb2, hstab]
          have hl'' : l < r.folds[t + 1]?.getD 0 := by simpa [List.getD_eq_getElem?_getD] using hl'
          simp [hl'']
        have hlast : ∀ i < (laterL r heap (t + 1)).length, (laterV r heap (t + 1))[i]? =
            some (tabVal heap (if t + 1 + 1 = (qpStages r (openingPlan r)).length then
              (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2
              else hv heap (openingPlan r).arena (t + 1) 7)
              (if decide (t + 1 + 1 = (qpStages r (openingPlan r)).length) = true then
                (laterL r heap (t + 1)).getD i 0 else i)) := by
          intro i hi
          unfold laterV
          rw [hlen1]
          by_cases hl : t + 1 + 1 = r.folds.length
          · simp [hl, pfcOf, hgetD _ _ _ hi, hi]
          · simp [hl, hi]
        have hVlen : (laterV r heap (t + 1)).length = (laterL r heap (t + 1)).length := by
          unfold laterV
          by_cases hl : t + 1 + 1 = r.folds.length <;> simp [hl]
        unfold foldsOf
        apply List.ext_getElem (by simp [hVlen, hchl])
        intro i h1 h2
        have hi : i < (laterL r heap (t + 1)).length := by rw [← hVlen]; exact h1
        have hv := hlast i hi
        rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hv
        rw [hv, (c4 i hi).2.2.2, hff]
        simp only [List.getElem_map, List.getElem_zip]
        rw [hgetD _ _ _ hi, hgetD _ _ _ (by rw [hchl]; exact hi)]
      · -- the leaves to the inner root
        obtain ⟨-, hroot⟩ := hst (t + 1) hs
        rw [← hstd] at hroot
        have hd : d0 r - ((r.folds.take (t + 1)).sum + st.k) = st.h := by rw [hsth, hstk]; rfl
        have hsibs : ((arenaProof r heap).openings.getD (t + 1) default).sibs =
            (List.range (hv heap (openingPlan r).arena (t + 1) 2).toNat).map fun i =>
              digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64)
                (2 * ((hv heap (openingPlan r).arena (t + 1) 3).toNat + 3 * i)) := by
          rw [hop1]; simp [stageOpening, hdrWord, hv]
        have hroots : (arenaProof r heap).roots.getD t [] =
            digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64) st.rootPos := by
          rw [hstroot (by omega), Nat.add_sub_cancel]
          have ht : t < (openingPlan r).offsets.innerRoots.length := by omega
          simp [arenaProof, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
        rw [hd, hsibs, hroots]
        have h56 : 2 ^ st.h ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hH1.2
        refine hroot _ ?_ ?_ ?_ ?_
        · unfold climbQ
          rw [c1, Nat.sub_zero]
          apply List.ext_getElem (by simp [hchl])
          intro j h1 h2
          have hj : j < (laterL r heap (t + 1)).length := by simpa using h1
          obtain ⟨-, hq2, ⟨ws, hwl, hY, hd'⟩, -⟩ := c4 j hj
          have hqj := hLlt _ (List.getElem_mem hj)
          simp only [List.getElem_map, List.getElem_range, List.getElem_zip, Nat.zero_add]
          unfold itemAt
          refine Prod.ext ?_ ?_
          · rw [hq2, hgetD _ _ _ hj]
          · simp only
            rw [hstdw] at hd'
            rw [hd', ← hgetD _ [] _ (by rw [hchl]; exact hj), hY]
            have hq64 : (BitVec.ofNat 64 (laterL r heap (t + 1))[j]).toNat = (laterL r heap (t + 1))[j] := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have := hashLeafExt_words st.dw (by rw [hstdw]; have := SemVmTranscript.digestWords_le r; omega)
              (t + 1) (2 ^ st.k) ws (BitVec.ofNat 64 (laterL r heap (t + 1))[j]) hwl
              (by rw [hq64]; omega)
            rw [hq64, hstdw, SemVmTranscript.digestWords_bytes r] at this
            rw [this, hgetD _ _ _ hj]
            rfl
        · intro h
          have := congrArg List.length h
          rw [List.length_map, List.length_zip, hchl, Nat.min_self, List.length_nil] at this
          omega
        · rw [List.map_map]
          have : ((fun x : Item => x.1) ∘ fun x : Nat × List E =>
              (x.1, hashLeafExt (.turboShake r.target.digestBytes) (t + 1) x.1 x.2)) = Prod.fst := funext fun _ => rfl
          rw [this, List.map_fst_zip (by omega)]
          rw [Dsig.Spine.BinPcsPaths.increasing_iff, hLdef]
          exact SemVmTranscript.dedupSorted_lt _ (shifts_sorted _ _ iinc)
        · intro x hx
          obtain ⟨⟨q, Y⟩, hm, rfl⟩ := List.mem_map.mp hx
          exact hLlt q (List.of_mem_zip hm).1
  have hok : ∀ s, 1 ≤ s → s < r.folds.length → StageOk r heap s := fun s h1 h2 => (hstages s h2).2 h1
  have hlm := later_of_stages r heap hok (r.folds.length - 1) 1 (by rw [hks']; simp; omega) (Nat.le_refl _)
  have hhd : r.folds.head?.toList.sum = r.folds.headD 0 := by rw [hks']; simp
  rw [List.drop_one, List.take_one, hhd] at hlm
  refine ⟨hlm.1, hlm.2, ?_⟩
  -- the last stage on the final codeword
  have hfc := TransparentOpeningFcChain.obligations_fc steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg
    hsel hstatus
  have hm : r.folds.tail.length + 1 = r.folds.length := by rw [hks']; simp
  obtain ⟨⟨-, -, -, hmlt, -⟩, -⟩ := hstages r.folds.tail.length (by omega)
  have hVm : laterV r heap r.folds.tail.length = (laterL r heap r.folds.tail.length).map (tabVal heap (pfcOf r heap)) := by
    unfold laterV
    by_cases h0 : r.folds.tail.length = 0
    · rw [h0]
      have h1 : r.folds.length = 1 := by omega
      simp [fold0Tab, h1, laterL]
    · rw [ite_eq_right h0, ite_eq_left hm]
  have hhm : ((qpStages r (openingPlan r)).getD r.folds.tail.length default).h = r.finalVars + r.logInvRate := by
    rw [(qpStages_getD r _ (by omega)).2.2.1]
    have hall : (r.folds.take r.folds.tail.length).sum + r.folds.getD r.folds.tail.length 0 = r.folds.sum := by
      rw [← take_succ_sum _ _ (by omega), hm, List.take_length]
    rw [hall, hsum]
    have hk0 : 1 ≤ k0 := (hk k0 (by rw [hks']; exact List.mem_cons_self)).1
    have hge : k0 ≤ r.folds.sum := by rw [hks']; simp
    have e1 : r.shape.d0 = r.shape.wordVars + r.logInvRate := rfl
    have e2 : totalFolds r = r.shape.wordVars - r.finalVars := rfl
    rw [hsum, e2] at hge
    rw [e1, e2]
    omega
  rw [hVm]
  have hz : ∀ (L : List Nat) (g : Nat → E), L.zip (L.map g) = L.map fun q => (q, g q) := fun L g => by
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]
  rw [hz, List.all_map, List.all_eq_true]
  intro q hq
  have hq' := hmlt q hq
  rw [hhm] at hq'
  simp only [Function.comp_apply]
  unfold tabVal
  rw [hfc q hq']
  exact beq_self_eq_true _

#assert_std_axioms opening_later

end PanZk.Zkvm.TransparentOpeningLater
