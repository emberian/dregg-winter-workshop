import PanZk.Zkvm.TransparentOpeningLeaf0
import PanZk.Zkvm.TransparentOpeningClimb

/-! # Stage `0` from the derivation: its folds and its opening to the root

`opening_stage0`: for the book the emitter writes, in an accepted run over the real sponge, the
opening's stage `0` opens the leaves `(q, hashLeafGf (.turboShake r.target.digestBytes) 0 q f)` of its queries `q` (the query list's
cells) and base fibers `f` (`arenaProof`'s base symbols in chunks of `2 ^ f0`) to the root
(`StagesOk`'s second conjunct), and its fold table (`fold0Tab`: the stage's table, or the final
codeword's cells at the queries when it is the only stage) holds `foldFiber` of each base fiber on
the arena's fold coins (`StagesOk`'s first conjunct). Stage `0`'s leaf chain (`leaf0_chain`) puts
each query's leaf in the queue and checks each fiber's fold against the table; its queries are
increasing and nonempty (`obligations_queries`: the sorted, deduplicated sampled indices) and below
`2 ^ h` (the coins draw them below `2 ^ (d0 - f0)`, `obligations_coins`), so the climb chain makes
`rootFromOpening` of them the root (`TransparentOpeningClimb.opening_roots`), and the challenges the
leaf lanes read are the arena's fold coins (`foldCoins_getD`). -/

namespace PanZk.Zkvm.TransparentOpeningStage0

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.TransparentOpening (openingBook openingPlan bindProg bindPairs stateWord rootWord claimWord)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentOpeningQuery (StageCall hv)
open PanZk.Zkvm.TransparentOpeningClimb (digW digW_congr itemAt climbQ shl2_ofNat le64_wordBytes wordsBytes_flatMap)
open PanZk.Zkvm.TransparentOpeningLeaf0 (ItemOk fibWords leaf0_chain)
open PanZk.Zkvm.TransparentOpeningSponge (stAfter sponge_words)
open PanZk.Zkvm.TransparentOpeningSound (queryList arenaProof stageOpening digestW hdrWord coinsAt fold0Tab tabVal
  advVal pfcOf)
open Dsig.Spine.BinPcsVerify (increasing rootFromOpening hashLeafGf chunks d0 gfBytes leafAddr le64 Bytes foldFiber
  twBases wordVars totalFolds)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-! ## Pieces -/

/-- `n` consecutive pieces of a list of `K n` values. -/
theorem chunks_range {α : Type} (n : Nat) (hn : 0 < n) (g : Nat → α) : ∀ (K fuel : Nat), K * n ≤ fuel →
    chunks.go n fuel ((List.range (K * n)).map g) = (List.range K).map fun j => (List.range n).map fun i => g (j * n + i)
  | 0, fuel, _ => by cases fuel <;> simp [chunks.go]
  | K + 1, fuel, h => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by rw [Nat.succ_mul] at h; omega⟩
    have hr : (List.range ((K + 1) * n)).map g =
        (List.range n).map g ++ (List.range (K * n)).map fun i => g (n + i) := by
      rw [show (K + 1) * n = n + K * n by rw [Nat.succ_mul]; omega, List.range_add, List.map_append, List.map_map]
      rfl
    have hne : (List.range ((K + 1) * n)).map g ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; rw [Nat.succ_mul]; omega
    have ht : ((List.range n).map g ++ (List.range (K * n)).map fun i => g (n + i)).take n = (List.range n).map g := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hd : ((List.range n).map g ++ (List.range (K * n)).map fun i => g (n + i)).drop n =
        (List.range (K * n)).map fun i => g (n + i) := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]
    show List.take n (x :: xs) :: chunks.go n f (List.drop n (x :: xs)) = _
    rw [← hx, hr, ht, hd, chunks_range n hn (fun i => g (n + i)) K f (by rw [Nat.succ_mul] at h; omega),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.zero_mul, Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_mul]
    apply List.map_congr_left
    intro i _
    congr 1
    omega

theorem chunks_range' {α : Type} (n K : Nat) (hn : 0 < n) (g : Nat → α) :
    chunks n ((List.range (K * n)).map g) = (List.range K).map fun j => (List.range n).map fun i => g (j * n + i) :=
  chunks_range n hn g K _ (by simp)

/-- **A leaf digest on words**, at every digest width of `dw ≤ 17` words. `hashLeafGf 0 q` of the
fiber whose symbols are the words `ws` is the first `dw` lanes of the program's sponge over `ws` and
`q` under `0x1A`. -/
theorem hashLeafGf_words (dw : Nat) (hdw : dw ≤ 17) (ws : List (BitVec 64)) (qw : BitVec 64) :
    hashLeafGf (.turboShake (8 * dw)) 0 qw.toNat (ws.map fun w => Dsig.BinField.GF2_64.ofNat w.toNat) =
      digW dw (stAfter (ws ++ [qw]) 0x1A ((ws ++ [qw]).length / 17 + 1) ((ws ++ [qw]).length / 17 + 1)) := by
  rw [← sponge_words dw hdw]
  rw [Dsig.Spine.BinPcsVerify.hashLeafGf_turboShake]
  have hsp : (Dsig.Emit.Duplex.Permutation.keccak).sponge = Dsig.Emit.turboShake256List := rfl
  rw [hsp]
  congr 1
  rw [wordsBytes_flatMap, List.map_append, List.flatMap_append, List.flatMap_map, List.map_singleton,
    List.flatMap_singleton]
  congr 1
  · rw [List.flatMap_map]
    apply TransparentOpeningSound.flatMap_congr
    intro w _
    rw [← le64_wordBytes]
    simp [gfBytes, Dsig.BinField.GF2_64.ofNat, Nat.mod_eq_of_lt w.isLt]
  · rw [← le64_wordBytes]
    simp [leafAddr]

#assert_std_axioms chunks_range chunks_range' hashLeafGf_words

/-- A fiber's cells as the leaf lane reads them (`fibWords`, from the cell `P + (j << (k - 1))`) are
the `2 ^ k` heap words from word `2 P + j 2 ^ k`. -/
theorem fibWords_eq (H : BitVec 64 → BitVec 64 × BitVec 64) (P : BitVec 64) (j k : Nat) (hj : j < 2 ^ 64)
    (hk1 : 1 ≤ k) (hk : k ≤ 56) :
    fibWords H (P + (PanZk.Zkvm.WordCompile.ShiftOp.sll (k - 1).toUInt8).eval (BitVec.ofNat 64 j)) k =
      (List.range (2 ^ k)).map fun i => heapStream H 0#64 (2 * P.toNat + (j * 2 ^ k + i)) := by
  have hk2 : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← Nat.pow_succ']; congr 1; omega
  unfold fibWords
  rw [hk2]
  apply List.map_congr_left
  intro i _
  have hsh : (PanZk.Zkvm.WordCompile.ShiftOp.sll (k - 1).toUInt8).eval (BitVec.ofNat 64 j) =
      BitVec.ofNat 64 j <<< (k - 1) := by
    have hu : (k - 1).toUInt8.toNat = k - 1 := by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, hu, show ¬ (k - 1 ≥ 64) by omega, ↓reduceIte]
  rw [hsh, show cellWord H (P + BitVec.ofNat 64 j <<< (k - 1)) i =
    cellWord H (BitVec.ofNat 64 (P + BitVec.ofNat 64 j <<< (k - 1)).toNat) i by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], SemVmTranscript.cellWord_ofNat]
  unfold heapStream
  have hp : (2 * (P + BitVec.ofNat 64 j <<< (k - 1)).toNat + i) % 2 = (2 * P.toNat + (j * 2 ^ k + i)) % 2 := by
    rw [← hk2, show j * (2 * 2 ^ (k - 1)) = 2 * (j * 2 ^ (k - 1)) by rw [Nat.mul_left_comm]]; omega
  have hc : BitVec.ofNat 64 ((2 * (P + BitVec.ofNat 64 j <<< (k - 1)).toNat + i) / 2) =
      BitVec.ofNat 64 ((2 * P.toNat + (j * 2 ^ k + i)) / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hj]
    rw [← hk2, show j * (2 * 2 ^ (k - 1)) = 2 * (j * 2 ^ (k - 1)) by rw [Nat.mul_left_comm]]
    generalize j * 2 ^ (k - 1) = B
    generalize P.toNat = A
    omega
  simp only [hp, hc]

theorem sampleQueries_lt [Dsig.Emit.Duplex.Permutation] (bits : Nat) : ∀ (n : Nat) (t : Dsig.Spine.BinPcsVerify.Transcript),
    ∀ x ∈ (Dsig.Spine.BinPcsVerify.sampleQueries bits n t).1, x < 2 ^ bits
  | 0, _, x, hx => by simp [Dsig.Spine.BinPcsVerify.sampleQueries] at hx
  | n + 1, t, x, hx => by
    simp only [Dsig.Spine.BinPcsVerify.sampleQueries, List.mem_cons] at hx
    rcases hx with rfl | hx
    · unfold Dsig.Spine.BinPcsVerify.Transcript.challengeIndex
      by_cases hb : bits = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact sampleQueries_lt bits n _ x hx

theorem coinsBound_qIdx [Dsig.Emit.Duplex.Permutation] (ms : Dsig.Spine.BinPcsVerify.MerkleSuite) (r : Row)
    (pf : Dsig.Spine.BinPcsVerify.Proof) (t : Dsig.Spine.BinPcsVerify.Transcript) :
    ∃ t', (Dsig.Spine.BinPcsVerify.coinsBound ms r pf t).qIdx =
      (Dsig.Spine.BinPcsVerify.sampleQueries (d0 r - r.folds.headD 0) r.queries t').1 := ⟨_, rfl⟩

theorem flatMap_two_zero {α β : Type} (f g : α → β) (a : α) (l : List α) :
    ((a :: l).flatMap fun x => [f x, g x])[0]? = some (f a) := rfl

/-- The opening's source after the entry, transcript chain and query list is stage `0`'s leaf
chain. -/
theorem openingBook_leaf0 (r : Row) (desc : List Nat) (o : Nat) (hs : 0 < r.folds.length) :
    (openingBook r desc o).srcs[3]? = some (leaf0Src (openingPlan r).arena
      (Dsig.Spine.BinPcsVerify.twBases r.shape.d0 (r.shape.wordVars + 1))
      ((qpStages r (openingPlan r)).getD 0 default) (decide ((qpStages r (openingPlan r)).length = 1)) {} o) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  have hl : 0 < (qpStages r (openingPlan r)).zipIdx.length := by
    rw [List.length_zipIdx, TransparentOpeningEntry.qpStages_length]; exact hs
  obtain ⟨st, sts, hst⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [TransparentOpeningEntry.qpStages_length]; exact hs : 0 < (qpStages r (openingPlan r)).length))
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by
    rw [TransparentOpeningEntry.flatMap_two_length]; simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil, Nat.sub_self]
  rw [hst, List.zipIdx_cons, flatMap_two_zero]
  simp

#assert_std_axioms fibWords_eq sampleQueries_lt coinsBound_qIdx openingBook_leaf0

theorem openingPlan_isBound (r : Row) : (openingPlan r).isBound = true := rfl

theorem shl1_add (x : BitVec 64) : (x <<< 1) + x = BitVec.ofNat 64 (3 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
  omega

/-- The fold rounds the arena holds (`coinsAt`'s first `totalFolds` pairs) are the field values at
the fold challenges' positions. -/
theorem foldCoins_getD (r : Row) (W : Nat → BitVec 64) (hsum : r.folds.sum = Dsig.Spine.BinPcsVerify.totalFolds r)
    (j : Nat) (hj : j < r.folds.sum) :
    (((coinsAt r W).rs.take (Dsig.Spine.BinPcsVerify.totalFolds r)).toArray).getD j
        (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) =
      (TransparentOpeningSound.extW W ((chalWordPos (openingPlan r) "alpha_j").getD j 0),
        TransparentOpeningSound.extW W ((chalWordPos (openingPlan r) "beta_j").getD j 0)) := by
  have hrs : (coinsAt r W).rs = (List.range r.folds.sum).map (fun j =>
        (TransparentOpening.extN (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
          (10 + 10 * j),
        TransparentOpening.extN (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
          (15 + 10 * j))) ++
      (List.range r.finalVars).map (fun j =>
        (TransparentOpening.extN (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
          (10 + 10 * r.folds.sum + 5 * j), Dsig.Piop.CommRingOps.zero)) := rfl
  have e : (((coinsAt r W).rs.take (Dsig.Spine.BinPcsVerify.totalFolds r)).toArray).getD j
      (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) =
      (coinsAt r W).rs.getD j (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD]
  rw [e, hrs, SpTri.getD_append_lt _ _ _ _ (by simpa using hj),
    PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ hj]
  exact Prod.ext (TransparentOpeningField.extN_of _ _ _ _ fun m hm => (TransparentOpeningField.coinPos_fold r (openingPlan r) j m hj hm).1)
    (TransparentOpeningField.extN_of _ _ _ _ fun m hm => by
      have := (TransparentOpeningField.coinPos_fold r (openingPlan r) j m hj hm).2
      rw [show 10 + 10 * j + (5 + m) = 15 + 10 * j + m by omega] at this
      exact this)

#assert_std_axioms shl1_add foldCoins_getD

/-- **Stage `0` from the derivation.** For the book the emitter writes, in an accepted run over the
real sponge, from any sponge state whose lanes are the arena's state words (as
`TransparentOpeningEntry.obligations_coins` takes it): stage `0`'s fold table (`fold0Tab`) holds the
folds of the base fibers (`arenaProof`'s, in chunks of `2 ^ f0`) at its queries (the query list) on
the arena's fold coins, and stage `0` opens the leaves of the queries and base fibers to the root at
`rootWord r`. These are `StagesOk`'s first two conjuncts with `L 0 = queryList r heap` and
`V 0 = fold0Tab r heap`. Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem opening_stage0 (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) (r : Row) (desc : List Nat)
    (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec = heapStream heap 0#64 (stateWord r + j)) :
    fold0Tab r heap = ((queryList r heap).zip (chunks (2 ^ r.folds.headD 0)
      ((arenaProof r heap).openings.headD default).base)).map (fun (q, f) =>
        foldFiber (twBases (d0 r) (wordVars r + 1)) (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray)
          q (r.folds.headD 0) 0 (f.map ofLimb0)) ∧
    rootFromOpening (.turboShake r.target.digestBytes) 0 (d0 r - r.folds.headD 0) (((queryList r heap).zip
      (chunks (2 ^ r.folds.headD 0) ((arenaProof r heap).openings.headD default).base)).map
        fun (q, f) => (q, hashLeafGf (.turboShake r.target.digestBytes) 0 q f))
      ((arenaProof r heap).openings.headD default).sibs =
        some (digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64) (rootWord r)) := by
  obtain ⟨hne, hsum, hk, hh, hnq, hnqq, -, -, hsC⟩ := TransparentOpeningQuery.queryChecked_facts _ _
    (TransparentOpeningQuery.opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  obtain ⟨k0, ks', hks'⟩ := List.exists_cons_of_ne_nil hne
  have hlen : 0 < r.folds.length := by rw [hks']; simp
  have hk0 : 1 ≤ k0 ∧ k0 ≤ 56 := hk k0 (by rw [hks']; exact List.mem_cons_self)
  have hf0 : r.folds.headD 0 = k0 := by rw [hks']; rfl
  have hst0 : (qpStages r (openingPlan r)).getD 0 default = ⟨k0, d0 r - k0,
      canopyDepth r.queries (d0 r - k0), 0, rootWord r, 0,
      (List.range k0).map fun l => ((chalWordPos (openingPlan r) "alpha_j").getD l 0,
        (chalWordPos (openingPlan r) "beta_j").getD l 0), SemVmTranscript.digestWords r⟩ := by
    simp [qpStages, hks', openingPlan_isBound, rootWord, d0]
  have hmem0 : (qpStages r (openingPlan r)).getD 0 default ∈ qpStages r (openingPlan r) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [TransparentOpeningEntry.qpStages_length]; exact hlen)]
    exact List.getElem_mem _
  have hh0 := hh _ hmem0
  rw [hst0] at hh0
  simp only at hh0
  -- the stages' calls and roots
  obtain ⟨Ks, hK0, hst⟩ := TransparentOpeningClimb.opening_roots steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  obtain ⟨hcall, hroot⟩ := hst 0 hlen
  obtain ⟨fr, ret, fuel, hrec⟩ := hcall.1 rfl
  -- stage 0's leaf chain
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e := openingBook_leaf0 r desc (4 + nRegions steps) hlen
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt3, e⟩ := e
  have hsrc : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
      BitVec.ofNat 64 (4 + nRegions steps + 3) →
      src = leaf0Src (openingPlan r).arena (Dsig.Spine.BinPcsVerify.twBases r.shape.d0 (r.shape.wordVars + 1))
        ((qpStages r (openingPlan r)).getD 0 default) (decide ((qpStages r (openingPlan r)).length = 1)) {}
        (4 + nRegions steps) := fun src hs' hid => by
    rw [hb 3 (by rw [hop]; exact hlt3) src hs' hid]
    simp only [hop]
    rw [e]
  have hchain := leaf0_chain _ heap _ _ _ _ _ (by rw [hst0]; simp) (by rw [hst0]; dsimp only; omega)
    (by rw [hst0]; exact hk0.1) (by rw [hst0]; exact (SemVmTranscript.digestWords_le r).2) hsrc _ hrec rfl rfl
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_le, true_implies] at hchain
  generalize hK : (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1.toNat = K
  have hKs : (Ks 0).toNat = K := by rw [hK0, hK]
  rw [hKs] at hroot hchain
  have hK64 : K < 2 ^ 64 := by rw [← hK]; exact BitVec.isLt _
  -- the queries
  have hq := TransparentOpeningQuery.obligations_queries steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  have hcoins := TransparentOpeningEntry.obligations_coins steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus ks hks
  obtain ⟨t', ht'⟩ := coinsBound_qIdx _ r (arenaProof r heap) (TransparentOpeningSound.resumed ks)
  have hqlt : ∀ q ∈ queryList r heap, q < 2 ^ (d0 r - k0) := fun q hq' => by
    rw [hq, SemVmTranscript.dedupSorted_mem, List.mem_mergeSort, ← hcoins, ht', hf0] at hq'
    exact sampleQueries_lt _ _ _ q hq'
  have hinc : increasing (queryList r heap) = true := by
    rw [hq, Dsig.Spine.BinPcsPaths.increasing_iff]
    apply SemVmTranscript.dedupSorted_lt
    exact (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) _).imp
      fun h => by simpa using h
  have hqne : queryList r heap ≠ [] := by
    have hm : (heapStream heap 0#64 ((openingPlan r).arena.qW + 0)).toNat ∈ (coinsAt r (heapStream heap 0#64)).qIdx := by
      simp only [coinsAt, TransparentOpening.mkCoins]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
    rw [← List.mem_mergeSort (le := fun a b => decide (a ≤ b)), ← SemVmTranscript.dedupSorted_mem, ← hq] at hm
    exact List.ne_nil_of_mem hm
  have hql : queryList r heap = (List.range K).map fun j =>
      (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat := by
    unfold queryList; rw [hK]
  -- stage 0's opening
  have hop0 : (arenaProof r heap).openings.headD default = stageOpening r (heapStream heap 0#64) K k0 0 := by
    simp [arenaProof, qpStages, hks', List.range_succ_eq_map, hK]
  have hbase : (stageOpening r (heapStream heap 0#64) K k0 0).base = (List.range (K * 2 ^ k0)).map fun i =>
      Dsig.BinField.GF2_64.ofNat (heapStream heap 0#64 (2 * (hv heap (openingPlan r).arena 0 4).toNat + i)).toNat := by
    simp [stageOpening, hdrWord, hv]
  rw [hop0, hf0]
  clear hcall hb hsrc e hids hoc hsize hrec hcoins ht' hq
  rw [hst0] at hroot hchain
  simp only at hroot hchain
  refine ⟨?_, ?_⟩
  -- stage 0's folds
  · rw [hbase, chunks_range' _ _ (Nat.two_pow_pos _), hql, List.zip_map', List.map_map]
    have hfc : ∀ j < K, (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat < 2 ^ (d0 r - k0) →
        advVal heap ((if 0 + 1 = (qpStages r (openingPlan r)).length then pfcOf r heap
          else hv heap (openingPlan r).arena 0 7) +
          BitVec.ofNat 64 (3 * (if decide ((qpStages r (openingPlan r)).length = 1) = true then
            (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat else j))) =
        foldFiber (twBases (d0 r) (wordVars r + 1)) (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray)
          (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat k0 0
          (((List.range (2 ^ k0)).map fun i => Dsig.BinField.GF2_64.ofNat
            (heapStream heap 0#64 (2 * (hv heap (openingPlan r).arena 0 4).toNat + (j * 2 ^ k0 + i))).toNat).map
            ofLimb0) := by
      intro j hjK hqj
      have hI := hchain j (Or.inr hjK)
      unfold ItemOk at hI
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hI
      obtain ⟨-, -, hF⟩ := hI
      have hj64 : j < 2 ^ 64 := by omega
      have hsa : BitVec.ofNat 64 j + BitVec.ofNat 64 (openingPlan r).arena.sCell =
          BitVec.ofNat 64 ((openingPlan r).arena.sCell + j) := by
        rw [Nat.add_comm, BitVec.ofNat_add]
      rw [hsa, fibWords_eq heap _ j k0 hj64 hk0.1 hk0.2] at hF
      have hF' := hF hqj
      rw [shl1_add] at hF'
      have hidx : (if decide ((qpStages r (openingPlan r)).length = 1) = true then
          (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1 else BitVec.ofNat 64 j).toNat =
          if decide ((qpStages r (openingPlan r)).length = 1) = true then
            (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat else j := by
        split
        · rfl
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
      rw [hidx] at hF'
      unfold pfcOf
      rw [hF', List.map_map]
      refine (TransparentOpeningFold.foldFiber_congr _ _
        (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray) _ _ _ _ fun l hl => ?_).trans ?_
      · rw [TransparentOpeningFold.chalArr_getD _ _ l (by simpa using hl), Nat.zero_add,
          foldCoins_getD r _ hsum l (by rw [hks']; simp; omega)]
        simp [show l < k0 by simpa using hl]
      · rw [List.map_map]
        rfl
    have hlen1 : (qpStages r (openingPlan r)).length = r.folds.length := TransparentOpeningEntry.qpStages_length _ _
    unfold fold0Tab
    by_cases h1 : r.folds.length = 1
    · rw [ite_eq_left h1, hql, List.map_map]
      apply List.map_congr_left
      intro j hj
      have hjK := List.mem_range.mp hj
      have hqj := hqlt _ (by rw [hql]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
      have := hfc j hjK hqj
      simp only [hlen1, h1, Nat.zero_add, ↓reduceIte, decide_true] at this
      exact this
    · rw [ite_eq_right h1, hK]
      apply List.map_congr_left
      intro j hj
      have hjK := List.mem_range.mp hj
      have hqj := hqlt _ (by rw [hql]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
      have := hfc j hjK hqj
      simp only [hlen1, Nat.zero_add, show ¬ (1 = r.folds.length) by omega, h1, ↓reduceIte, decide_false,
        Bool.false_eq_true] at this
      have hpf : BitVec.ofNat 64 (hdrWord r (heapStream heap 0#64) 0 7) = hv heap (openingPlan r).arena 0 7 := by
        unfold hdrWord hv; simp
      unfold tabVal
      rw [hpf, this]
      rfl
  have hsibs : (stageOpening r (heapStream heap 0#64) K k0 0).sibs = (List.range (hv heap (openingPlan r).arena 0 2).toNat).map
      fun i => digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64)
        (2 * ((hv heap (openingPlan r).arena 0 3).toNat + 3 * i)) := by
    simp [stageOpening, hdrWord, hv]
  rw [hsibs, hbase, chunks_range' _ _ (Nat.two_pow_pos _)]
  have hchl : ((List.range K).map fun j => (List.range (2 ^ k0)).map fun i => Dsig.BinField.GF2_64.ofNat
      (heapStream heap 0#64 (2 * (hv heap (openingPlan r).arena 0 4).toNat + (j * 2 ^ k0 + i))).toNat).length =
      (queryList r heap).length := by simp [hql]
  refine hroot _ ?_ ?_ ?_ ?_
  · rw [hql, List.zip_map', List.map_map, List.map_map]
    unfold climbQ
    simp only [Nat.sub_zero, Nat.zero_add]
    apply List.map_congr_left
    intro j hj
    have hjK := List.mem_range.mp hj
    have hI := hchain j (Or.inr hjK)
    unfold ItemOk at hI
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hI
    obtain ⟨hI0, hId, -⟩ := hI
    have hj64 : j < 2 ^ 64 := by omega
    have hq4 : BitVec.ofNat 64 j <<< 2 = BitVec.ofNat 64 (4 * j) := by
      rw [shl2_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
    have hsa : BitVec.ofNat 64 j + BitVec.ofNat 64 (openingPlan r).arena.sCell =
        BitVec.ofNat 64 ((openingPlan r).arena.sCell + j) := by
      rw [Nat.add_comm, BitVec.ofNat_add]
    rw [hq4, hsa] at hI0 hId
    rw [fibWords_eq heap _ j k0 hj64 hk0.1 hk0.2] at hId
    have hqj : (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat < 2 ^ (d0 r - k0) :=
      hqlt _ (by rw [hql]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
    have hh56 : 2 ^ (d0 r - k0) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hh0.2
    unfold itemAt
    simp only [Function.comp_apply]
    refine Prod.ext ?_ ?_
    · simp only
      rw [hI0, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ (d0 r - k0) < 2 ^ 64 by omega)]
      omega
    · simp only
      rw [hId, ← SemVmTranscript.digestWords_bytes r,
        ← hashLeafGf_words _ (by have := SemVmTranscript.digestWords_le r; omega), List.map_map]
      rfl
  · simp only [ne_eq, List.map_eq_nil_iff, List.zip_eq_nil_iff]
    rintro (h | h)
    · exact hqne h
    · rw [hql] at hqne; simp at h hqne; omega
  · rw [List.map_map]
    have : ((fun x : Item => x.1) ∘ fun x : Nat × List Dsig.BinField.GF2_64 => (x.1, hashLeafGf (.turboShake r.target.digestBytes) 0 x.1 x.2)) = Prod.fst :=
      funext fun _ => rfl
    rw [this, List.map_fst_zip (by omega)]
    exact hinc
  · intro x hx
    obtain ⟨⟨q, f⟩, hm, rfl⟩ := List.mem_map.mp hx
    exact hqlt q (List.of_mem_zip hm).1

#assert_std_axioms openingPlan_isBound opening_stage0

end PanZk.Zkvm.TransparentOpeningStage0
