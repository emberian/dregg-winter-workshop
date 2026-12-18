import PanZk.Zkvm.TransparentDuplex
import PanZk.Zkvm.SemVmTranscriptSound
import PanZk.Zkvm.TransparentQueryModel
import PanZk.WitnessedCall.ValueCommit
import Dsig.Tactics.StdAxioms

/-! # The transparent child's opening: what its transcript chain reads

`SemVmTranscript.txPlan_sound` gives, call lane by call lane, a permutation
step of the padded block each lane absorbs from the opening's arena and the
checks of its drawn-from blocks. Over the real sponge (`TransparentDuplex.
realSponge`, the relation a parent trace's book satisfies) a permutation step
is `Keccak-p[1600, rounds]` (`permStep_real`), so the chain determines every
state: `txCalls_real` says that, for call lanes that absorb the arena's words
in order and number their drawn-from blocks in order (`Contig`), the arena's
copies of the drawn blocks are the rate words of the word-duplex run of the
lanes' schedule (`laneCalls`) from the start state (`TransparentDuplex.
squeezedFrom`), the arena's constant words are the stream's, the grinding word
of the block that holds it is clear under the grinding mask, and every sampled
query word is its rate word under the query mask. -/

namespace PanZk.Zkvm.TransparentOpeningSound

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentReplay (padBlock PermStep drawn drawn_cons absorbed absorbed_cons)
open PanZk.Zkvm.TransparentDuplex (perm realSponge permStep_real squeezedFrom padBlock_length perm_length)
open PanZk.Zkvm.TransparentOpening (laneCalls Contig)

set_option autoImplicit false

/-- **The transcript chain over the real sponge.** With `W` the arena's words
from cell `0`, call lanes `ls` that meet `TxCall` one after another from the
25-word state `st` (`txPlan_sound`) and absorb and draw in order from `aOff`,
`sCnt` (`Contig`): every word of a drawn-from block's copy in the arena
(`oBase + 18 s + j`) is word `17 s + j` of the word-duplex run of
`laneCalls ls` on `W` from `st` (`squeezedFrom (perm rounds)`), every constant
word of the stream is `W`'s, the grinding word of the block that holds it is
clear under `powMask`, and every query `(w, i)` of block `s` is its rate word
under `bitsMask` at `W (qBase + w)`. -/
theorem txCalls_real (rounds : Nat) (dom : UInt8) (heap : BitVec 64 → BitVec 64 × BitVec 64) (a : Array SW)
    (ar : TxArena) (chals : List Chal) (bitsMask powMask : BitVec 64) :
    ∀ (ls : List CallLane) (st : List (BitVec 64)) (aOff sCnt : Nat),
      TxCalls (realSponge rounds dom) heap a ar chals bitsMask powMask ls st → Contig ls aOff sCnt →
      let W := heapStream heap 0#64
      let D := squeezedFrom (perm rounds) W (laneCalls ls) st aOff sCnt
      (∀ s j, sCnt ≤ s → s < sCnt + drawn (laneCalls ls) → j < 17 → W (ar.oBase + 18 * s + j) = D (17 * s + j)) ∧
      (∀ i < absorbed (laneCalls ls), ∀ v, swAt a (aOff + i) = .c v → W (aOff + i) = v) ∧
      (∀ s, sCnt ≤ s → s < sCnt + drawn (laneCalls ls) → (blockWords chals s).1 = some 0 →
        D (17 * s) &&& powMask = 0#64) ∧
      (∀ s, sCnt ≤ s → s < sCnt + drawn (laneCalls ls) → ∀ q ∈ (blockWords chals s).2, q.1 < 17 →
        D (17 * s + q.1) &&& bitsMask = W (qBase ar (blockWords chals s).2 + q.1))
  | [], _, _, _, _, _ => by
    simp only [laneCalls, List.map_nil, drawn, List.filter_nil, List.length_nil, absorbed, List.sum_nil]
    refine ⟨fun s j h1 h2 => absurd h2 (by omega), fun i hi => absurd hi (by omega),
      fun s h1 h2 => absurd h2 (by omega), fun s h1 h2 => absurd h2 (by omega)⟩
  | l :: ls, st, aOff, sCnt, ⟨out, _, ⟨hP, hC, hS⟩, hrest⟩, ⟨hoff, hsq, hcon⟩ => by
    dsimp only
    have hout : out = perm rounds (padBlock st (fun k => heapStream heap 0#64 (aOff + k)) l.inLen) := by
      rw [← hoff]; exact (permStep_real rounds dom _ out (padBlock_length ..)).mp hP
    obtain ⟨R1, R2, R3, R4⟩ := txCalls_real rounds dom heap a ar chals bitsMask powMask ls out _ _ hrest hcon
    have hlc : laneCalls (l :: ls) = (l.inLen, l.squeezeIdx.isSome) :: laneCalls ls := rfl
    have hd : drawn (laneCalls (l :: ls)) = (if l.squeezeIdx.isSome then 1 else 0) + drawn (laneCalls ls) := by
      rw [hlc, drawn_cons]
    have ha : absorbed (laneCalls (l :: ls)) = l.inLen + absorbed (laneCalls ls) := by rw [hlc, absorbed_cons]
    generalize hsc : sCnt + (if l.squeezeIdx.isSome = true then 1 else 0) = sN at R1 R3 R4
    have hD : ∀ n, squeezedFrom (perm rounds) (heapStream heap 0#64) (laneCalls (l :: ls)) st aOff sCnt n =
        if l.squeezeIdx.isSome = true ∧ 17 * sCnt ≤ n ∧ n < 17 * sCnt + 17 then out.getD (n - 17 * sCnt) 0#64
        else squeezedFrom (perm rounds) (heapStream heap 0#64) (laneCalls ls) out (aOff + l.inLen) sN n := by
      intro n
      rw [hlc, ← hsc]
      simp only [squeezedFrom, hout]
    -- the block a drawn-from index names: this lane's, or a later lane's
    have hcase : ∀ s, sCnt ≤ s → s < sCnt + drawn (laneCalls (l :: ls)) →
        (s = sCnt ∧ l.squeezeIdx = some sCnt) ∨ (sN ≤ s ∧ s < sN + drawn (laneCalls ls)) := by
      intro s h1 h2
      rw [hd] at h2
      cases hb : l.squeezeIdx with
      | none =>
        rw [hb] at hsc h2
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero] at hsc h2
        right; omega
      | some s' =>
        have := hsq s' hb
        subst this
        rw [hb] at hsc h2
        simp only [Option.isSome_some, ite_true] at hsc h2
        by_cases he : s = s'
        · exact Or.inl ⟨he, rfl⟩
        · right; omega
    have hnot : ∀ n, 17 * sN ≤ n → ¬(l.squeezeIdx.isSome = true ∧ 17 * sCnt ≤ n ∧ n < 17 * sCnt + 17) := by
      rintro n hn ⟨hb, -, h3⟩
      rw [hb, ite_eq_left rfl] at hsc
      omega
    refine ⟨fun s j h1 h2 hj => ?_, fun i hi v hv => ?_, fun s h1 h2 hp => ?_, fun s h1 h2 q hq hq17 => ?_⟩
    · rcases hcase s h1 h2 with ⟨rfl, hs'⟩ | ⟨h3, h4⟩
      · rw [(hS _ hs').1 j hj, hD, ite_eq_left ⟨by rw [hs']; rfl, by omega, by omega⟩]
        congr 1; omega
      · rw [R1 s j h3 h4 hj, hD, ite_eq_right (hnot _ (by omega))]
    · rw [ha] at hi
      by_cases hil : i < l.inLen
      · rw [← hoff] at hv ⊢; exact hC i hil v hv
      · have := R2 (i - l.inLen) (by omega) v (by rw [show aOff + l.inLen + (i - l.inLen) = aOff + i by omega]; exact hv)
        rwa [show aOff + l.inLen + (i - l.inLen) = aOff + i by omega] at this
    · rcases hcase s h1 h2 with ⟨rfl, hs'⟩ | ⟨h3, h4⟩
      · rw [hD, ite_eq_left ⟨by rw [hs']; rfl, by omega, by omega⟩, Nat.sub_self]
        exact (hS _ hs').2.1 hp
      · rw [hD, ite_eq_right (hnot _ (by omega))]
        exact R3 s h3 h4 hp
    · rcases hcase s h1 h2 with ⟨rfl, hs'⟩ | ⟨h3, h4⟩
      · rw [hD, ite_eq_left ⟨by rw [hs']; rfl, by omega, by omega⟩, show 17 * s + q.1 - 17 * s = q.1 by omega]
        exact (hS _ hs').2.2 q hq hq17
      · rw [hD, ite_eq_right (hnot _ (by omega))]
        exact R4 s h3 h4 q hq hq17

#assert_std_axioms txCalls_real

/-! ## A lane's permutation is a call of the word duplex

`Dsig.Emit.Duplex.call ks sigma` is the transcript model's duplex call
(`BinPcsVerify.Transcript` runs it on every block): xor the words, the pad byte
and `0x80` into the rate, then `keccakP12`. A lane of the transcript chain
permutes `padBlock st blk len` with `perm 12`. They are the same call on the
lanes: `call_lanes`, from `SemVmTranscript.call_eq_xorWords` and
`PanZk.WitnessedCall.Text.perm_lane` (Keccak-p[1600, 12] on words is
`keccakP12`, through `SlabKeccak.keccakRound_bridge`). -/

open PanZk.WitnessedCall.Text (lanesOf perm_lane)

theorem padBlock_getD (st : List (BitVec 64)) (blk : Nat → BitVec 64) (len j : Nat) (hj : j < 25) :
    (padBlock st blk len).getD j 0#64 = st.getD j 0#64 ^^^ ((if j < len then blk j else 0#64) ^^^
      (if j = len then 0x30#64 else 0#64) ^^^ (if j = 16 then 0x8000000000000000#64 else 0#64)) := by
  simp [padBlock, List.getD_eq_getElem?_getD, hj]

/-- **One duplex call of the transcript model is one permutation step of the chain.** For a
sponge state `ks` whose lanes are the words `st` and `len ≤ 16` message words `blk`, the lanes of
`Dsig.Emit.Duplex.call ks sigma`, `sigma` the words as `UInt64`, are
`perm 12 (padBlock st blk len)`. -/
theorem call_lanes (ks : Dsig.Emit.KeccakState) (st : List (BitVec 64))
    (hst : ∀ j < 25, lanesOf ks j = st.getD j 0#64) (blk : Nat → BitVec 64) (len : Nat) (hlen : len ≤ 16) :
    ∀ i < 25, lanesOf (Dsig.Emit.Duplex.call ks ((List.range len).map fun k => UInt64.ofBitVec (blk k))) i =
      (perm 12 (padBlock st blk len)).getD i 0#64 := by
  intro i hi
  have hl : ((List.range len).map fun k => UInt64.ofBitVec (blk k)).length = len := by simp
  rw [call_eq_xorWords _ _ (by rw [hl]; exact hlen)]
  have hperm : (perm 12 (padBlock st blk len)).getD i 0#64 =
      keccakPRounds 12 12 (fun j => (padBlock st blk len).getD j 0#64) i := by
    simp [perm, List.getD_eq_getElem?_getD, hi]
  rw [hperm, perm_lane _ _ (fun j hj => ?_) i hi]
  rw [padBlock_getD _ _ _ _ hj, ← hst j hj]
  unfold lanesOf
  rw [lane_xorWords _ _ _ hj, UInt64.toBitVec_xor]
  congr 1
  unfold callWord
  simp only [hl]
  by_cases h1 : j < len
  · have h16 : j ≠ 16 := by omega
    have hne : j ≠ len := by omega
    simp [h1, h16, hne, show j < 17 by omega, List.getD_eq_getElem?_getD]
  · by_cases h2 : j = 16
    · subst h2
      by_cases h3 : len = 16
      · subst h3; simp
      · simp [h1, h3, Ne.symm h3]
    · by_cases h3 : j = len
      · subst h3; simp [h2, show j < 17 by omega]
      · by_cases h4 : j < 17
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

#assert_std_axioms padBlock_getD call_lanes

/-! ## The whole statement: the bound verifier accepts the proof the arena holds

The opening's arena is the heap's words from cell `0` (`W = heapStream heap 0`).
`arenaProof r heap` reads the `BinPcsVerify.Proof` it holds: the transcript's
fields at the offsets `txEvents` gives them in the absorbed words (the lane
values, the sum-check and fold messages, the inner roots, the final polynomial,
the nonce), and each stage's opening through its header cells (`qpHdr`): stage
`0`'s base fibers (`K 2^k` words from the symbol pointer, `K` the deduplicated
query count at `kCell`), a later stage's sent symbols (`next` field values
from the symbol pointer), and the stage's siblings (`nsib` digests of three
cells from the sibling pointer), as `leaf0Src`, `leafSrc` and `climbSrc` read
them. `coinsAt r W` is the coins the arena holds: the copies of the drawn
words at the challenge positions of the plan, and the query words at `qW`.

`verifyBound_of_stages` reduces the bound verifier's accept on the arena to
the proof's shape, its coins, the grinding coin, stage `0`'s queries and folds,
and the stages after `0` (`StagesLater`). The query phase is taken stage by stage
(`queryPhase_of_stages`, from `TransparentQueryModel.queryPhase_ok_of`): its
queries and folds per stage, as the program's tables hold them.
`TransparentOpeningAccepts.opening_accepts` moves it to the parent's words with
`TransparentDuplex.opening_inputs` (the root is the `digestWords r` words the child's header
absorbed, the claim the closing step exported, the start state that of the
duplex run of the call table on `A`) and discharges the shape
(`TransparentOpeningCoins.obligations_shape`), the coins
(`TransparentOpeningEntry.obligations_coins`), the grinding coin
(`TransparentOpeningCoins.powWord_clear`), with no grinding the nonce
(`TransparentOpeningEntry.obligations_nonce`: the entry's nonce check,
`qpEntryMerged`'s `badNonce`, read through the values of a status-`0` run,
`SpTri`), and stage `0`'s queries (`TransparentOpeningQuery.obligations_queries`:
the entry calls the query list's chain on the count at `kCell`, and its lanes
hold the sorted, deduplicated query words, `q_chain_sound`, `queries_sorted`)
the ring-switching column check (`TransparentOpeningField.obligations_cols`:
the claims region's lane `0` folds the arena's 64 lane values by the claim's
first six coordinates and checks the fold against the claimed value), the
advice final evaluation (`TransparentOpeningFe.obligations_fe`: the final
evaluation region's chain of lanes sums, block by block, the final
polynomial's coefficients folded by the tail coins in the monomial basis, and
its last lane checks the sum against the advice cell, which makes it
`finalEvalOf`), the advice `sigma` (`TransparentOpeningSig.obligations_sig`:
the claims region's lane `0` writes the arena's 64 lane values to the comb
table, and the sigma region's chain of lanes, limb `4` down to `0`, transposes
each limb's 64 words into rows and folds them by `alpha`, which makes it
`sigmaOf`), the advice ring-switching weight
(`TransparentOpeningW.obligations_w`: the Frobenius region puts the tables of
`alpha` in the advice, the claims region's lane `0` starts the weight region's
chain on the claim's coordinates after the sixth, and the chain's lanes sum the
320 terms of `RingFrobCoeffs::eval` eight at a time, the last checking the sum
against the advice cell, which makes it `wEvalOf`) and the sum-check's end
(`TransparentOpeningField.obligations_sumcheck`: the sum-check end region
replays the rounds on the arena's messages and coins from the advice `sigma`
and checks the claim against the advice product) from the derivation.

Stage `0` (`StagesOk`'s first two conjuncts) is proved from the derivation too
(`TransparentOpeningStage0.opening_stage0`): stage `0`'s leaf chain puts each
query's leaf digest in the queue and checks each fiber's fold against the
stage's fold table (`TransparentOpeningLeaf0`; the program's `foldSP` is
`foldFiber`, `TransparentOpeningFold.tri_foldSP`), so the table `fold0Tab`
holds the folds of the base fibers, and the climb chain makes
`rootFromOpening` of the leaves the root (`TransparentOpeningClimb.opening_roots`).

So are the stages after `0` (`StagesLater`, `TransparentOpeningLater.opening_later`,
with each stage's queries the deduplicated shifts of the stage before's and its
folds the program's fold table): each later stage's leaf chain
(`TransparentOpeningLaterChain.leaf_chain0`) rebuilds its fibers as `fill` does
and checks their folds against the stage's table (`LaterOk`), puts their leaf
digests in the queue, which the climb chain opens to the stage's inner root
(`MerkleLater`), and the last stage's table is the final codeword's cells, which
the final-codeword regions fill with `finalCodeword`
(`TransparentOpeningFcChain.obligations_fc`). The bound verifier's accept is thus
proved from the derivation of the opening's entry and the emitter's checks. -/

open Dsig.Spine.BinPcsVerify (Proof Opening Transcript Coins verifyBound verifyBound_ok_iff coinsBound claimsBad
  shapeBad colsOk sumcheckOk queryPhase totalFolds le64)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open PanZk.Zkvm.SemVmQueryPhase (qpStages qpHdr fdShape fcShape chalWordPos AdvLay)
open PanZk.Zkvm.TransparentOpening (openingPlan stateWord rootWord claimWord bindPairs bindProg)

/-- The field value of the five words from word `o`. -/
def extW (W : Nat → BitVec 64) (o : Nat) : Dsig.BinField.BinExt320 :=
  Dsig.BinField.BinExt320.ofWords (W o).toNat (W (o + 1)).toNat (W (o + 2)).toNat (W (o + 3)).toNat
    (W (o + 4)).toNat

/-- The `8 dw`-byte digest of the `dw` words from word `o`. -/
def digestW (dw : Nat) (W : Nat → BitVec 64) (o : Nat) : List UInt8 :=
  (List.range dw).flatMap fun i => le64 (W (o + i)).toNat

/-- A claim of `cv` coordinates and a value, field values `stride` words apart from word `o`. -/
def claimAt (W : Nat → BitVec 64) (o stride cv : Nat) : List Dsig.BinField.BinExt320 × Dsig.BinField.BinExt320 :=
  ((List.range cv).map fun j => extW W (o + stride * j), extW W (o + stride * cv))

/-- Word `i` of stage `s`'s four header cells (`qpEntryMerged`): `nbase, next, nsib, pSib, pSym,
pQ, pL, pF`. -/
def hdrWord (r : Row) (W : Nat → BitVec 64) (s i : Nat) : Nat :=
  (W (2 * (qpHdr (openingPlan r).arena + 4 * s) + i)).toNat

/-- Stage `s`'s opening as the leaf and climb chains read it. A later stage's leaf lane reads
sent symbol `i` from the word address `2 pSym + 5 i` computed in 64-bit words (`leafSrc`: `pSym`
shifted, plus `5 i`), so its position wraps at `2 ^ 64`; the cells of the base fibers and the
siblings are addressed in cells, as `heapStream` addresses them. -/
def stageOpening (r : Row) (W : Nat → BitVec 64) (K k s : Nat) : Opening :=
  let sibs := (List.range (hdrWord r W s 2)).map fun i => digestW (digestWords r) W (2 * (hdrWord r W s 3 + 3 * i))
  if s = 0 then
    ⟨(List.range (K * 2 ^ k)).map fun i => Dsig.BinField.GF2_64.ofNat (W (2 * hdrWord r W 0 4 + i)).toNat, [], sibs⟩
  else
    ⟨[], (List.range (hdrWord r W s 1)).map fun i => extW W ((2 * hdrWord r W s 4 + 5 * i) % 2 ^ 64), sibs⟩

/-- **The proof a bound, merged, one-claim opening's arena holds**, read from the heap's words
from cell `0`. -/
def arenaProof (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) : Proof :=
  let p := openingPlan r
  let W := heapStream heap 0#64
  let offs := p.offsets
  let K := (heap (BitVec.ofNat 64 p.arena.kCell)).1.toNat
  { lanes := offs.lanes.map fun o => (List.range 64).map fun u => extW W (o + 5 * u)
    sumcheck := offs.sumcheck.map fun o => (extW W o, extW W (o + 5))
    terms := offs.terms.map fun o => (extW W o, extW W (o + 5))
    roots := offs.innerRoots.map (digestW (digestWords r) W)
    final := (List.range (2 ^ r.finalVars + 1)).map fun i => extW W (offs.finalPos + 5 * i)
    openings := (qpStages r p).zipIdx.map fun (st, s) => stageOpening r W K st.k s
    nonce := (W offs.noncePos).toNat
    canopies := [] }

/-- **The coins the arena holds**: the copies of the drawn words at the positions the field half
reads them (`TransparentOpening.coinPos`: `eta`, `alpha`, each fold round's `(alpha_j, beta_j)`,
each tail round's `r_j`, the grinding word), placed as `coinsBound` draws them (`mkCoins`), and
the query words at `qW`. -/
def coinsAt (r : Row) (W : Nat → BitVec 64) : Coins :=
  TransparentOpening.mkCoins r (fun k => (W ((TransparentOpening.coinPos r (openingPlan r)).getD k 0)).toNat)
    ((List.range r.queries).map fun i => (W ((openingPlan r).arena.qW + i)).toNat)

/-- Stage `0`'s queries as the query list's cells hold them: the first words of the `K` cells
from `sCell`, `K` the deduplicated count at `kCell`. -/
def queryList (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) : List Nat :=
  (List.range (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1.toNat).map fun j =>
    (heap (BitVec.ofNat 64 ((openingPlan r).arena.sCell + j))).1.toNat

open Dsig.Spine.BinPcsVerify (E Bytes twBases d0 wordVars foldFiber hashLeafGf rootFromOpening finalCodeword
  chunks dedupSorted)
open PanZk.Zkvm.TransparentQueryModel (LaterOk MerkleLater stagesOf)

/-- **The stages of the query phase on the arena's proof**, with `L s` and `V s` the queries and
folds of stage `s` (`TransparentQueryModel.queryPhase_ok_of` on `arenaProof`, its coins and its
root): stage `0` folds its base fibers to `V 0` and opens their leaf digests to the root, the later
stages rebuild (`LaterOk`) and reach their roots (`MerkleLater`), and the last stage's folds are the
final codeword's values at its queries. -/
def StagesOk (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (L : Nat → List Nat)
    (V : Nat → List E) : Prop :=
  let W := heapStream heap 0#64
  let pf := arenaProof r heap
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := ((coinsAt r W).rs.take (totalFolds r)).toArray
  let f0 := r.folds.headD 0
  let op0 := pf.openings.headD default
  V 0 = ((L 0).zip (chunks (2 ^ f0) op0.base)).map (fun (q, f) =>
      foldFiber tws fc q f0 0 (f.map Dsig.Crypto.RingSwitchSubfield.ofLimb0)) ∧
    rootFromOpening (.turboShake r.target.digestBytes) 0 (d0 r - f0) (((L 0).zip (chunks (2 ^ f0) op0.base)).map
      fun (q, f) => (q, hashLeafGf (.turboShake r.target.digestBytes) 0 q f))
      op0.sibs = some (digestW (digestWords r) W (rootWord r)) ∧
    LaterOk tws fc pf L V r.folds.tail 1 f0 ∧
    MerkleLater (.turboShake r.target.digestBytes) pf r.folds.tail 1 (d0 r - f0) (stagesOf pf L V r.folds.tail 1) ∧
    ((L r.folds.tail.length).zip (V r.folds.tail.length)).all (fun (pos, f) =>
      (finalCodeword r tws pf.final).getD pos Dsig.Piop.CommRingOps.zero == f) = true

/-- **The stages after `0`**: they rebuild (`LaterOk`) and reach their roots (`MerkleLater`), and
the last stage's folds are the final codeword's values at its queries. -/
def StagesLater (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (L : Nat → List Nat)
    (V : Nat → List E) : Prop :=
  let W := heapStream heap 0#64
  let pf := arenaProof r heap
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := ((coinsAt r W).rs.take (totalFolds r)).toArray
  let f0 := r.folds.headD 0
  LaterOk tws fc pf L V r.folds.tail 1 f0 ∧
    MerkleLater (.turboShake r.target.digestBytes) pf r.folds.tail 1 (d0 r - f0) (stagesOf pf L V r.folds.tail 1) ∧
    ((L r.folds.tail.length).zip (V r.folds.tail.length)).all (fun (pos, f) =>
      (finalCodeword r tws pf.final).getD pos Dsig.Piop.CommRingOps.zero == f) = true

/-- `StagesOk` from stage `0`'s folds, its opening to the root and the later stages. -/
theorem stagesOk_of_later (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (L : Nat → List Nat)
    (V : Nat → List E)
    (hV0 : V 0 = ((L 0).zip (chunks (2 ^ r.folds.headD 0) ((arenaProof r heap).openings.headD default).base)).map
      (fun (q, f) => foldFiber (twBases (d0 r) (wordVars r + 1))
        (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray) q (r.folds.headD 0) 0
        (f.map Dsig.Crypto.RingSwitchSubfield.ofLimb0)))
    (hroot : rootFromOpening (.turboShake r.target.digestBytes) 0 (d0 r - r.folds.headD 0) (((L 0).zip
      (chunks (2 ^ r.folds.headD 0) ((arenaProof r heap).openings.headD default).base)).map
        fun (q, f) => (q, hashLeafGf (.turboShake r.target.digestBytes) 0 q f))
      ((arenaProof r heap).openings.headD default).sibs = some (digestW (digestWords r) (heapStream heap 0#64) (rootWord r)))
    (h : StagesLater r heap L V) : StagesOk r heap L V :=
  ⟨hV0, hroot, h.1, h.2.1, h.2.2⟩

/-- **The query phase accepts the arena's proof** when stage `0`'s queries are the sorted,
deduplicated sampled indices (`hq`), the row's folds are its fold rounds (`hsum`) and the stages
hold (`StagesOk`). -/
theorem queryPhase_of_stages (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (hne : r.folds ≠ [])
    (hsum : r.folds.sum = totalFolds r)
    (hq : queryList r heap = dedupSorted ((coinsAt r (heapStream heap 0#64)).qIdx.mergeSort (· ≤ ·)))
    (h : ∃ L V, L 0 = queryList r heap ∧ StagesOk r heap L V) :
    queryPhase (.turboShake r.target.digestBytes) r (digestW (digestWords r) (heapStream heap 0#64) (rootWord r))
      (arenaProof r heap)
      ((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)) (arenaProof r heap).final
      (coinsAt r (heapStream heap 0#64)).qIdx = .ok () := by
  obtain ⟨L, V, hL0, hV0, hroot, hlater, hmerkle, hfin⟩ := h
  obtain ⟨k0, ks, hks⟩ := List.exists_cons_of_ne_nil hne
  have hst : (qpStages r (openingPlan r)).length = r.folds.length := by simp [qpStages]
  have hop0 : (arenaProof r heap).openings.headD default = stageOpening r (heapStream heap 0#64)
      (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1.toNat k0 0 := by
    simp [arenaProof, qpStages, hks, List.range_succ_eq_map]
  refine TransparentQueryModel.queryPhase_ok_of _ r _ _ _ _ _ L V (by simp [arenaProof, hst]) ?_ (hL0.trans hq)
    ?_ ?_ hV0 hroot hlater hmerkle hfin
  · simp only [coinsAt, TransparentOpening.mkCoins, List.length_take, List.length_append, List.length_map,
      List.length_range, hsum]
    omega
  · rw [hop0, hL0, hks]
    simp [stageOpening, queryList]
  · rw [hop0]
    simp [stageOpening]

/-- The transcript the opening resumes: the duplex in state `ks`, aligned, nothing pending. -/
def resumed (ks : Dsig.Emit.KeccakState) : Transcript := .duplex ⟨ks, [], [], false, 0⟩

/-- The field value of the five words from the cell `a`, as the field half's regions read an
advice value (`SemVmQueryPhase.readVal`). -/
def advVal (heap : BitVec 64 → BitVec 64 × BitVec 64) (a : BitVec 64) : Dsig.BinField.BinExt320 :=
  Dsig.BinField.BinExt320.ofWords (PanZk.Zkvm.TransparentReplay.cellWord heap a 0).toNat
    (PanZk.Zkvm.TransparentReplay.cellWord heap a 1).toNat (PanZk.Zkvm.TransparentReplay.cellWord heap a 2).toNat
    (PanZk.Zkvm.TransparentReplay.cellWord heap a 3).toNat (PanZk.Zkvm.TransparentReplay.cellWord heap a 4).toNat

/-- The cell the entry passes the field half (`qpEntryMerged`'s `pFC`): the second word of the
header cell after the stages' headers. -/
def pfcOf (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) : BitVec 64 :=
  (heap (BitVec.ofNat 64 (qpHdr (openingPlan r).arena + 4 * r.folds.length))).2

/-- The field half's advice layout (`vpBook`'s `la`). -/
def advLay (r : Row) : AdvLay :=
  ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩

/-- The field value in the fold-table cell `i` of the table at `p` (cells `p + 3 i`, five words
each), as a leaf lane's `foldBad` reads it. -/
def tabVal (heap : BitVec 64 → BitVec 64 × BitVec 64) (p : BitVec 64) (i : Nat) : Dsig.BinField.BinExt320 :=
  advVal heap (p + BitVec.ofNat 64 (3 * i))

/-- **Stage `0`'s folds as its leaf lanes check them** (`leaf0Src`'s `foldBad`): with one stage, the
final codeword's cells at the queries (the table at `pfcOf`); else the stage's fold table (header
word `7`), cell `j` for query `j` of the `K` at `kCell`. -/
def fold0Tab (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) : List Dsig.BinField.BinExt320 :=
  if r.folds.length = 1 then (queryList r heap).map (tabVal heap (pfcOf r heap))
  else (List.range (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1.toNat).map
    (tabVal heap (BitVec.ofNat 64 (hdrWord r (heapStream heap 0#64) 0 7)))

/-- **The bound verifier accepts the arena's proof** against its root and claim, from a transcript
`t` whose coins are the arena's (`hcoins`), when the claim and proof have the row's shape
(`hshape`), the grinding coin is clear (`hpow`), with no grinding the nonce is `0` (`hnonce`), the
row's folds are its fold rounds (`hne`, `hsum`), stage `0` queries the sorted, deduplicated indices
(`hq`), the column check holds (`hcols`), the sum-check ends where it should (`hend`), stage `0`'s
fold table holds the folds of its base fibers (`hfold0`) and opens its leaves to the root
(`hroot0`), and the stages after `0` hold on queries and folds that start with stage `0`'s
(`hlater`). -/
theorem verifyBound_of_stages (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (t : Transcript)
    (hne : r.folds ≠ []) (hsum : r.folds.sum = totalFolds r)
    (hq : queryList r heap = dedupSorted ((coinsAt r (heapStream heap 0#64)).qIdx.mergeSort (· ≤ ·)))
    (hshape : claimsBad r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] = false ∧
      shapeBad r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) = false)
    (hcoins : coinsBound (.turboShake r.target.digestBytes) r (arenaProof r heap) t = coinsAt r (heapStream heap 0#64))
    (hpow : (coinsAt r (heapStream heap 0#64)).powWord % 2 ^ r.powBits = 0)
    (hnonce : r.powBits = 0 → (arenaProof r heap).nonce = 0)
    (hcols : colsOk [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) = true)
    (hend : sumcheckOk r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap)
      (coinsAt r (heapStream heap 0#64)) = true)
    (hfold0 : fold0Tab r heap = ((queryList r heap).zip (chunks (2 ^ r.folds.headD 0)
      ((arenaProof r heap).openings.headD default).base)).map (fun (q, f) =>
        foldFiber (twBases (d0 r) (wordVars r + 1)) (((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)).toArray)
          q (r.folds.headD 0) 0 (f.map Dsig.Crypto.RingSwitchSubfield.ofLimb0)))
    (hroot0 : rootFromOpening (.turboShake r.target.digestBytes) 0 (d0 r - r.folds.headD 0) (((queryList r heap).zip
      (chunks (2 ^ r.folds.headD 0) ((arenaProof r heap).openings.headD default).base)).map
        fun (q, f) => (q, hashLeafGf (.turboShake r.target.digestBytes) 0 q f))
      ((arenaProof r heap).openings.headD default).sibs = some (digestW (digestWords r) (heapStream heap 0#64) (rootWord r)))
    (hlater : ∃ L V, L 0 = queryList r heap ∧ V 0 = fold0Tab r heap ∧ StagesLater r heap L V) :
    verifyBound (.turboShake r.target.digestBytes) r (digestW (digestWords r) (heapStream heap 0#64) (rootWord r))
      [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) t = .ok () := by
  rw [verifyBound_ok_iff, hcoins]
  obtain ⟨L, V, hL0, hV0, hlater⟩ := hlater
  exact ⟨hshape.1, hshape.2, hcols, hend, hnonce, hpow, rfl, queryPhase_of_stages r heap hne hsum hq
    ⟨L, V, hL0, stagesOk_of_later r heap L V (by rw [hV0, hL0]; exact hfold0) (by rw [hL0]; exact hroot0) hlater⟩⟩

theorem flatMap_congr {α β : Type} (f g : α → List β) : ∀ (l : List α), (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem extW_congr (W W' : Nat → BitVec 64) (o o' : Nat) (h : ∀ k < 5, W (o + k) = W' (o' + k)) :
    extW W o = extW W' o' := by
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [extW, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

#assert_std_axioms stagesOk_of_later queryPhase_of_stages verifyBound_of_stages flatMap_congr extW_congr

end PanZk.Zkvm.TransparentOpeningSound
