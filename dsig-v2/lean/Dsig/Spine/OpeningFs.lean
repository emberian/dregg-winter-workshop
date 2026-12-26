import Dsig.Spine.OpeningIop
import Dsig.Spine.OpeningRounds
import Dsig.Spine.OpeningExtract
import Dsig.Spine.OpeningPrefix
import Dsig.Spine.OpeningDistance
import Dsig.Spine.OpeningJohnson
import Dsig.Spine.OpeningHonest
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningFs` — the opening at a random permutation, from a round-by-round state

The bound opening's verifier draws its coins from a duplex over a permutation
(`FiatShamir.Accepts`). Its soundness at a uniformly random permutation is stated here with every
assumption named:

* `RbrFiatShamir r Q` (**assumed**): the Fiat–Shamir transform of the oracle protocol
  (`OpeningIop`) over the duplex. For every state function `St` on transcripts and per-round
  errors `err` such that `St` is false on the empty transcript of a false statement, true on every
  accepted full transcript, and from every false prefix, whatever the prover's next message, true
  on at most an `err i` fraction of round `i`'s coins (`RbrPremises`): every strategy within `Q`
  permutation queries (forward or inverse) outputs an accepted opening whose committed word, read
  off its query log (`OpeningExtract.extract0`), is false for its claims on at most a
  `(Q + openRounds r) · max_i err i + 4 (Q + verifierCalls r + prefixBudget A)^2 / 2^(8 d)` fraction of the
  permutations. It is the transform, not the opening's soundness: it says nothing until a state
  function is exhibited. `rbrPremises_sat` shows its premises are met together at every row.
* `opening_fs_sound`: the opening's soundness at a random permutation, from `RbrFiatShamir`, the
  round hypotheses `FoldRoundSound` and `QueryRoundSound` (`OpeningRounds`) and the list bound
  (`ListDecodes`), proved for rows passing the proximity calculation by
  `closeWords_decodes` and used in `opening_fs_sound_of_proximity`. The list members are every word's honest member with the deployed fold
  (`OpeningHonest.deployedMember`, honest by `honestMembers_deployed`). The state
  function is `openStateFs`: after the ring switch and each sum-check round, live when the column
  checks pass and the sum-check's claim is some list member's true partial sum, or the fold rounds
  are bad; at the end, the oracle verifier's accept. Its flip bound per round (`openStateFs_flip`)
  is proved from `binPcs_ring_switch_bad` (round `0`), `affine_round_agree_le` and
  `FoldRoundSound` (fold rounds), `affine_round_agree_le` (tail rounds), and `FoldRoundSound`,
  `QueryRoundSound`, `fiber_queries_agreement_le` and the grinding check (the query round).

**Permutation calls.** The collision term reserves `4 t^2 / 2^(8 d)` for
`t = Q + verifierCalls r + prefixBudget A`. The row-only allowance
`verifierCalls r = 2^20 (1 + queries)` concerns the opening after the enclosing words.
The decoder limits motivate that allowance. A proof that the verifier fits it
remains part of the reduction. The prefix has a separate, exact charge.
`prefix_calls` counts the completed calls before `bindStatement` and
`prefixBudget_le_iff` takes the least uniform bound over the same orderings
as `permFrac`. Even a zero-query strategy may supply an arbitrarily long prefix.

The lazy sampler proves conditional uniformity on unused replies in both
directions (`FiatShamir.Lazy.fresh_uniform`). Only a forward call samples
an output digest. The reduction still needs the verifier completion calls,
a reconstruction of the interactive history from the duplex and a proof
that each unaccounted acceptance entails one of the charged events.
-/

namespace Dsig.Spine.OpeningFs

set_option autoImplicit false
set_option exponentiation.threshold 1024

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Crypto.RingSwitchSubfield Dsig.Emit
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.OpeningIop
open Dsig.Spine.OpeningRounds (FoldRoundSound QueryRoundSound)
open Dsig.Spine.OpeningExtract (Close ExtractedFalse extract0)
open Dsig.Spine.OpeningHonest (HonestMembers deployedMember deployedFold honestMembers_deployed)
open Dsig.ConcreteSecurity (Frac words)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

abbrev E := BinExt320

/-! ## Coin sets, errors, the transform -/

/-- The statement is false for the committed word `x0`: every word close to it fails some claim. -/
def FalseFor (r : Row) (x0 : Nat → GF2_64) (claims : List (Claim E)) : Prop :=
  ∀ m, Close r x0 m → ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m)

/-- Round `i`'s coins as the duplex draws them: pairs in round `0` and the fold rounds, `(r, 0)`
in a tail round, and in the query round a 64-bit grinding word and `queries` stage-`0` fibers. -/
noncomputable def coinSet (r : Row) (i : Nat) : List OpCoin :=
  if i ≤ totalFolds r then (coinPairs BinExt320.elems BinExt320.elems).map OpCoin.pair
  else if i ≤ wordVars r then BinExt320.elems.map fun a => OpCoin.pair (a, zero)
  else (coinPairs (List.range (2 ^ 64)) (words r.shape.numFibers r.queries)).map
    fun wq => OpCoin.query wq.1 wq.2

/-- `max_{i < n} err i`. -/
def maxErr (err : Nat → Frac) : Nat → Frac
  | 0 => 0
  | n + 1 => Frac.max (maxErr err n) (err n)

/-- Opening call allowance after the prefix has been absorbed. -/
def verifierCalls (r : Row) : Nat := 2 ^ 20 * (1 + r.queries)

/-- The premises of the transform: `St` false on the empty transcript of a false statement, true
on every accepted full transcript, and from every false prefix, whatever the next message, true on
at most an `err i` fraction of round `i`'s coins. -/
def RbrPremises (r : Row) (St : (Nat → GF2_64) → List (Claim E) → OpTx → Bool) (err : Nat → Frac) :
    Prop :=
  (∀ x0 claims, FalseFor r x0 claims → St x0 claims [] = false) ∧
  (∀ x0 claims tx, tx.length = openRounds r → iopAccepts r x0 claims tx = true →
    St x0 claims tx = true) ∧
  (∀ x0 claims, FalseFor r x0 claims →
    ∀ pref : OpTx, pref.length < openRounds r → St x0 claims pref = false → ∀ msg : OpMsg,
      Frac.ofDiv ((coinSet r pref.length).filter fun c => St x0 claims (pref ++ [(msg, c)])).length
        (coinSet r pref.length).length ≤ err pref.length)

/-- The event a Fiat–Shamir statement bounds: the strategy's output is accepted by the bound
verifier over `p`, and the word its query log commits to under its root is false for its claims. -/
def FsEvent (r : Row) (A : Strategy Output) (p pinv : KeccakState → KeccakState) : Prop :=
  Accepts p r (A.run p pinv).1 ∧
    ExtractedFalse r.target.digestBytes r (A.run p pinv).2 (A.run p pinv).1.root (A.run p pinv).1.claims

/-- The opening envelope. The default applies at zero completed prefix
calls. The transform explicitly supplies the strategy's budget. -/
def fsBound (r : Row) (Q : Nat) (err : Nat → Frac) (preCalls : Nat := 0) : Frac :=
  ⟨Q + openRounds r, 1, Nat.one_pos⟩ * maxErr err (openRounds r) +
    ⟨4 * (Q + verifierCalls r + preCalls) ^ 2, 2 ^ (8 * r.target.digestBytes), Nat.two_pow_pos _⟩

/-- A public bound on completed prefix blocks can replace the exact maximum. -/
theorem fsBound_prefix_le (r : Row) (Q : Nat) (err : Nat → Frac) (A : Strategy Output) (B : Nat)
    (h : ∀ σ ∈ orderings allStates,
      prefixBlocks (A.run (ofOrdering σ) (ofOrderingInv σ)).1.pre ≤ B) :
    fsBound r Q err (prefixBudget A) ≤ fsBound r Q err B := by
  apply Frac.add_le_add (Frac.le_refl _)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left (Nat.add_le_add_left ((prefixBudget_le_iff A B).mpr h) _) 2))

/-- With at most fourteen extra words the two initial format and length
words still leave the first call pending, recovering the row-only budget. -/
theorem fsBound_short (r : Row) (Q : Nat) (err : Nat → Frac) (o : Output)
    (h : o.pre.length ≤ 14) :
    fsBound r Q err (prefixBudget (.done o)) = fsBound r Q err := by
  rw [prefixBudget_done, show prefixBlocks o.pre = 0 by unfold prefixBlocks Duplex.blockWords; omega]

/-- **Named hypothesis.** The opening at a duplex permutation, including
straight-line extraction and verifier completion, under the three
`RbrPremises`. The prefix cost depends on the strategy's output. -/
def RbrFiatShamir (r : Row) (Q : Nat) : Prop :=
  ∀ (St : (Nat → GF2_64) → List (Claim E) → OpTx → Bool) (err : Nat → Frac),
    RbrPremises r St err →
    ∀ A : Strategy Output, A.Within Q → permFrac (FsEvent r A) ≤ fsBound r Q err (prefixBudget A)

theorem ite_true' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_false' {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem ofDiv_le_one (a b : Nat) (h : a ≤ b) : Frac.ofDiv a b ≤ 1 := by
  unfold Frac.ofDiv
  split
  · show a * 1 ≤ 1 * b; omega
  · exact Frac.le_refl _

theorem ofDiv_le_mk (n d a b : Nat) (hb : 0 < b) (hd : 0 < d) (h : n * b ≤ a * d) :
    Frac.ofDiv n d ≤ ⟨a, b, hb⟩ := by
  unfold Frac.ofDiv
  simp only [hd, ↓reduceDIte]
  exact h

/-- **The transform's premises are met together**, at every row: the state "a full transcript the
oracle verifier accepts" with error `1` in every round. -/
theorem rbrPremises_sat (r : Row) :
    RbrPremises r (fun x0 claims tx => decide (tx.length = openRounds r) && iopAccepts r x0 claims tx)
      (fun _ => 1) := by
  refine ⟨fun _ _ _ => ?_, fun _ _ tx hl ha => by simp [hl, ha], fun _ _ _ _ _ _ _ => ?_⟩
  · simp [openRounds]
  · exact ofDiv_le_one _ _ (List.length_filter_le _ _)

/-! ## The round hypotheses on the oracle protocol -/

/-- The fold rounds of a transcript: rounds `1 .. totalFolds`, each message with its coin pair. -/
def foldPart (r : Row) (tx : OpTx) : List (OpMsg × (E × E)) :=
  ((tx.drop 1).take (totalFolds r)).map fun e => (e.1, e.2.toPair)

/-- Stage `s`'s oracle read from a fold transcript (the round after stage `s - 1`'s folds). -/
def foldOracles (r : Row) (ftx : List (OpMsg × (E × E))) : Oracles :=
  fun s => (ftx.getD (r.folds.take s).sum (noOpMsg, (zero, zero))).1.2 s

/-- The oracle protocol's query check on a fold transcript (the `accQ` of `FoldRoundSound`). -/
def iopFoldAcc (r : Row) (x0 : Nat → GF2_64) (ftx : List (OpMsg × (E × E))) (fin : List E)
    (qIdx : List Nat) : Bool :=
  iopQueries r x0 (foldOracles r ftx) (ftx.map Prod.snd) fin qIdx

/-- **The decoding list.** `ws` are the words close to `x0` (each, and every
close word agrees with one of them on the table), at most `listBound` of them (`[CWYZ26]` Lemma 3.2,
the first clause of `CWYZ26_AffineBaseFoldSound`). -/
def ListDecodes (r : Row) (x0 : Nat → GF2_64) (ws : List (Nat → GF2_64)) : Prop :=
  ws.length ≤ r.shape.listBound ∧ (∀ w ∈ ws, Close r x0 w) ∧
    ∀ m, Close r x0 m → ∃ w ∈ ws, ∀ y, y < 2 ^ wordVars r → w y = m y

/-! ## The state function -/

/-- The pair coins after round `0`. -/
def pairCoins (tx : OpTx) : List (E × E) := (tx.drop 1).map (·.2.toPair)

/-- After the ring switch and the sum-check rounds so far: the column checks pass and the
sum-check's claim is some member's true partial sum. -/
def liveSC (r : Row) (claims : List (Claim E)) (members : List (BinPcsMember bin320)) (tx : OpTx) : Bool :=
  let pf := mergedProof r tx
  let ηα := (coinAt tx 0).toPair
  colsOk claims pf && members.any fun m =>
    decide (claimGo pf (totalFolds r) 0 (sigmaOf pf claims.length ηα.1 ηα.2) (pairCoins tx) =
      m.Tsum ηα.1 ηα.2 (pairCoins tx))

/-- **The opening's state function.** False on the empty transcript and for claims the verifier
refuses; through the sum-check rounds, `liveSC` or the fold rounds bad; at the end, the oracle
verifier's accept. -/
def openStateFs (r : Row) (claims : List (Claim E)) (members : List (BinPcsMember bin320))
    (bad : List (OpMsg × (E × E)) → Bool) (x0 : Nat → GF2_64) : OpTx → Bool
  | [] => false
  | tx@(_ :: _) => !claimsBad r claims &&
    (if tx.length ≤ 1 + wordVars r then liveSC r claims members tx || bad (foldPart r tx)
     else iopAccepts r x0 claims tx)

/-- The per-round errors, `L` the list bound and `N j` fold round `j`'s numerator: round `0`,
`L (1023 + 319) / q`; a fold round, `(2 L q + N j) / q^2`; a tail round, `2 L / q`; the query
round, `(agreement / 2^20)^queries / 2^powBits`. -/
def errOf (r : Row) (N : Nat → Nat) (i : Nat) : Frac :=
  if i = 0 then ⟨r.shape.listBound * 1342, 2 ^ 320, Nat.pow_pos (by decide)⟩
  else if i ≤ totalFolds r then
    ⟨r.shape.listBound * 2 * 2 ^ 320 + N (i - 1), 2 ^ 640, Nat.pow_pos (by decide)⟩
  else if i ≤ wordVars r then ⟨r.shape.listBound * 2, 2 ^ 320, Nat.pow_pos (by decide)⟩
  else ⟨r.agreement ^ r.queries, 2 ^ r.powBits * (2 ^ 20) ^ r.queries,
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))⟩

/-! ## Transcript facts -/

theorem msgAt_eq_map (tx : OpTx) (i : Nat) : msgAt tx i = (tx.map Prod.fst).getD i noOpMsg := by
  unfold msgAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tx[i]? <;> rfl

theorem mergedProof_congr (r : Row) (tx tx' : OpTx) (h : tx.map Prod.fst = tx'.map Prod.fst) :
    mergedProof r tx = mergedProof r tx' := by
  unfold mergedProof
  simp only [msgAt_eq_map, h]

theorem getD_append_lt {α : Type} (l l' : List α) (d : α) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem msgAt_append (pref l : OpTx) (i : Nat) (h : i < pref.length) :
    msgAt (pref ++ l) i = msgAt pref i := by
  unfold msgAt; rw [getD_append_lt _ _ _ _ h]

theorem coinAt_append (pref l : OpTx) (i : Nat) (h : i < pref.length) :
    coinAt (pref ++ l) i = coinAt pref i := by
  unfold coinAt; rw [getD_append_lt _ _ _ _ h]

theorem pairCoins_snoc (pref : OpTx) (e : OpMsg × OpCoin) (h : 1 ≤ pref.length) :
    pairCoins (pref ++ [e]) = pairCoins pref ++ [e.2.toPair] := by
  unfold pairCoins
  rw [List.drop_append_of_le_length h, List.map_append]
  rfl

theorem length_pairCoins (tx : OpTx) : (pairCoins tx).length = tx.length - 1 := by
  simp [pairCoins]

theorem foldPart_snoc_lt (r : Row) (pref : OpTx) (e : OpMsg × OpCoin) (h1 : 1 ≤ pref.length)
    (h : pref.length ≤ totalFolds r) :
    foldPart r (pref ++ [e]) = foldPart r pref ++ [(e.1, e.2.toPair)] := by
  unfold foldPart
  rw [List.drop_append_of_le_length h1, List.take_append,
    List.take_of_length_le (l := pref.drop 1) (by simp; omega)]
  rw [List.take_of_length_le (l := [e]) (by simp; omega), List.map_append]
  rfl

theorem foldPart_snoc_ge (r : Row) (pref : OpTx) (e : OpMsg × OpCoin)
    (h : totalFolds r + 1 ≤ pref.length) : foldPart r (pref ++ [e]) = foldPart r pref := by
  unfold foldPart
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem length_foldPart (r : Row) (tx : OpTx) :
    (foldPart r tx).length = min (tx.length - 1) (totalFolds r) := by
  simp [foldPart, Nat.min_comm]

theorem foldPart_nil (r : Row) (e : OpMsg × OpCoin) : foldPart r [e] = [] := by
  simp [foldPart]

theorem claimGo_congr (pf pf' : Proof) (tf : Nat) :
    ∀ (xs : List (E × E)) (i : Nat) (c : E),
      (∀ j, i ≤ j → j < i + xs.length →
        pf.sumcheck.getD j (zero, zero) = pf'.sumcheck.getD j (zero, zero) ∧
        pf.terms.getD j (zero, zero) = pf'.terms.getD j (zero, zero)) →
      claimGo pf tf i c xs = claimGo pf' tf i c xs
  | [], _, _, _ => rfl
  | x :: xs, i, c, h => by
    obtain ⟨h1, h2⟩ := h i (Nat.le_refl _) (by simp)
    simp only [claimGo, h1, h2]
    exact claimGo_congr pf pf' tf xs (i + 1) _ fun j hj hj' => h j (by omega) (by simp at hj' ⊢; omega)

theorem getD_map_range {α : Type} (n : Nat) (F : Nat → α) (d : α) (j : Nat) (h : j < n) :
    ((List.range n).map F).getD j d = F j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The proof the rounds of a prefix have read agrees with the one an extension has read on
everything the prefix's sum-check rounds use. -/
theorem mergedProof_snoc_agree (r : Row) (pref : OpTx) (e : OpMsg × OpCoin) (h1 : 1 ≤ pref.length)
    (hw : pref.length - 1 ≤ wordVars r) :
    (mergedProof r (pref ++ [e])).lanes = (mergedProof r pref).lanes ∧
    ∀ j, j < pref.length - 1 →
      (mergedProof r (pref ++ [e])).sumcheck.getD j (zero, zero) =
        (mergedProof r pref).sumcheck.getD j (zero, zero) ∧
      (mergedProof r (pref ++ [e])).terms.getD j (zero, zero) =
        (mergedProof r pref).terms.getD j (zero, zero) := by
  refine ⟨?_, fun j hj => ⟨?_, ?_⟩⟩
  · show (msgAt (pref ++ [e]) 0).1.lanes = (msgAt pref 0).1.lanes
    rw [msgAt_append _ _ _ (by omega)]
  · show ((List.range (wordVars r)).map _).getD j _ = ((List.range (wordVars r)).map _).getD j _
    rw [getD_map_range _ _ _ _ (by omega), getD_map_range _ _ _ _ (by omega),
      msgAt_append _ _ _ (by omega)]
  · show ((List.range (totalFolds r)).map _).getD j _ = ((List.range (totalFolds r)).map _).getD j _
    by_cases hj' : j < totalFolds r
    · rw [getD_map_range _ _ _ _ hj', getD_map_range _ _ _ _ hj', msgAt_append _ _ _ (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]

theorem sigmaOf_lanes (pf pf' : Proof) (h : pf.lanes = pf'.lanes) (K : Nat) (η α : E) :
    sigmaOf pf K η α = sigmaOf pf' K η α := by
  unfold sigmaOf laneEvalsOf; rw [h]

theorem colsOk_lanes (claims : List (Claim E)) (pf pf' : Proof) (h : pf.lanes = pf'.lanes) :
    colsOk claims pf = colsOk claims pf' := by
  unfold colsOk laneEvalsOf; rw [h]

/-! ## Counting -/

theorem length_filter_map' {α β : Type} (L : List α) (f : α → β) (P : β → Bool) :
    ((L.map f).filter P).length = (L.filter (P ∘ f)).length := by
  rw [List.filter_map, List.length_map]

theorem count_pairs_indep {A : Type} (S T : List A) (z : A) (P : A × A → Bool)
    (h : ∀ a b, P (a, b) = P (a, z)) :
    ((coinPairs S T).filter P).length = T.length * (S.filter fun a => P (a, z)).length := by
  induction S with
  | nil => simp [coinPairs]
  | cons a S ih =>
    have hc : coinPairs (a :: S) T = T.map (fun b => (a, b)) ++ coinPairs S T := by
      unfold coinPairs; exact List.flatMap_cons
    rw [hc, List.filter_append, List.length_append, ih, length_filter_map']
    cases hz : P (a, z) with
    | true =>
      rw [List.filter_eq_self.mpr fun b _ => by simp only [Function.comp]; rw [h, hz]]
      simp only [List.filter_cons, hz, ↓reduceIte, List.length_cons, Nat.mul_succ]
      omega
    | false =>
      rw [List.filter_eq_nil_iff.mpr fun b _ => by simp only [Function.comp]; rw [h, hz]; decide]
      simp only [List.filter_cons, hz, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]

theorem count_prod {A B : Type} (S : List A) (T : List B) (p1 : A → Bool) (p2 : B → Bool) :
    ((coinPairs S T).filter fun c => p1 c.1 && p2 c.2).length =
      (S.filter p1).length * (T.filter p2).length := by
  induction S with
  | nil => simp [coinPairs]
  | cons a S ih =>
    have hc : coinPairs (a :: S) T = T.map (fun b => (a, b)) ++ coinPairs S T := by
      unfold coinPairs; exact List.flatMap_cons
    rw [hc, List.filter_append, List.length_append, ih, length_filter_map']
    cases hp : p1 a with
    | true =>
      rw [List.filter_cons_of_pos hp, List.length_cons, Nat.succ_mul]
      have : (T.filter ((fun c : A × B => p1 c.1 && p2 c.2) ∘ fun b => (a, b))) = T.filter p2 :=
        List.filter_congr fun b _ => by simp [hp]
      rw [this]; omega
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide),
        List.filter_eq_nil_iff.mpr fun b _ => by simp [hp]]
      simp

theorem count_mod (b : Nat) (hb : 0 < b) : ∀ a : Nat,
    ((List.range (a * b)).filter fun w => decide (w % b = 0)).length = a
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, count_mod b hb a,
      length_filter_map']
    have : ((List.range b).filter ((fun w => decide (w % b = 0)) ∘ (a * b + ·))) = [0] := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [List.range_succ_eq_map, List.filter_cons_of_pos (by simp),
        List.filter_eq_nil_iff.mpr fun j hj => by
          simp only [List.mem_map, List.mem_range] at hj
          obtain ⟨i, hi, rfl⟩ := hj
          simp only [Function.comp, Nat.mul_add_mod', decide_eq_true_eq]
          rw [Nat.mod_eq_of_lt (by omega)]; omega]
    rw [this]; rfl

theorem count_pow_word (pb : Nat) (hpb : pb ≤ 64) :
    ((List.range (2 ^ 64)).filter fun w => decide (w % 2 ^ pb = 0)).length = 2 ^ (64 - pb) := by
  have h : 2 ^ 64 = 2 ^ (64 - pb) * 2 ^ pb := by rw [← Nat.pow_add]; congr 1; omega
  rw [h]; exact count_mod _ (Nat.two_pow_pos pb) _

theorem ofDiv_zero_le (d : Nat) (hd : 0 < d) (x : Frac) : Frac.ofDiv 0 d ≤ x := by
  unfold Frac.ofDiv; simp only [hd, ↓reduceDIte]; show 0 * x.den ≤ x.num * d; simp

/-! ## Shapes and claims the verifier accepts -/

theorem shape_facts (r : Row) (hr : r.shapeOk = true) :
    r.folds.sum + r.finalVars = wordVars r ∧ 6 ≤ r.finalVars ∧ r.finalVars < wordVars r ∧
      r.powBits ≤ 63 ∧ (∀ k ∈ r.folds, 1 ≤ k) ∧ 7 ≤ r.bitVars ∧
      totalFolds r + r.finalVars = wordVars r := by
  unfold Row.shapeOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hr
  have hw : wordVars r = r.bitVars - 6 := rfl
  have hw' : Row.wordVars r = r.bitVars - 6 := rfl
  have htf : totalFolds r = wordVars r - r.finalVars := rfl
  refine ⟨by rw [hw]; rw [hw'] at hr; omega, by omega, by rw [hw]; omega, by omega,
    fun k hk => (hr.1.1.1.2 k hk).1, by omega, by rw [htf, hw]; omega⟩

/-! ## Constructing the list on a row passing the proximity calculation -/

section Decoding

open Dsig.ConcreteSecurity.BinPcsAffine
open Dsig.Spine.OpeningExtract (codeword0 fiberWidth)
open Dsig.Spine.OpeningJohnson

private def threshold (r : Row) : Nat :=
  ceilDiv (r.agreement * 2 ^ d0 r) (2 ^ agreementBits) -
    (2 ^ (wordVars r - r.finalVars + 1) - 2)

private theorem list_calculation (r : Row) (hp : r.shape.proximity.isSome = true) :
    johnsonList (2 ^ d0 r) (threshold r) (2 ^ wordVars r) = some r.shape.listBound := by
  unfold BinPcsShape.listBound
  unfold BinPcsShape.proximity proximity at hp ⊢
  split at hp <;> try contradiction
  rename_i h
  rw [ite_false' h]
  cases hl : listBound? r.shape.wordVars r.shape.logInvRate r.shape.finalVars r.shape.agreement with
  | none => rw [hl] at hp; cases hp
  | some l =>
    rw [hl] at hp
    cases hm : mcaSum r.shape.wordVars r.shape.logInvRate r.shape.finalVars r.shape.agreement
        r.shape.mcaM r.shape.mcaD with
    | none => rw [hm] at hp; cases hp
    | some m =>
      unfold listBound? at hl
      dsimp only at hl
      split at hl
      · contradiction
      · exact hl

private def matchesAt (r : Row) (x w : Nat → GF2_64) (i : Nat) : Bool :=
  (codeword0 r w).getD i zero == ofLimb0 (x i)

private theorem d0_lt (r : Row) (hr : r.shapeOk = true) : d0 r < 64 := by
    have d : d0 r = r.bitVars - 6 + r.logInvRate := rfl
    unfold Row.shapeOk at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    omega

private theorem size_fibers (r : Row) (hr : r.shapeOk = true) :
    r.shape.numFibers * fiberWidth r = 2 ^ d0 r := by
  have hw : r.folds.headD 0 ≤ d0 r := by
    have hs := (shape_facts r hr).1
    have hd : d0 r = wordVars r + r.logInvRate := rfl
    cases h : r.folds with
    | nil => simp
    | cons a l => rw [h, List.sum_cons] at hs; simp only [List.headD_cons]; omega
  change 2 ^ (d0 r - r.folds.headD 0) * 2 ^ r.folds.headD 0 = _
  rw [← Nat.pow_add, Nat.sub_add_cancel hw]

/-- Every message is in its own decoding ball. Read back the base-field
limb of the actual encoder. No condition on the unused tail of w. -/
theorem close_encode (r : Row) (hr : r.shapeOk = true) (ha : r.agreement ≤ 2 ^ 20)
    (w : Nat → GF2_64) :
    Close r (fun i => ((codeword0 r w).getD i zero).1.headD zero) w := by
  obtain ⟨p, _, hp⟩ := OpeningDistance.codeword0_poly r (d0_lt r hr) w
  unfold Close
  dsimp only
  rw [List.countP_eq_length.mpr ?_, List.length_range, Nat.mul_comm r.agreement]
  · exact Nat.mul_le_mul_left _ ha
  intro q hq
  apply List.all_eq_true.mpr
  intro j hj
  have hl : q * fiberWidth r + j < 2 ^ d0 r := by
    rw [← size_fibers r hr]
    have h := Nat.mul_le_mul_right (fiberWidth r) (List.mem_range.mp hq)
    rw [Nat.succ_mul] at h
    have := List.mem_range.mp hj
    omega
  rw [hp _ hl, beq_iff_eq]
  rfl

/-- Matching whole fibers, weighted by their width, occupy strictly fewer
positions than the number of packed input words. -/
theorem codeword0_fibers (r : Row) (hr : r.shapeOk = true) (w v : Nat → GF2_64)
    (hne : ¬ ∀ i < 2 ^ wordVars r, w i = v i) :
    (List.range r.shape.numFibers).countP (fun q =>
      (List.range (fiberWidth r)).all fun j =>
        (codeword0 r w).getD (q * fiberWidth r + j) zero ==
        (codeword0 r v).getD (q * fiberWidth r + j) zero) * fiberWidth r < 2 ^ wordVars r := by
  have hd := d0_lt r hr
  have h := countFibers (fiberWidth r) (fun i =>
    (codeword0 r w).getD i zero == (codeword0 r v).getD i zero) r.shape.numFibers
  rw [size_fibers r hr] at h
  exact Nat.lt_of_le_of_lt h (OpeningDistance.codeword0_distance r hd w v hne)

/-- A close word meets the level-zero threshold even before the loss
allowance. Count points because the calculator's denominator is 2^d0. -/
private theorem close_points (r : Row) (hr : r.shapeOk = true) (x w : Nat → GF2_64)
    (hc : Close r x w) :
    threshold r ≤ (List.range (2 ^ d0 r)).countP (matchesAt r x w) := by
  have size := size_fibers r hr
  have h := Nat.mul_le_mul_right (fiberWidth r) hc
  have t := countFibers (fiberWidth r) (matchesAt r x w) r.shape.numFibers
  rw [size] at t
  rw [Nat.mul_assoc r.agreement, size, Nat.mul_right_comm] at h
  have hle := Nat.le_trans h (Nat.mul_le_mul_right (2 ^ 20) t)
  unfold threshold ceilDiv agreementBits
  omega

/-- Restrict only the irrelevant tail. Without this normalization there
would be infinitely many representatives of a single packed table. -/
private def canon (r : Row) (w : Nat → GF2_64) (i : Nat) : GF2_64 :=
  if i < 2 ^ wordVars r then w i else zero

private theorem canon_close (r : Row) (x w : Nat → GF2_64) (h : Close r x w) :
    Close r x (canon r w) := by
  have he : codeword0 r (canon r w) = codeword0 r w := by
    have same : ((List.range (2 ^ wordVars r)).map fun i => (ofLimb0 (canon r w i) : E)) =
        ((List.range (2 ^ wordVars r)).map fun i => (ofLimb0 (w i) : E)) :=
      List.map_congr_left fun i hi => by rw [canon, ite_true' (List.mem_range.mp hi)]
    simp only [codeword0, same]
  unfold Close
  rw [he]; exact h

theorem exists_listDecodes (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (x : Nat → GF2_64) :
    ∃ ws, ListDecodes r x ws := by
  have hd := d0_lt r hr
  let X := { w : Nat → GF2_64 // Close r x w ∧ canon r w = w }
  have pair : ∀ a b : X, a ≠ b → (List.range (2 ^ d0 r)).countP
      (fun i => matchesAt r x a.val i && matchesAt r x b.val i) ≤ 2 ^ wordVars r := by
    intro a b ne
    have hne : ¬ ∀ i < 2 ^ wordVars r, a.val i = b.val i := by
      intro eq
      apply ne
      apply Subtype.ext
      rw [← a.property.2, ← b.property.2]
      funext i
      unfold canon
      split
      · exact eq i ‹_›
      · rfl
    refine Nat.le_trans (List.countP_mono_left ?_)
      (Nat.le_of_lt (OpeningDistance.codeword0_distance r hd a.val b.val hne))
    intro i _ h
    simp only [matchesAt, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact h.1.trans h.2.symm
  obtain ⟨xs, len, cover⟩ := setSystem (fun a : X => matchesAt r x a.val)
    (fun a => close_points r hr x _ a.property.1) pair (list_calculation r hp)
  refine ⟨xs.map Subtype.val, by simpa using len, ?_, ?_⟩
  · intro w hw
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
    exact a.property.1
  · intro w hw
    let a : X := ⟨canon r w, canon_close r x w hw, by funext i; by_cases hi : i < 2 ^ wordVars r <;> simp [canon, hi]⟩
    exact ⟨a.val, List.mem_map.mpr ⟨a, cover a, rfl⟩, fun i hi => by
      change canon r w i = w i
      rw [canon, ite_true' hi]⟩

noncomputable def closeWords (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (x : Nat → GF2_64) : List (Nat → GF2_64) :=
  Classical.choose (exists_listDecodes r hr hp x)

theorem closeWords_decodes (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (x : Nat → GF2_64) :
    ListDecodes r x (closeWords r hr hp x) :=
  Classical.choose_spec (exists_listDecodes r hr hp x)

end Decoding

theorem claims_facts (r : Row) (claims : List (Claim E)) (h : claimsBad r claims = false) :
    claims.length ≤ 1024 ∧ ∀ cl ∈ claims, cl.1.length = r.bitVars := by
  simp only [claimsBad, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false,
    bne_eq_false_iff_eq, Bool.not_eq_true] at h
  refine ⟨by omega, fun cl hcl => ?_⟩
  have := h.2 cl hcl
  simpa using this

/-! ## The query check on the fold rounds' oracles -/

theorem iopQueryGo_congr (tws : Subspaces) (fc : Array (E × E)) (fcw : Array E) (o o' : Oracles) :
    ∀ (ks : List Nat) (s step pos : Nat) (v : E),
      (∀ s', s ≤ s' → s' < s + ks.length → o s' = o' s') →
      iopQueryGo tws fc o fcw ks s step pos v = iopQueryGo tws fc o' fcw ks s step pos v
  | [], _, _, _, _, _ => rfl
  | k :: ks, s, step, pos, v, h => by
    simp only [iopQueryGo]
    rw [h s (Nat.le_refl _) (by simp)]
    rw [iopQueryGo_congr tws fc fcw o o' ks (s + 1) (step + k) (pos >>> k) _
      fun s' h1 h2 => h s' (by omega) (by simp at h2 ⊢; omega)]

theorem iopQueries_congr (r : Row) (x0 : Nat → GF2_64) (o o' : Oracles) (rFold : List (E × E))
    (fin : List E) (qs : List Nat) (h : ∀ s, 1 ≤ s → s < r.folds.length → o s = o' s) :
    iopQueries r x0 o rFold fin qs = iopQueries r x0 o' rFold fin qs := by
  unfold iopQueries iopQuery
  congr 1
  funext q
  apply iopQueryGo_congr
  intro s' h1 h2
  apply h s' h1
  simp only [List.length_tail] at h2
  omega

theorem take_sum_lt (folds : List Nat) (hpos : ∀ k ∈ folds, 1 ≤ k) (s : Nat) (hs : s < folds.length) :
    (folds.take s).sum < folds.sum := by
  have h := List.take_append_drop s folds
  have hsum : (folds.take s).sum + (folds.drop s).sum = folds.sum := by
    rw [← List.sum_append, h]
  rw [List.drop_eq_getElem_cons hs, List.sum_cons] at hsum
  have := hpos _ (List.getElem_mem hs)
  omega

/-- The oracles a full transcript's rounds read are the fold rounds' (`foldOracles`), at every
stage the queries read. -/
theorem mergedOracles_foldOracles (r : Row) (hr : r.shapeOk = true) (pref : OpTx)
    (e : OpMsg × OpCoin) (hlen : pref.length = 1 + wordVars r) (s : Nat) (hs : s < r.folds.length) :
    mergedOracles r (pref ++ [e]) s = foldOracles r (foldPart r pref) s := by
  obtain ⟨hsum, hfv, _, _, hpos, _, htf⟩ := shape_facts r hr
  have hJ : (r.folds.take s).sum < totalFolds r := by
    have := take_sum_lt r.folds hpos s hs; omega
  unfold mergedOracles foldOracles stageRound foldPart
  rw [msgAt_append _ _ _ (by omega)]
  unfold msgAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_take_of_lt hJ, List.getElem?_drop, Nat.add_comm 1]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem rs_eq_pairCoins (r : Row) (pref : OpTx) (e : OpMsg × OpCoin)
    (hlen : pref.length = 1 + wordVars r) :
    (coinsOf r (pref ++ [e])).rs = pairCoins pref := by
  show (List.range (wordVars r)).map (fun i => (coinAt (pref ++ [e]) (1 + i)).toPair) = _
  apply List.ext_getElem (by simp [length_pairCoins]; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, pairCoins, List.getElem_drop]
  rw [coinAt_append _ _ _ (by simp at h1; omega)]
  unfold coinAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega)]
  rfl

theorem foldPart_snd (r : Row) (pref : OpTx) :
    (foldPart r pref).map Prod.snd = (pairCoins pref).take (totalFolds r) := by
  simp [foldPart, pairCoins, List.map_take, Function.comp_def]

/-! ## The flip bounds -/

/-- One member's sum-check round: from a claim that is not the member's partial sum, at most
`2 q` of the `q^2` coin pairs make the next claim the member's. -/
theorem flip_member (r : Row) (claims : List (Claim E)) (fe : List E → List E → E)
    (we : E → E → List E → E) (m : (BinPcsMember bin320)) (hm : m.Honest r.shape claims none fe we)
    (pref : OpTx) (h1 : 1 ≤ pref.length) (hj : pref.length - 1 < wordVars r) (msg : OpMsg)
    (hdead : claimGo (mergedProof r pref) (totalFolds r) 0
        (sigmaOf (mergedProof r pref) claims.length (coinAt pref 0).toPair.1 (coinAt pref 0).toPair.2)
        (pairCoins pref) ≠
      m.Tsum (coinAt pref 0).toPair.1 (coinAt pref 0).toPair.2 (pairCoins pref)) :
    let pf' := mergedProof r (pref ++ [(msg, OpCoin.pair (zero, zero))])
    let η := (coinAt pref 0).toPair.1
    let α := (coinAt pref 0).toPair.2
    ((coinPairs BinExt320.elems BinExt320.elems).filter fun x =>
      decide (claimGo pf' (totalFolds r) 0 (sigmaOf pf' claims.length η α) (pairCoins pref ++ [x]) =
        m.Tsum η α (pairCoins pref ++ [x]))).length ≤ 2 * BinExt320.elems.length := by
  intro pf' η α
  let pf := mergedProof r pref
  let rs := pairCoins pref
  have hrs : rs.length = pref.length - 1 := length_pairCoins pref
  have hwv : wordVars r = r.shape.wordVars := rfl
  obtain ⟨hlanes, hagree⟩ := mergedProof_snoc_agree r pref (msg, OpCoin.pair (zero, zero)) h1 (by omega)
  have hsig : sigmaOf pf' claims.length η α = sigmaOf pf claims.length η α := sigmaOf_lanes _ _ hlanes _ _ _
  have hcg : claimGo pf' (totalFolds r) 0 (sigmaOf pf claims.length η α) rs =
      claimGo pf (totalFolds r) 0 (sigmaOf pf claims.length η α) rs :=
    claimGo_congr _ _ _ rs 0 _ fun j _ hj' => hagree j (by omega)
  obtain ⟨_, _, hQ, hE, hsum, hstep, _⟩ := hm
  let c := claimGo pf (totalFolds r) 0 (sigmaOf pf claims.length η α) rs
  let fold := decide (rs.length < totalFolds r)
  let q := qOf c (pf'.sumcheck.getD rs.length (zero, zero))
  let e := eOf (pf'.terms.getD rs.length (zero, zero))
  have hround := affine_round_agree_le BinExt320.elems BinExt320.nodup_elems fold q e
    (m.Q η α rs) (m.E η α rs) c (by simp [q, qOf]) (hQ η α rs (by omega))
    (fun _ => by simp [e, eOf]) (fun hf => hE η α rs (of_decide_eq_true hf)) (qOf_sum c _)
    (by rw [hsum η α rs (by omega)]; exact fun h => hdead h.symm)
  refine Nat.le_trans (Dsig.Piop.Twist.length_filter_mono _ _ _ fun x _ hx => ?_) hround
  have hx' := of_decide_eq_true hx
  rw [hsig, claimGo_snoc, hcg, hstep η α rs x (by omega)] at hx'
  simp only [Nat.zero_add] at hx'
  exact decide_eq_true hx'

theorem openStateFs_snoc (r : Row) (claims : List (Claim E)) (ms : List (BinPcsMember bin320))
    (bad : List (OpMsg × (E × E)) → Bool) (x0 : Nat → GF2_64) (pref : OpTx) (e : OpMsg × OpCoin) :
    openStateFs r claims ms bad x0 (pref ++ [e]) = (!claimsBad r claims &&
      (if (pref ++ [e]).length ≤ 1 + wordVars r then
        liveSC r claims ms (pref ++ [e]) || bad (foldPart r (pref ++ [e]))
       else iopAccepts r x0 claims (pref ++ [e]))) := by
  cases pref <;> rfl

/-- The sum-check's live coins, every member at once. -/
theorem live_count (r : Row) (claims : List (Claim E)) (members : List (BinPcsMember bin320))
    (hhon : ∀ m ∈ members, m.Honest r.shape claims none (finalEvalOf r.finalVars) (wEvalOf claims))
    (pref : OpTx) (h1 : 1 ≤ pref.length) (hj : pref.length - 1 < wordVars r)
    (hlive : liveSC r claims members pref = false) (msg : OpMsg) :
    ((coinPairs BinExt320.elems BinExt320.elems).filter fun x =>
        liveSC r claims members (pref ++ [(msg, OpCoin.pair x)])).length ≤
      members.length * (2 * 2 ^ 320) ∧
    (totalFolds r ≤ pref.length - 1 →
      (BinExt320.elems.filter fun a =>
        liveSC r claims members (pref ++ [(msg, OpCoin.pair (a, zero))])).length ≤ members.length * 2) := by
  let pf' := mergedProof r (pref ++ [(msg, OpCoin.pair (zero, zero))])
  let η := (coinAt pref 0).toPair.1
  let α := (coinAt pref 0).toPair.2
  have hpf : ∀ c, mergedProof r (pref ++ [(msg, c)]) = pf' := fun c =>
    mergedProof_congr _ _ _ (by simp)
  have hco : ∀ c, coinAt (pref ++ [(msg, c)]) 0 = coinAt pref 0 := fun c => coinAt_append _ _ _ (by omega)
  have hpc : ∀ x, pairCoins (pref ++ [(msg, OpCoin.pair x)]) = pairCoins pref ++ [x] := fun x =>
    pairCoins_snoc _ _ h1
  obtain ⟨hlanes, _⟩ := mergedProof_snoc_agree r pref (msg, OpCoin.pair (zero, zero)) h1 (by omega)
  have hSl : BinExt320.elems.length = 2 ^ 320 := BinExt320.length_elems
  -- The event, member by member.
  let ev : (BinPcsMember bin320) → E × E → Bool := fun m x =>
    decide (claimGo pf' (totalFolds r) 0 (sigmaOf pf' claims.length η α) (pairCoins pref ++ [x]) =
      m.Tsum η α (pairCoins pref ++ [x]))
  have hsub : ∀ x, liveSC r claims members (pref ++ [(msg, OpCoin.pair x)]) = true →
      members.any (fun m => ev m x) = true := by
    intro x hx
    simp only [liveSC, hpf, hco, hpc, Bool.and_eq_true] at hx
    exact hx.2
  by_cases hcols : colsOk claims (mergedProof r pref) = true
  · have hdead : ∀ m ∈ members, claimGo (mergedProof r pref) (totalFolds r) 0
        (sigmaOf (mergedProof r pref) claims.length η α) (pairCoins pref) ≠ m.Tsum η α (pairCoins pref) := by
      intro m hm heq
      have : liveSC r claims members pref = true := by
        simp only [liveSC, hcols, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
        exact ⟨m, hm, heq⟩
      rw [hlive] at this; cases this
    have hB : ∀ m ∈ members, ((coinPairs BinExt320.elems BinExt320.elems).filter (ev m)).length * 1 ≤
        2 * 2 ^ 320 := fun m hm => by
      rw [Nat.mul_one, ← hSl]
      exact flip_member r claims _ _ m (hhon m hm) pref h1 hj msg (hdead m hm)
    refine ⟨?_, fun ht => ?_⟩
    · have h := length_filter_any_mul_le (coinPairs BinExt320.elems BinExt320.elems) members ev 1
        (2 * 2 ^ 320) hB
      rw [Nat.mul_one] at h
      exact Nat.le_trans (Dsig.Piop.Twist.length_filter_mono _ _ _ fun x _ hx => hsub x hx) h
    · have hB' : ∀ m ∈ members, (BinExt320.elems.filter fun a => ev m (a, zero)).length * 1 ≤ 2 := by
        intro m hm
        obtain ⟨_, _, _, _, _, hstep, _⟩ := hhon m hm
        have hind : ∀ a b, ev m (a, b) = ev m (a, zero) := by
          intro a b
          have hnf : decide ((pairCoins pref).length < totalFolds r) = false := by
            rw [length_pairCoins]; exact decide_eq_false (by omega)
          have hnf' : decide ((pairCoins pref).length < r.shape.totalFolds) = false := hnf
          simp only [ev, claimGo_snoc, Nat.zero_add, hnf,
            hstep η α (pairCoins pref) _ (by rw [length_pairCoins]; exact hj), hnf']
          simp [affNext]
        have hc := count_pairs_indep BinExt320.elems BinExt320.elems zero (ev m) hind
        have hf := hB m hm
        rw [hc, Nat.mul_one, hSl] at hf
        rw [Nat.mul_one]
        have hpos : 0 < 2 ^ 320 := Nat.two_pow_pos 320
        exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm (2 ^ 320) 2]; exact hf) hpos
      have h := length_filter_any_mul_le BinExt320.elems members (fun m a => ev m (a, zero)) 1 2 hB'
      rw [Nat.mul_one] at h
      exact Nat.le_trans (Dsig.Piop.Twist.length_filter_mono _ _ _ fun a _ hx => hsub _ hx) h
  · have hfalse : ∀ x, liveSC r claims members (pref ++ [(msg, OpCoin.pair x)]) = false := by
      intro x
      simp only [liveSC, hpf, Bool.and_eq_false_iff]
      left
      rw [colsOk_lanes claims pf' (mergedProof r pref) (by rw [← hpf (OpCoin.pair (zero, zero))]; exact hlanes)]
      simpa using hcols
    refine ⟨?_, fun _ => ?_⟩
    · rw [List.filter_eq_nil_iff.mpr fun x _ => by rw [hfalse]; decide]; exact Nat.zero_le _
    · rw [List.filter_eq_nil_iff.mpr fun x _ => by rw [hfalse]; decide]; exact Nat.zero_le _

theorem coinAt_last (pref : OpTx) (e : OpMsg × OpCoin) : coinAt (pref ++ [e]) pref.length = e.2 := by
  unfold coinAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- **The query round.** From a prefix of all the pair rounds on which no member is live and the
fold rounds are not bad, the query coins `(w, qs)` the oracle verifier accepts number at most
`2^(64 - powBits) (agreement / 2^20)^queries D^queries`, `D` the stage-`0` fibers. -/
theorem query_count (r : Row) (hr : r.shapeOk = true) (N : Nat → Nat)
    (mem : (Nat → GF2_64) → List (Claim E) → (BinPcsMember bin320))
    (fold : (Nat → GF2_64) → List (E × E) → List E) (hmem : HonestMembers r mem fold)
    (x0 : Nat → GF2_64) (claims : List (Claim E)) (hcb : claimsBad r claims = false)
    (ws : List (Nat → GF2_64)) (bad : List (OpMsg × (E × E)) → Bool)
    (goodFib : List (OpMsg × (E × E)) → List E → Nat → Bool)
    (hfr : FoldRoundSound r.shape N (ws.map fold) (iopFoldAcc r x0) bad goodFib)
    (hqr : QueryRoundSound r.shape (ws.map fold) bad goodFib)
    (pref : OpTx) (hlen : pref.length = 1 + wordVars r)
    (hlive : liveSC r claims (ws.map fun w => mem w claims) pref = false)
    (hbad : bad (foldPart r pref) = false) (msg : OpMsg) :
    ((coinPairs (List.range (2 ^ 64)) (words r.shape.numFibers r.queries)).filter fun wq =>
        iopAccepts r x0 claims (pref ++ [(msg, OpCoin.query wq.1 wq.2)])).length *
      (2 ^ r.powBits * (2 ^ 20) ^ r.queries) ≤
    r.agreement ^ r.queries * (2 ^ 64 * r.shape.numFibers ^ r.queries) := by
  obtain ⟨_, hfv, hfvw, hpb, _, hbits, htfw⟩ := shape_facts r hr
  obtain ⟨_, hclb⟩ := claims_facts r claims hcb
  have hclLen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars := fun cl hcl => by
    rw [hclb cl hcl]; show r.bitVars = 6 + (r.bitVars - 6); omega
  let members := ws.map fun w => mem w claims
  let fin := (msgAt pref (1 + totalFolds r)).1.final
  let ftx := foldPart r pref
  let G := goodFib ftx fin
  let rs := pairCoins pref
  let pf := mergedProof r pref
  let η := (coinAt pref 0).toPair.1
  let α := (coinAt pref 0).toPair.2
  have hrsl : rs.length = wordVars r := by rw [length_pairCoins]; omega
  have hftl : ftx.length = totalFolds r := by rw [length_foldPart]; omega
  have hfsnd : ftx.map Prod.snd = rs.take (totalFolds r) := foldPart_snd r pref
  -- What an accept at any query coin gives.
  have hacc : ∀ w qs, iopAccepts r x0 claims (pref ++ [(msg, OpCoin.query w qs)]) = true →
      (∀ tf ∈ ws.map fold, fin ≠ tf (ftx.map Prod.snd)) ∧ fin.length = 2 ^ r.finalVars + 1 ∧
      w % 2 ^ r.powBits = 0 ∧ iopFoldAcc r x0 ftx fin qs = true := by
    intro w qs h
    have hrs : (coinsOf r (pref ++ [(msg, OpCoin.query w qs)])).rs = rs := rs_eq_pairCoins r pref _ hlen
    have hlast : coinAt (pref ++ [(msg, OpCoin.query w qs)]) (1 + wordVars r) = OpCoin.query w qs := by
      rw [← hlen]; exact coinAt_last pref _
    have hη : coinAt (pref ++ [(msg, OpCoin.query w qs)]) 0 = coinAt pref 0 := coinAt_append _ _ _ (by omega)
    have hfin : (mergedProof r (pref ++ [(msg, OpCoin.query w qs)])).final = fin := by
      show (msgAt (pref ++ [(msg, OpCoin.query w qs)]) (1 + totalFolds r)).1.final = _
      rw [msgAt_append _ _ _ (by omega)]
    obtain ⟨hlanes, hagree⟩ := mergedProof_snoc_agree r pref (msg, OpCoin.query w qs) (by omega)
      (by omega)
    have hcg : claimGo (mergedProof r (pref ++ [(msg, OpCoin.query w qs)])) (totalFolds r) 0
        (sigmaOf (mergedProof r (pref ++ [(msg, OpCoin.query w qs)])) claims.length η α) rs =
        claimGo pf (totalFolds r) 0 (sigmaOf pf claims.length η α) rs := by
      rw [sigmaOf_lanes _ _ hlanes]
      exact claimGo_congr _ _ _ rs 0 _ fun j _ hj => hagree j (by omega)
    unfold iopAccepts at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hfl⟩, hcols⟩, hsc⟩, _⟩, hpow⟩, hq⟩ := h
    have hcoins : coinsOf r (pref ++ [(msg, OpCoin.query w qs)]) = ⟨η, α, rs, w, qs⟩ := by
      show (⟨(coinAt (pref ++ [(msg, OpCoin.query w qs)]) 0).toPair.1, (coinAt (pref ++ [(msg, OpCoin.query w qs)]) 0).toPair.2, (coinsOf r (pref ++ [(msg, OpCoin.query w qs)])).rs,
        (coinAt (pref ++ [(msg, OpCoin.query w qs)]) (1 + wordVars r)).powWord, (coinAt (pref ++ [(msg, OpCoin.query w qs)]) (1 + wordVars r)).qIdx⟩ : Coins) = _
      rw [hη, hrs, hlast]; rfl
    rw [hcoins] at hsc hpow hq
    rw [hfin] at hfl hq
    unfold sumcheckOk at hsc
    simp only [hfin] at hsc
    have hsc' := of_decide_eq_true hsc
    rw [hcg] at hsc'
    refine ⟨?_, hfl, hpow, ?_⟩
    · intro tf htf heq
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp htf
      have hcolsP : colsOk claims pf = true := by
        rw [colsOk_lanes claims pf (mergedProof r (pref ++ [(msg, OpCoin.query w qs)])) hlanes.symm]; exact hcols
      obtain ⟨hhon, _, hfold⟩ := hmem w' claims hclLen
      obtain ⟨_, hend, _, _, _, _, hfinal⟩ := hhon
      have hlive' : liveSC r claims members pref = true := by
        simp only [liveSC, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
        refine ⟨hcolsP, mem w' claims, List.mem_map.mpr ⟨w', hw', rfl⟩, ?_⟩
        rw [hfsnd] at heq
        rw [hsc', hend η α rs hrsl, ← hfinal rs hrsl, hfold, heq]
        rfl
      rw [hlive] at hlive'; cases hlive'
    · dsimp only at hq
      unfold iopFoldAcc
      rw [hfsnd, ← iopQueries_congr r x0 _ _ _ _ _ fun s _ hs =>
        mergedOracles_foldOracles r hr pref (msg, OpCoin.query w qs) hlen s hs]
      exact hq
  by_cases hex : ∃ wq ∈ coinPairs (List.range (2 ^ 64)) (words r.shape.numFibers r.queries),
      iopAccepts r x0 claims (pref ++ [(msg, OpCoin.query wq.1 wq.2)]) = true
  · obtain ⟨wq0, _, h0⟩ := hex
    obtain ⟨hnot, _, _, _⟩ := hacc wq0.1 wq0.2 h0
    have hsub := Dsig.Piop.Twist.length_filter_mono
      (coinPairs (List.range (2 ^ 64)) (words r.shape.numFibers r.queries)) _
      (fun wq => decide (wq.1 % 2 ^ r.powBits = 0) && wq.2.all G) fun wq _ hwq => by
        obtain ⟨_, _, hp, hacc'⟩ := hacc wq.1 wq.2 hwq
        have hall := hfr.2.2 ftx fin wq.2 hftl (hacc wq.1 wq.2 hwq).2.1 hnot hbad hacc'
        simp [hp, hall, G]
    replace hsub := Nat.le_trans hsub (Nat.le_of_eq (count_prod (List.range (2 ^ 64))
      (words r.shape.numFibers r.queries) (fun w => decide (w % 2 ^ r.powBits = 0))
      (fun qs : List Nat => qs.all G)))
    rw [count_pow_word _ (by omega)] at hsub
    have hgood := hqr ftx fin hftl hbad hnot
    have hq := fiber_queries_agreement_le r.shape.numFibers r.agreement r.queries G hgood
    rw [List.countP_eq_length_filter] at hq
    have h64 : 2 ^ (64 - r.powBits) * 2 ^ r.powBits = 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    calc _ ≤ (2 ^ (64 - r.powBits) * ((words r.shape.numFibers r.queries).filter fun w => w.all G).length) *
          (2 ^ r.powBits * (2 ^ 20) ^ r.queries) := Nat.mul_le_mul_right _ hsub
      _ = 2 ^ 64 * (((words r.shape.numFibers r.queries).filter fun w => w.all G).length *
            (2 ^ 20) ^ r.queries) := by rw [← h64]; ac_rfl
      _ ≤ 2 ^ 64 * (r.agreement ^ r.queries * r.shape.numFibers ^ r.queries) :=
          Nat.mul_le_mul_left _ hq
      _ = _ := by ac_rfl
  · rw [List.filter_eq_nil_iff.mpr fun wq hwq h => hex ⟨wq, hwq, h⟩]
    simp

/-- **The flip bound of every round** of `openStateFs`, for a false statement: from a prefix on
which the state is false, whatever the next message, at most an `errOf r N i` fraction of round
`i`'s coins makes it true. -/
theorem openStateFs_flip (r : Row) (hr : r.shapeOk = true) (N : Nat → Nat)
    (mem : (Nat → GF2_64) → List (Claim E) → (BinPcsMember bin320))
    (fold : (Nat → GF2_64) → List (E × E) → List E) (hmem : HonestMembers r mem fold)
    (x0 : Nat → GF2_64) (claims : List (Claim E)) (hF : FalseFor r x0 claims)
    (ws : List (Nat → GF2_64)) (bad : List (OpMsg × (E × E)) → Bool)
    (goodFib : List (OpMsg × (E × E)) → List E → Nat → Bool) (hws : ListDecodes r x0 ws)
    (hfr : FoldRoundSound r.shape N (ws.map fold) (iopFoldAcc r x0) bad goodFib)
    (hqr : QueryRoundSound r.shape (ws.map fold) bad goodFib)
    (pref : OpTx) (hpl : pref.length < openRounds r)
    (hdead : openStateFs r claims (ws.map fun w => mem w claims) bad x0 pref = false) (msg : OpMsg) :
    Frac.ofDiv ((coinSet r pref.length).filter fun c =>
        openStateFs r claims (ws.map fun w => mem w claims) bad x0 (pref ++ [(msg, c)])).length
      (coinSet r pref.length).length ≤ errOf r N pref.length := by
  obtain ⟨_, hfv, hfvw, hpb, _, hbits, htfw⟩ := shape_facts r hr
  have hol : openRounds r = wordVars r + 2 := rfl
  let members := ws.map fun w => mem w claims
  have hSl : BinExt320.elems.length = 2 ^ 320 := BinExt320.length_elems
  have hS2 : (coinPairs BinExt320.elems BinExt320.elems).length = 2 ^ 640 := by
    rw [length_coinPairs, hSl, ← Nat.pow_add]
  have hDpos : 0 < r.shape.numFibers := Nat.two_pow_pos _
  have hCpos : 0 < (coinSet r pref.length).length := by
    unfold coinSet
    split
    · rw [List.length_map, hS2]; exact Nat.two_pow_pos _
    · split
      · rw [List.length_map, hSl]; exact Nat.two_pow_pos _
      · rw [List.length_map, length_coinPairs, List.length_range, Dsig.ConcreteSecurity.length_words]
        exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hDpos)
  by_cases hcb : claimsBad r claims = true
  · rw [List.filter_eq_nil_iff.mpr fun c _ => by rw [openStateFs_snoc, hcb]; simp, List.length_nil]
    exact ofDiv_zero_le _ hCpos _
  have hcb' : claimsBad r claims = false := by simpa using hcb
  obtain ⟨hK, hclb⟩ := claims_facts r claims hcb'
  have hclLen : ∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars := fun cl hcl => by
    rw [hclb cl hcl]; show r.bitVars = 6 + (r.bitVars - 6); omega
  have hhon : ∀ m ∈ members, m.Honest r.shape claims none (finalEvalOf r.finalVars) (wEvalOf claims) := by
    intro m hm
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
    exact (hmem w claims hclLen).1
  have hfalse : ∀ m ∈ members, ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable m.wTable) := by
    intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    rw [(hmem w claims hclLen).2.1]
    exact hF w (hws.2.1 w hw)
  have hml : members.length ≤ r.shape.listBound := by
    show (ws.map _).length ≤ _; rw [List.length_map]; exact hws.1
  -- A false nonempty prefix through the pair rounds: no member live and the folds not bad.
  have hdead' : 1 ≤ pref.length → pref.length ≤ 1 + wordVars r →
      liveSC r claims members pref = false ∧ bad (foldPart r pref) = false := by
    intro h1 h2
    cases pref with
    | nil => simp at h1
    | cons a l =>
      simp only [openStateFs, hcb', Bool.not_false, Bool.true_and] at hdead
      rw [ite_true' h2] at hdead
      simpa using hdead
  have hevent : ∀ c, openStateFs r claims members bad x0 (pref ++ [(msg, c)]) = true →
      (pref.length + 1 ≤ 1 + wordVars r →
        liveSC r claims members (pref ++ [(msg, c)]) = true ∨ bad (foldPart r (pref ++ [(msg, c)])) = true) ∧
      (¬ pref.length + 1 ≤ 1 + wordVars r → iopAccepts r x0 claims (pref ++ [(msg, c)]) = true) := by
    intro c h
    rw [openStateFs_snoc, hcb'] at h
    simp only [List.length_append, List.length_singleton, Bool.not_false, Bool.true_and] at h
    refine ⟨fun hle => ?_, fun hle => ?_⟩
    · rw [ite_true' hle] at h; simpa using h
    · rw [ite_false' hle] at h; exact h
  rcases Nat.lt_or_ge pref.length 1 with h0 | h1
  · -- Round `0`: the ring switch.
    have hp : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp
    have hcs : coinSet r 0 = (coinPairs BinExt320.elems BinExt320.elems).map OpCoin.pair := by
      unfold coinSet; rw [ite_true' (Nat.zero_le _)]
    simp only [List.length_nil]
    rw [hcs, length_filter_map', List.length_map, hS2]
    unfold errOf; rw [ite_true' rfl]
    refine ofDiv_le_mk _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) ?_
    let pf0 := mergedProof r [(msg, OpCoin.pair (zero, zero))]
    have hfl := OpeningRbr.openState_flip r.shape claims hclLen members (finalEvalOf r.finalVars)
      (wEvalOf claims) hhon hfalse [] (by simp only [List.length_nil]; omega) rfl
      (laneEvalsOf pf0, (⟨[]⟩, ⟨[]⟩))
    simp only [List.nil_append, List.length_nil, OpeningRbr.openErr, ↓reduceIte] at hfl
    have hsub := Dsig.Piop.Twist.length_filter_mono (coinPairs BinExt320.elems BinExt320.elems) _
      (fun c => OpeningRbr.openState r.shape.totalFolds claims members
        ([] ++ [((laneEvalsOf pf0, (⟨[]⟩, ⟨[]⟩)), c)]))
      (fun x _ hx => by
        have h0 := (hevent (OpCoin.pair x) hx).1 (by simp only [List.length_nil]; omega)
        rw [List.nil_append, foldPart_nil, hfr.1] at h0
        have h : liveSC r claims members [(msg, OpCoin.pair x)] = true := by
          rcases h0 with h0 | h0
          · exact h0
          · cases h0
        have hpf : mergedProof r [(msg, OpCoin.pair x)] = pf0 := mergedProof_congr _ _ _ rfl
        simp only [liveSC, hpf, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨hc, m, hm, heq⟩ := h
        simp only [List.nil_append, OpeningRbr.openState, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
        refine ⟨hc, m, hm, ?_⟩
        have heq' : sigmaOf pf0 claims.length x.1 x.2 = m.Tsum x.1 x.2 [] := heq
        rw [sigmaOf_eq] at heq'
        exact congrArg some heq')
    have hc := Nat.le_trans hsub hfl
    have : members.length * ((claims.length - 1 + 319) * 2 ^ 320) ≤
        r.shape.listBound * 1342 * 2 ^ 320 := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hml (by omega))
    have h640 : (2 : Nat) ^ 640 = 2 ^ 320 * 2 ^ 320 := by rw [← Nat.pow_add]
    rw [h640, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hc this)
  rcases Nat.lt_or_ge (totalFolds r) pref.length with htf | htf
  · rcases Nat.lt_or_ge (wordVars r) pref.length with hwv | hwv
    · -- The query round.
      have hlen : pref.length = 1 + wordVars r := by omega
      obtain ⟨hlive, hbad⟩ := hdead' h1 (by omega)
      have hcs : coinSet r pref.length =
          (coinPairs (List.range (2 ^ 64)) (words r.shape.numFibers r.queries)).map
            fun wq => OpCoin.query wq.1 wq.2 := by
        unfold coinSet; rw [ite_false' (by omega), ite_false' (by omega)]
      rw [hcs, length_filter_map', List.length_map, length_coinPairs, List.length_range,
        Dsig.ConcreteSecurity.length_words]
      unfold errOf; rw [ite_false' (by omega), ite_false' (by omega), ite_false' (by omega)]
      refine ofDiv_le_mk _ _ _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos 20)))
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hDpos)) ?_
      have hq := query_count r hr N mem fold hmem x0 claims hcb' ws bad goodFib hfr hqr pref hlen
        hlive hbad msg
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Dsig.Piop.Twist.length_filter_mono _ _ _
        fun wq _ hwq => (hevent _ hwq).2 (by omega))) hq
    · -- A tail round.
      obtain ⟨hlive, hbad⟩ := hdead' h1 (by omega)
      have hcs : coinSet r pref.length = BinExt320.elems.map fun a => OpCoin.pair (a, zero) := by
        unfold coinSet; rw [ite_false' (by omega), ite_true' hwv]
      rw [hcs, length_filter_map', List.length_map, hSl]
      unfold errOf; rw [ite_false' (by omega), ite_false' (by omega), ite_true' hwv]
      refine ofDiv_le_mk _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) ?_
      have hlc := (live_count r claims members hhon pref h1 (by omega) hlive msg).2 (by omega)
      have hsub := Dsig.Piop.Twist.length_filter_mono BinExt320.elems
        (fun a => openStateFs r claims members bad x0 (pref ++ [(msg, OpCoin.pair (a, zero))]))
        (fun a => liveSC r claims members (pref ++ [(msg, OpCoin.pair (a, zero))])) (fun a _ ha => by
        have h := (hevent (OpCoin.pair (a, zero)) ha).1 (by omega)
        rw [foldPart_snoc_ge r pref _ (by omega), hbad] at h
        simpa using h)
      refine Nat.mul_le_mul_right _ (Nat.le_trans hsub (Nat.le_trans hlc ?_))
      exact Nat.mul_le_mul_right _ hml
  · -- A fold round.
    obtain ⟨hlive, hbad⟩ := hdead' h1 (by omega)
    have hcs : coinSet r pref.length = (coinPairs BinExt320.elems BinExt320.elems).map OpCoin.pair := by
      unfold coinSet; rw [ite_true' htf]
    rw [hcs, length_filter_map', List.length_map, hS2]
    unfold errOf; rw [ite_false' (by omega), ite_true' htf]
    refine ofDiv_le_mk _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) ?_
    have hlc := (live_count r claims members hhon pref h1 (by omega) hlive msg).1
    have hfl := hfr.2.1 (foldPart r pref)
      (by rw [length_foldPart]; show min _ _ < totalFolds r; omega) hbad msg
    rw [length_foldPart, show min (pref.length - 1) (totalFolds r) = pref.length - 1 by omega] at hfl
    have hsub := Dsig.Piop.Twist.length_filter_mono (coinPairs BinExt320.elems BinExt320.elems)
      (fun x => openStateFs r claims members bad x0 (pref ++ [(msg, OpCoin.pair x)]))
      (fun x => liveSC r claims members (pref ++ [(msg, OpCoin.pair x)]) ||
        bad (foldPart r pref ++ [(msg, x)])) (fun x _ hx => by
        have h := (hevent (OpCoin.pair x) hx).1 (by omega)
        rw [foldPart_snoc_lt r pref _ h1 htf] at h
        simpa [OpCoin.toPair] using h)
    have hor := length_filter_or_le (coinPairs BinExt320.elems BinExt320.elems)
      (fun x => liveSC r claims members (pref ++ [(msg, OpCoin.pair x)]))
      (fun x => bad (foldPart r pref ++ [(msg, x)]))
    refine Nat.mul_le_mul_right _ (Nat.le_trans hsub (Nat.le_trans hor (Nat.add_le_add ?_ hfl)))
    refine Nat.le_trans hlc ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hml

/-- **The opening at a random permutation.** At a row of valid shape, under the
transform hypothesis `RbrFiatShamir r Q` and, at every committed word `x0`, the list of its close
words within the bound (`ListDecodes`, `[CWYZ26]` Lemma 3.2) with the fold rounds and the query
round sound round by round (`FoldRoundSound`, `QueryRoundSound` at per-round numerators `N`, for
the final polynomials `pcs::open` sends, `OpeningHonest.deployedFold`):
every strategy within `Q` permutation queries outputs an accepted opening whose committed word
(read off its query log) is false for its claims on at most
`(Q + openRounds r) · max_i errOf r N i + 4 (Q + verifierCalls r + prefixBudget A)^2 / 2^(8 d)` of the permutations,
`d = r.target.digestBytes`.

The duplex transform `RbrFiatShamir` remains an assumption. The list follows from `closeWords_decodes`.
The remaining round hypotheses are `FoldRoundSound` — `[CWYZ26]` Theorem 4.10 per fold and the query-walk link, not in
the tree; `QueryRoundSound` — the agreement-set bound behind (4.13), not in the tree. The list
members' true sum-checks are every word's honest member with the deployed fold
`p_e + α p_o + β low(Y p_o)` (`OpeningHonest.honestMembers_deployed`); the ring switch, the
sum-check rounds and the grinding credit are proved here. -/
theorem opening_fs_sound (r : Row) (hr : r.shapeOk = true) (Q : Nat) (N : Nat → Nat)
    (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x0, ∃ ws bad goodFib, ListDecodes r x0 ws ∧
      FoldRoundSound r.shape N (ws.map (deployedFold r)) (iopFoldAcc r x0) bad goodFib ∧
      QueryRoundSound r.shape (ws.map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q) :
    permFrac (FsEvent r A) ≤ fsBound r Q (errOf r N) (prefixBudget A) := by
  let mem := deployedMember r
  let fold := deployedFold r
  have hmem : HonestMembers r mem fold :=
    honestMembers_deployed r (Nat.le_of_lt (shape_facts r hr).2.2.1)
  have hch : ∀ x0, ∃ t : List (Nat → GF2_64) × (List (OpMsg × (E × E)) → Bool) ×
      (List (OpMsg × (E × E)) → List E → Nat → Bool),
      ListDecodes r x0 t.1 ∧ FoldRoundSound r.shape N (t.1.map fold) (iopFoldAcc r x0) t.2.1 t.2.2 ∧
        QueryRoundSound r.shape (t.1.map fold) t.2.1 t.2.2 := fun x0 =>
    let ⟨ws, b, g, h⟩ := hrounds x0
    ⟨(ws, b, g), h⟩
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice hch
  refine hfs (fun x0 claims tx => openStateFs r claims ((T x0).1.map fun w => mem w claims)
    (T x0).2.1 x0 tx) (errOf r N) ⟨fun _ _ _ => rfl, fun x0 claims tx hl ha => ?_,
      fun x0 claims hF pref hpl hd msg => ?_⟩ A hA
  · cases tx with
    | nil => simp [openRounds] at hl
    | cons a l =>
      have hcb : claimsBad r claims = false := by
        unfold iopAccepts at ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        exact ha.1.1.1.1.1.1.1
      simp only [openStateFs, hcb, Bool.not_false, Bool.true_and]
      rw [ite_false' (by rw [hl]; unfold openRounds; omega)]
      exact ha
  · obtain ⟨hws, hfr, hqr⟩ := hT x0
    exact openStateFs_flip r hr N mem fold hmem x0 claims hF (T x0).1 (T x0).2.1 (T x0).2.2 hws hfr hqr
      pref hpl hd msg

/-- At a row with certified proximity arithmetic the fold and query
statements may be made directly about the decoded list. -/
theorem opening_fs_sound_of_proximity (r : Row) (hr : r.shapeOk = true)
    (hp : r.shape.proximity.isSome = true) (Q : Nat) (N : Nat → Nat)
    (hfs : RbrFiatShamir r Q)
    (hrounds : ∀ x0, ∃ bad goodFib,
      FoldRoundSound r.shape N ((closeWords r hr hp x0).map (deployedFold r))
        (iopFoldAcc r x0) bad goodFib ∧
      QueryRoundSound r.shape ((closeWords r hr hp x0).map (deployedFold r)) bad goodFib)
    (A : Strategy Output) (hA : A.Within Q) :
    permFrac (FsEvent r A) ≤ fsBound r Q (errOf r N) (prefixBudget A) := by
  refine opening_fs_sound r hr Q N hfs (fun x => ?_) A hA
  obtain ⟨bad, good, h⟩ := hrounds x
  exact ⟨closeWords r hr hp x, bad, good, closeWords_decodes r hr hp x, h⟩

#assert_std_axioms close_encode codeword0_fibers exists_listDecodes closeWords_decodes opening_fs_sound_of_proximity

#assert_std_axioms fsBound_prefix_le fsBound_short
#assert_std_axioms rbrPremises_sat fill_spec openStateFs_flip query_count live_count opening_fs_sound

end Dsig.Spine.OpeningFs
