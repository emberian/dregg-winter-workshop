import PanZk.Zkvm.TransparentRun
import PanZk.Zkvm.TransparentVm
import PanZk.Zkvm.SemVmQueryPhase
import PanZk.Zkvm.BinExtVole

/-! # The transparent child's `BinPcs` opening, inside the parent's book

After the claim batch the child's verifier calls `pcs::verify_bound` on the
same transcript (`dsig_slab::SlabVerifier::finish`): an opening of one claim on
the committed table, resuming the duplex from its aligned state. The parent
runs that opening as the bound `BinPcs` verifier program of
`SemVmQueryPhase` (`vpBook` of `txPlan r (.bound .merged) 1`), built with its
region ids starting where the parent's own regions end (`openingBook r desc o`)
and reading its arena, which the prover lays out from the child's opening
proof, from heap cell `0`, as the standalone program does. Its regions are
ordinary regions of the parent's book: no address or region id of them is
rewritten.

Three things the opening program reads from its own arena are what the rest
of the parent's book established, and the book checks each of them
(`bindProg`, one verifier step on four streams: the absorbed words, the drawn
words, the exports and the opening's arena):

* its start state (25 words at cell `spCell`) is the 25 words of the drawn
  stream after the drawn words, which the replay chain's hand-off
  (`TransparentReplay.finishSrc`) requires to be the duplex state after the
  calls before the opening;
* its commitment root (the row's `digestWords` words at cell `boundRootCell`)
  is the root the child's header absorbed (read from `shape.txt`); the binding
  compares five-word blocks, so the root slot holds the absorbed stream's
  words from the root's first, `max 5 dw` of them (`rootOffs`);
* its claim (a point of `committedVars` coordinates and a value at cell
  `boundClaimsCell`) is the claim the closing step exported, the last
  `5 (committedVars + 1)` words of its part of the exports stream.

`bind_accepts` states what an accepting run of `bindProg` gives: those words
are equal.

The opening's parameters are the child's: `openingRow` takes the row among
every destination tier's rows (`BinPcsVerify.descriptorRows`) whose descriptor
words, at its target's TurboSHAKE256 digest width, are the descriptor the
child's header absorbs (a `Qrom148` descriptor names the `Qrom128` row whose
folds it reuses). The Merkle suite of the opening is then the row's,
`.turboShake r.target.digestBytes`, and its digests take `digestWords r` words. The statement digest the program
checks binds the descriptor words themselves (`paramsWordsOf`). -/

namespace PanZk.Zkvm.TransparentOpening

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmTranscript PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.BinField
open Dsig.Piop (CommRingOps LawfulCommRing)

set_option autoImplicit false

/-! ## The opening's program -/

/-- The four words of the `BinPcsParams` digest of the descriptor words `desc`
(`SemVmQueryPhase.paramsDigest`, on the words themselves). -/
def paramsWordsOf (desc : List Nat) : List (BitVec 64) :=
  let digest := Dsig.Emit.turboShake256List (desc.flatMap Dsig.Spine.BinPcsVerify.le64) paramsDomain 32
  (Dsig.Spine.BinPcsVerify.chunks 8 digest).map fun c => BitVec.ofNat 64 (Dsig.Spine.BinPcsVerify.leNat c)

/-- The plan-table row of a child's opening descriptor
`[version, bitVars, logInvRate, queries, target, powBits, finalVars, encoding, 2^d0, stages, folds..]`:
among the rows of its width in every destination tier (`BinPcsVerify.descriptorRows`), with the
descriptor's number of queries, the first whose descriptor (merged encoding, TurboSHAKE256 at the
row's digest width) is `desc`, else the first `qrom128` row whose descriptor with the `Qrom148`
target tag is `desc` (a `Qrom148` opening on its `Qrom128` row's folds). A descriptor of any other target
must be a row's own. -/
def openingRow (desc : List Nat) : Option Row :=
  let cands := (Dsig.Spine.BinPcsVerify.descriptorRows.filter fun r => r.bitVars == desc.getD 1 0).map
    fun r => { r with queries := desc.getD 3 0 }
  (cands.find? fun r => descriptorWordsEnc r .merged == desc) <|>
    cands.find? fun r => r.target == .qrom128 && (descriptorWordsEnc r .merged).set 4 (Dsig.Spine.BinPcsVerify.tag .qrom148) == desc

/-- The opening's transcript plan: one claim, resuming from an aligned state. -/
def openingPlan (r : Row) : TxPlan := txPlan r (.bound .merged) 1

/-- The bound one-claim verifier program for `r` (`vpBook` of `openingPlan r`),
its statement digest over the descriptor words `desc`, its regions numbered
from `o`. -/
def openingBook (r : Row) (desc : List Nat) (o : Nat) : SemBook :=
  let p := openingPlan r
  let sts := qpStages r p
  let b := vpBook "transparent_child_opening" r p {} o
  { b with srcs := b.srcs.set 0 (txEntrySrc p.lanes.length p.arena p.nq .merged (some (spCell p.arena sts.length))
      (qpEntryMerged (paramsWordsOf desc) p.arena sts (fcShape r p) (fdShape r p) r.powBits {} o) o) }

/-- The duplex schedule of call lanes: block length and whether it is drawn from. -/
def laneCalls (ls : List CallLane) : List (Nat × Bool) := ls.map fun l => (l.inLen, l.squeezeIdx.isSome)

/-- Call lanes that absorb the stream's words in order from word `aOff` and
number their drawn-from blocks in order from `sCnt`. -/
def Contig : List CallLane → Nat → Nat → Prop
  | [], _, _ => True
  | l :: ls, aOff, sCnt => l.inOff = aOff ∧ (∀ s, l.squeezeIdx = some s → s = sCnt) ∧
      Contig ls (aOff + l.inLen) (sCnt + if l.squeezeIdx.isSome then 1 else 0)

/-- `Contig` as a decision, for the emitter to run on the plan it writes. -/
def contigB : List CallLane → Nat → Nat → Bool
  | [], _, _ => true
  | l :: ls, aOff, sCnt => l.inOff == aOff && (match l.squeezeIdx with | some s => s == sCnt | none => true) &&
      contigB ls (aOff + l.inLen) (sCnt + if l.squeezeIdx.isSome then 1 else 0)

theorem contig_of_contigB : ∀ (ls : List CallLane) (aOff sCnt : Nat), contigB ls aOff sCnt = true → Contig ls aOff sCnt
  | [], _, _, _ => trivial
  | l :: ls, aOff, sCnt, h => by
    simp only [contigB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, fun s hs => ?_, contig_of_contigB ls _ _ h3⟩
    rw [hs] at h2
    simpa using h2

/-- **What the emitter decides of the opening's transcript plan**: its call lanes absorb the
stream in order from word `0` and number their drawn-from blocks in order from `0` (`contigB`);
every lane takes at most 16 words; there is a lane and fewer than `2 ^ 64`; and the grinding
word is word `0` of the block it is drawn from, where the template sets the grinding check
(`template`'s `isPow`). These are the hypotheses `txPlan_sound` and `txCalls_real` take of
the plan; `bookChecked` includes them for the plan the book's transcript chain was built from. -/
def planChecked (p : TxPlan) : Bool :=
  contigB p.lanes 0 0 && p.lanes.all (·.inLen ≤ 16) && !p.lanes.isEmpty && decide (p.lanes.length < 2 ^ 64) &&
    p.chals.all fun c => c.name != "pow" || c.word == 0

theorem planChecked_facts (p : TxPlan) (h : planChecked p = true) :
    Contig p.lanes 0 0 ∧ (∀ l ∈ p.lanes, l.inLen ≤ 16) ∧ p.lanes ≠ [] ∧ p.lanes.length < 2 ^ 64 ∧
      ∀ c ∈ p.chals, c.name = "pow" → c.word = 0 := by
  simp only [planChecked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, h16⟩, hne⟩, hn⟩, hpow⟩ := h
  exact ⟨contig_of_contigB _ _ _ hc, h16, hne, hn, fun c hc hname => (hpow c hc).resolve_left (by simp [hname])⟩

/-! ## The opening's coins, decided on the plan

`coinsO r offs` is the event list of `BinPcsVerify.coinsBound` over the arena
offsets the plan gives the proof's fields (`TransparentOpeningCoins.
coinsBound_runT`). Run on the verifier's cursor (`oCursor`, the cursor of
`TransparentVm`), it gives the duplex calls and the offset of every drawn
word in the drawn stream. `coinsChecked` decides, on the row and the plan the
emitter writes, that the absorbed words are the arena's words `0, 1, 2, ..` in
order, that the cursor's calls are the plan's call lanes, that the arena
copy of every drawn word before the queries is where `coinPos` (the
challenge positions the field half reads, `fdShape`) puts it, and that every
query's word is a query word of its block at its arena query word, and that the grinding word is
word `0` of a block whose grinding check the chain makes. -/

/-- A transcript event over the arena: absorb the word at an offset (`none`: a zero word), or draw. -/
inductive OEv where
  | abs (o : Option Nat)
  | draw

def wordsO (o : Option Nat) (n : Nat) : List OEv := (List.range n).map fun i => .abs (o.map (· + i))
def drawsO (n : Nat) : List OEv := List.replicate n .draw
def pairO (o : Option Nat) : List OEv := wordsO o 5 ++ wordsO (o.map (· + 5)) 5
def foldRoundO (offs : StreamOffsets) (i : Nat) : List OEv :=
  pairO offs.sumcheck[i]? ++ pairO offs.terms[i]? ++ drawsO 10
def tailRoundO (offs : StreamOffsets) (i : Nat) : List OEv := pairO offs.sumcheck[i]? ++ drawsO 5
def roundsO {α : Type} (f : Nat → List α) : Nat → Nat → List α
  | _, 0 => []
  | i, n + 1 => f i ++ roundsO f (i + 1) n
def stagesO (dw : Nat) (offs : StreamOffsets) (nStages : Nat) : List Nat → Nat → Nat → List OEv
  | [], _, _ => []
  | k :: ks, s, i => roundsO (foldRoundO offs) i k ++
      (if s + 1 < nStages then wordsO offs.innerRoots[s]? dw else []) ++ stagesO dw offs nStages ks (s + 1) (i + k)
def lanesO (offs : StreamOffsets) : List OEv :=
  offs.lanes.flatMap fun o => (List.range 64).flatMap fun u => wordsO (some (o + 5 * u)) 5
def finalO (r : Row) (offs : StreamOffsets) : List OEv :=
  (List.range (2 ^ r.finalVars + 1)).flatMap fun i => wordsO (some (offs.finalPos + 5 * i)) 5

/-- **The opening's transcript over its arena.** -/
def coinsO (r : Row) (offs : StreamOffsets) : List OEv :=
  lanesO offs ++ drawsO 10 ++ stagesO (digestWords r) offs r.folds.length r.folds 0 0 ++ finalO r offs ++
    roundsO (tailRoundO offs) (Dsig.Spine.BinPcsVerify.totalFolds r) r.finalVars ++ [.abs (some offs.noncePos), .draw] ++
      drawsO r.queries

/-- The drawn words before the queries. -/
def coinWords (r : Row) : Nat := 11 + 10 * r.folds.sum + 5 * r.finalVars

/-- The field value of five words from `k` of a word sequence. -/
def extN (x : Nat → Nat) (k : Nat) : BinExt320 :=
  BinExt320.ofWords (x k) (x (k + 1)) (x (k + 2)) (x (k + 3)) (x (k + 4))

/-- The coins at positions of a word sequence: `eta` at `0`, `alpha` at `5`, fold round `j`'s
`(alpha_j, beta_j)` at `10 + 10 j` and `15 + 10 j`, tail round `j`'s `r_j` at
`10 + 10 F + 5 j` (`F` the fold rounds), the grinding word after them, and the queries `qs`. -/
def mkCoins (r : Row) (x : Nat → Nat) (qs : List Nat) : Dsig.Spine.BinPcsVerify.Coins :=
  ⟨extN x 0, extN x 5,
    (List.range r.folds.sum).map (fun j => (extN x (10 + 10 * j), extN x (15 + 10 * j))) ++
      (List.range r.finalVars).map (fun j => (extN x (10 + 10 * r.folds.sum + 5 * j), Dsig.Piop.CommRingOps.zero)),
    x (10 + 10 * r.folds.sum + 5 * r.finalVars), qs⟩

/-- The verifier's cursor over arena events: the drawn words' offsets in the drawn stream and the
calls (`TransparentDuplex.cursorRun`'s `doffs` and `calls`). -/
def oCursor : List OEv → TransparentVm.Cursor → List Nat × List (Nat × Bool)
  | [], _ => ([], [])
  | .abs _ :: es, c => ((oCursor es c.absorb.1).1, c.absorb.2 ++ (oCursor es c.absorb.1).2)
  | .draw :: es, c => (c.draw.1 :: (oCursor es c.draw.2.1).1, c.draw.2.2 ++ (oCursor es c.draw.2.1).2)

/-- The offsets of the absorbed words of arena events, in order. -/
def absOffs : List OEv → List (Option Nat)
  | [] => []
  | .abs o :: es => o :: absOffs es
  | .draw :: es => absOffs es

/-- The arena word holding a copy of drawn word `d` (17 rate words to a block, 18 words apart). -/
def copyPos (ar : TxArena) (d : Nat) : Nat := ar.oBase + 18 * (d / 17) + d % 17

/-- The arena words of the coins before the queries, as the field half reads them: `eta`,
`alpha`, each fold round's `alpha_j` and `beta_j`, each tail round's `r_j`, five words each, and
the grinding word. -/
def coinPos (r : Row) (p : TxPlan) : List Nat :=
  let fd := fdShape r p
  let e (o : Nat) : List Nat := (List.range 5).map (o + ·)
  e fd.eta ++ e fd.alpha ++ (List.range r.folds.sum).flatMap (fun j => e (fd.as.getD j 0) ++ e (fd.bs.getD j 0)) ++
    (List.range r.finalVars).flatMap (fun j => e (fd.rs.getD j 0)) ++ [(chalWordPos p "pow").headD 0]

/-- The arena word the query words of a block are read from (`SemVmTranscriptSound.qBase`). -/
def qBaseOf (ar : TxArena) (qs : List (Nat × Nat)) : Nat :=
  match qs.head? with
  | some (w0, i0) => ar.qW + i0 - w0
  | none => ar.qW

/-- **What the emitter decides of the opening's coins**, on its row and plan. -/
def coinsChecked (r : Row) (p : TxPlan) : Bool :=
  let evs := coinsO r p.offsets
  let cr := oCursor evs {}
  absOffs evs == (List.range (absOffs evs).length).map some &&
    cr.2 == laneCalls p.lanes &&
    (cr.1.take (coinWords r)).map (copyPos p.arena) == coinPos r p &&
    cr.1.length == coinWords r + r.queries &&
    (List.range r.queries).all (fun i =>
      let d := cr.1.getD (coinWords r + i) 0
      let qs := (blockWords p.chals (d / 17)).2
      qs.contains (d % 17, i) && qBaseOf p.arena qs + d % 17 == p.arena.qW + i) &&
    decide (p.bits < 64) && decide (p.powBits < 64) && p.bits == Dsig.Spine.BinPcsVerify.d0 r - r.folds.headD 0 &&
    (let dp := cr.1.getD (coinWords r - 1) 0
     dp % 17 == 0 && (blockWords p.chals (dp / 17)).1 == some 0)

/-- **What the emitter decides of the opening's proof shape**: one claim's lanes, as many
sum-check messages as the row's word variables, an inner root per stage but the last, a fold
round's terms per fold. -/
def shapeChecked (r : Row) (p : TxPlan) : Bool :=
  p.offsets.lanes.length == 1 && p.offsets.sumcheck.length == Dsig.Spine.BinPcsVerify.wordVars r &&
    p.offsets.innerRoots.length == r.folds.length - 1 && p.offsets.terms.length == Dsig.Spine.BinPcsVerify.totalFolds r

/-- **What the emitter decides of the opening's query phase**, on its row and plan: there is a
stage, the folds of the stages are the row's fold rounds and each folds from `1` to `56` variables (a
fiber's `2 ^ (k - 1)` cells are addressed by a 64-bit shift, `leaf0Src`); every stage's tree
has a height from `1` to `56` (a leaf's index and its tree byte share no bit of the address word,
`leafAddrWord`); the plan samples the row's queries, at least one; the query list's cells fit
below `2 ^ 64` (`SemVmTranscriptSound.q_chain_sound`). -/
def queryChecked (r : Row) (p : TxPlan) : Bool :=
  !r.folds.isEmpty && r.folds.sum == Dsig.Spine.BinPcsVerify.totalFolds r && r.folds.all (fun k => 1 ≤ k && k ≤ 56) &&
    (qpStages r p).all (fun st => 1 ≤ st.h && st.h ≤ 56) && decide (0 < p.nq) && p.nq == r.queries &&
    decide (p.arena.qW + p.nq < 2 ^ 64) && decide (p.arena.pCell + p.nq < 2 ^ 64) &&
    decide (p.arena.sCell + p.nq + 1 < 2 ^ 64)

/-- **What the emitter decides of the field half**: the claim (its point and value,
`5 r.bitVars + 5` words from `2 boundClaimsCell`) and every lane block (`320` words) lie below word
`2 ^ 64`, so that the claims region's 64-bit addresses are the model's word positions; the
sum-check's rounds are the fold rounds and the final polynomial's variables, so that the rounds the
program runs (`wordVars`) are the coins the model draws; and the final polynomial's `2 ^ finalVars`
low coefficients (`5` words each from `finalPos`) lie below word `2 ^ 64`, so that the final
evaluation region's block addresses (`5 · 2^fm · b + finalPos` in 64-bit words) are the model's; and the
final codeword has at least two cosets and its index, `finalVars + logInvRate` bits, fits a word, so that
the final-codeword regions' lane and table addresses (shifts by up to `finalVars + 1` of indices below
`2^(finalVars + logInvRate)`) are the model's positions. -/
def fieldChecked (r : Row) (p : TxPlan) : Bool :=
  decide (2 * boundClaimsCell p.arena r.folds.length + 5 * r.bitVars + 5 < 2 ^ 64) &&
    p.offsets.lanes.all (fun o => decide (o + 320 < 2 ^ 64)) &&
    Dsig.Spine.BinPcsVerify.totalFolds r + r.finalVars == Dsig.Spine.BinPcsVerify.wordVars r &&
    decide (p.offsets.finalPos + 5 * 2 ^ r.finalVars < 2 ^ 64) &&
    decide (1 ≤ r.logInvRate ∧ r.finalVars + r.logInvRate < 64)

/-- **Everything the emitter decides of the opening**: its plan (`planChecked`), its coins
(`coinsChecked`) and proof shape (`shapeChecked`) on the row, its regions numbered
`base, base + 1, ..` in order, its field half (`fieldChecked`) and its query phase
(`queryChecked`). -/
def openingChecked (r : Row) (p : TxPlan) (srcs : List SemSrc) (base : Nat) : Bool :=
  planChecked p && coinsChecked r p && shapeChecked r p && (srcs.zipIdx.all fun (s, i) => s.regionId == base + i) &&
    fieldChecked r p && queryChecked r p

/-- Word offsets in the opening's arena of its start state, its root and its
claim. -/
def stateWord (r : Row) : Nat := 2 * spCell (openingPlan r).arena r.folds.length
def rootWord (r : Row) : Nat := 2 * boundRootCell (openingPlan r).arena r.folds.length
def claimWord (r : Row) : Nat := 2 * boundClaimsCell (openingPlan r).arena r.folds.length

/-! ## The bindings -/

/-- One binding: word offsets `o` of stream `s` and `o'` of stream `s'`, five
words each. -/
abbrev Pair := Nat × Nat × Nat × Nat

/-- The offsets of the five-word blocks that cover a root of `dw ≤ 10` words: `0`, and `dw - 5`
past five words (`0` and `1` at six). -/
def rootOffs (dw : Nat) : List Nat := if dw ≤ 5 then [0] else [0, dw - 5]

/-- The pairs of five-word blocks the book binds, stream `3` being the
opening's arena: the 25 words after `qTail` of the drawn stream and the start
state; the blocks of the absorbed stream from `rootPos + j` and of the root from
`rootW + j`, `j ∈ rootOffs dw`; the `cv + 1` field values from `claimOff` of the
exports (six words apart, `TransparentVm.exportWords`) and the claim. -/
def bindPairs (qTail rootPos claimOff cv stateW rootW claimW dw : Nat) : List Pair :=
  (List.range 5).map (fun j => (1, qTail + 5 * j, 3, stateW + 5 * j)) ++
    (rootOffs dw).map (fun j => (0, rootPos + j, 3, rootW + j)) ++
    (List.range (cv + 1)).map (fun j => (2, claimOff + 6 * j, 3, claimW + 5 * j))

/-- The program of one pair `k`: its two field values (registers `3 k`,
`3 k + 1`), their sum (`3 k + 2`) and the check that the sum is zero. -/
def pairOps (k : Nat) (p : Pair) : List (VOp bin320) :=
  [.input p.1 p.2.1, .input p.2.2.1 p.2.2.2, .lin 0 [(3 * k, 1), (3 * k + 1, 1)], .zero (3 * k + 2)]

def pairsOps : Nat → List Pair → List (VOp bin320)
  | _, [] => []
  | k, p :: ps => pairOps k p ++ pairsOps (k + 1) ps

/-- **The binding step**: every pair's two field values are equal. -/
def bindProg (pairs : List Pair) : List (VOp bin320) := pairsOps 0 pairs

/-! ## What the binding step establishes -/

open PanZk.Zkvm.BinExtVole (limbOf limbOf_ofWords_0 limbOf_ofWords_1 limbOf_ofWords_2 limbOf_ofWords_3
  limbOf_ofWords_4 coord ext_coord coord_add coord_zero)

theorem getD_len {α : Type} (l m : List α) (x : α) (d : α) : (l ++ x :: m).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- One pair's operations append its two values and their sum, and add the
check that the sum is zero. -/
theorem pairOps_fold (S : Streams) (k : Nat) (p : Pair) (regs : List BinExt320) (ok : Bool)
    (hl : regs.length = 3 * k) :
    (pairOps k p).foldl (vstep S) ⟨regs, ok⟩ =
      ⟨regs ++ [extAt (F := bin320) S p.1 p.2.1, extAt (F := bin320) S p.2.2.1 p.2.2.2,
          0 + 1 * extAt (F := bin320) S p.1 p.2.1 + 1 * extAt (F := bin320) S p.2.2.1 p.2.2.2],
        ok && decide (0 + 1 * extAt (F := bin320) S p.1 p.2.1 + 1 * extAt (F := bin320) S p.2.2.1 p.2.2.2 = 0)⟩ := by
  have g0 : (regs ++ [extAt (F := bin320) S p.1 p.2.1] ++ [extAt (F := bin320) S p.2.2.1 p.2.2.2]).getD (3 * k) 0 = extAt (F := bin320) S p.1 p.2.1 := by
    rw [← hl, List.append_assoc, List.singleton_append, getD_len]
  have g1 : (regs ++ [extAt (F := bin320) S p.1 p.2.1] ++ [extAt (F := bin320) S p.2.2.1 p.2.2.2]).getD (3 * k + 1) 0 =
      extAt (F := bin320) S p.2.2.1 p.2.2.2 := by
    have : 3 * k + 1 = (regs ++ [extAt (F := bin320) S p.1 p.2.1]).length := by rw [List.length_append, hl]; rfl
    rw [this, getD_len]
  have g2 : ∀ c, (regs ++ [extAt (F := bin320) S p.1 p.2.1] ++ [extAt (F := bin320) S p.2.2.1 p.2.2.2] ++ [c]).getD (3 * k + 2) 0 = c := by
    intro c
    have : 3 * k + 2 = (regs ++ [extAt (F := bin320) S p.1 p.2.1] ++ [extAt (F := bin320) S p.2.2.1 p.2.2.2]).length := by
      rw [List.length_append, List.length_append, hl]; rfl
    rw [this, getD_len]
  simp only [pairOps, List.foldl_cons, List.foldl_nil, vstep, VSt.x, g0, g1, g2]
  simp

/-- `0 + 1 a + 1 b = 0` makes `a = b` (characteristic two). -/
theorem eq_of_sum_zero (a b : BinExt320) (h : 0 + 1 * a + 1 * b = 0) : a = b := by
  have e : (0 : BinExt320) + 1 * a + 1 * b = a + b := by
    show CommRingOps.add (CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one a))
      (CommRingOps.mul CommRingOps.one b) = CommRingOps.add a b
    rw [LawfulCommRing.one_mul, LawfulCommRing.one_mul, LawfulCommRing.zero_add]
  rw [e] at h
  apply ext_coord
  intro c _
  have := congrArg (coord · c) h
  simp only [coord_add, coord_zero] at this
  cases ha : coord a c <;> cases hb : coord b c <;> simp_all

theorem run_pairsOps (S : Streams) :
    ∀ (ps : List Pair) (k : Nat) (regs : List BinExt320) (ok : Bool), regs.length = 3 * k →
      ((pairsOps k ps).foldl (vstep S) ⟨regs, ok⟩).ok = true →
        ok = true ∧ ∀ p ∈ ps, extAt (F := bin320) S p.1 p.2.1 = extAt (F := bin320) S p.2.2.1 p.2.2.2
  | [], _, _, _, _, h => ⟨h, fun _ hp => absurd hp List.not_mem_nil⟩
  | p :: ps, k, regs, ok, hl, h => by
    rw [pairsOps, List.foldl_append, pairOps_fold S k p regs ok hl] at h
    obtain ⟨h1, h2⟩ := run_pairsOps S ps (k + 1) _ _ (by rw [List.length_append, hl]; rfl) h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact eq_of_sum_zero _ _ h1.2
    · exact h2 q hq

/-- Equal field values at two stream offsets have equal words. -/
theorem words_of_extAt (S : Streams) (s o s' o' : Nat) (h : extAt (F := bin320) S s o = extAt (F := bin320) S s' o') :
    ∀ i < 5, S s (o + i) = S s' (o' + i) := by
  have hl := fun i => congrArg (fun x => limbOf x i) h
  have w : ∀ (x : BitVec 64), x.toNat % 2 ^ 64 = x.toNat := fun x => Nat.mod_eq_of_lt x.isLt
  intro i hi
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · have := hl 0; simp only [extAt_bin320, limbOf_ofWords_0, w] at this; simpa using this
  · have := hl 1; simp only [extAt_bin320, limbOf_ofWords_1, w] at this; exact this
  · have := hl 2; simp only [extAt_bin320, limbOf_ofWords_2, w] at this; exact this
  · have := hl 3; simp only [extAt_bin320, limbOf_ofWords_3, w] at this; exact this
  · have := hl 4; simp only [extAt_bin320, limbOf_ofWords_4, w] at this; exact this

/-- **What an accepting run of the binding step gives**: for every pair, the
five words of the one stream equal the five words of the other. -/
theorem bind_accepts (pairs : List Pair) (S : Streams) (h : accepts (bindProg pairs) S) :
    ∀ p ∈ pairs, ∀ i < 5, S p.1 (p.2.1 + i) = S p.2.2.1 (p.2.2.2 + i) := by
  intro p hp
  exact words_of_extAt S _ _ _ _ ((run_pairsOps S pairs 0 [] true rfl h).2 p hp)

/-- The binding step reads only the four streams. -/
theorem bindProg_wf (pairs : List Pair) (h : pairs.all (fun p => p.1 < 4 && p.2.2.1 < 4) = true) :
    wellFormed 2 (bindProg pairs) = true := by
  unfold bindProg wellFormed
  suffices ∀ k, (pairsOps k pairs).all (VOp.wf (F := bin320) 4) = true from this 0
  intro k
  induction pairs generalizing k with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [pairsOps, List.all_append, ih h.2 (k + 1)]
    simp [pairOps, VOp.wf, h.1.1, h.1.2]

#assert_std_axioms contig_of_contigB planChecked_facts pairOps_fold eq_of_sum_zero run_pairsOps words_of_extAt
  bind_accepts bindProg_wf

end PanZk.Zkvm.TransparentOpening
