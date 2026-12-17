import PanZk.Zkvm.TransparentDuplex
import PanZk.Zkvm.SemVmTranscriptSound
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

`verifyBound_of_obligations` reduces the bound verifier's accept on the arena to
`Obligations`, one field per group of regions; `opening_accepts_of_obligations`
moves it to the parent's words with `TransparentDuplex.opening_inputs`: the
root is the six words the child's header absorbed, the claim the closing step
exported, the start state that of the duplex run of the call table on `A`.

The open lemmas, each a field of `Obligations` to be proved from a derivation
of the opening's entry (`TransparentDuplex.opening_inputs` gives one):
* `shape`: the proof's lengths are the row's; a fact of the plan the emitter
  can decide on the plan it writes.
* `coins`: from the transcript chain (`txPlan_sound`, `txCalls_real`) with
  `Contig`, `inLen ≤ 16` and the grinding position decided by the emitter,
  and the word duplex `Dsig.Emit.Duplex` over `keccakP12`
  (`PanZk.WitnessedCall.ValueCommit.perm_lane`): the coins `coinsBound`
  draws from the resumed transcript are the arena's copies.
* `pow`: the grinding check of the chain and the entry's nonce check.
* `field`: the field-half regions (`colsSrc`, `wSrc`, `frobSrc`, `sigSrc`,
  `feSrc`, `finSrc`).
* `query`: the query list (`q_chain_sound`, `queries_sorted`), the leaf and
  climb chains (`qrun_iff_rootFromOpening`) and the final codeword
  (`fcaSrc`, `fcbSrc`). -/

open Dsig.Spine.BinPcsVerify (Proof Opening Transcript Coins verifyBound verifyBound_ok_iff coinsBound claimsBad
  shapeBad colsOk sumcheckOk queryPhase totalFolds le64)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open PanZk.Zkvm.SemVmQueryPhase (qpStages qpHdr fdShape chalWordPos)
open PanZk.Zkvm.TransparentOpening (openingPlan stateWord rootWord claimWord bindPairs bindProg)

/-- The field value of the five words from word `o`. -/
def extW (W : Nat → BitVec 64) (o : Nat) : Dsig.BinField.BinExt320 :=
  Dsig.BinField.BinExt320.ofWords (W o).toNat (W (o + 1)).toNat (W (o + 2)).toNat (W (o + 3)).toNat
    (W (o + 4)).toNat

/-- The 48-byte digest of the six words from word `o`. -/
def digestW (W : Nat → BitVec 64) (o : Nat) : List UInt8 := (List.range 6).flatMap fun i => le64 (W (o + i)).toNat

/-- A claim of `cv` coordinates and a value, field values `stride` words apart from word `o`. -/
def claimAt (W : Nat → BitVec 64) (o stride cv : Nat) : List Dsig.BinField.BinExt320 × Dsig.BinField.BinExt320 :=
  ((List.range cv).map fun j => extW W (o + stride * j), extW W (o + stride * cv))

/-- Word `i` of stage `s`'s four header cells (`qpEntryMerged`): `nbase, next, nsib, pSib, pSym,
pQ, pL, pF`. -/
def hdrWord (r : Row) (W : Nat → BitVec 64) (s i : Nat) : Nat :=
  (W (2 * (qpHdr (openingPlan r).arena + 4 * s) + i)).toNat

/-- Stage `s`'s opening as the leaf and climb chains read it. -/
def stageOpening (r : Row) (W : Nat → BitVec 64) (K k s : Nat) : Opening :=
  let sibs := (List.range (hdrWord r W s 2)).map fun i => digestW W (2 * (hdrWord r W s 3 + 3 * i))
  if s = 0 then
    ⟨(List.range (K * 2 ^ k)).map fun i => Dsig.BinField.GF2_64.ofNat (W (2 * hdrWord r W 0 4 + i)).toNat, [], sibs⟩
  else
    ⟨[], (List.range (hdrWord r W s 1)).map fun i => extW W (2 * hdrWord r W s 4 + 5 * i), sibs⟩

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
    roots := offs.innerRoots.map (digestW W)
    final := (List.range (2 ^ r.finalVars + 1)).map fun i => extW W (offs.finalPos + 5 * i)
    openings := (qpStages r p).zipIdx.map fun (st, s) => stageOpening r W K st.k s
    nonce := (W offs.noncePos).toNat
    canopies := [] }

/-- **The coins the arena holds**: the copies of the drawn words at the plan's challenge
positions (`eta`, `alpha`, each fold round's `(alpha_j, beta_j)`, each tail round's `r_j`, the
grinding word) and the query words at `qW`. -/
def coinsAt (r : Row) (W : Nat → BitVec 64) : Coins :=
  let p := openingPlan r
  let fd := fdShape r p
  ⟨extW W fd.eta, extW W fd.alpha,
    (fd.as.zip fd.bs).map (fun ab => (extW W ab.1, extW W ab.2)) ++
      fd.rs.map (fun c => (extW W c, Dsig.Piop.CommRingOps.zero)),
    (W ((chalWordPos p "pow").headD 0)).toNat,
    (List.range p.nq).map fun i => (W (p.arena.qW + i)).toNat⟩

/-- The transcript the opening resumes: the duplex in state `ks`, aligned, nothing pending. -/
def resumed (ks : Dsig.Emit.KeccakState) : Transcript := ⟨⟨ks, [], [], false, 0⟩⟩

/-- **The open lemmas**, on the arena of a bound, merged, one-claim opening at row `r`: with
`W` the heap's words from cell `0`, `pf = arenaProof r heap`, the claim of `r.bitVars`
coordinates at the claim cell, the root at the root cell and any sponge state `ks` whose lanes
are the 25 words at the state cell. Each field names the regions whose derivation is to give it
(the module doc). -/
structure Obligations (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) : Prop where
  shape : claimsBad r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] = false ∧
    shapeBad r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) = false
  coins : ∀ ks : Dsig.Emit.KeccakState,
    (∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec = heapStream heap 0#64 (stateWord r + j)) →
    coinsBound r (arenaProof r heap) (resumed ks) = coinsAt r (heapStream heap 0#64)
  pow : (coinsAt r (heapStream heap 0#64)).powWord % 2 ^ r.powBits = 0 ∧
    (r.powBits = 0 → (arenaProof r heap).nonce = 0)
  field : colsOk [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) = true ∧
    sumcheckOk r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap)
      (coinsAt r (heapStream heap 0#64)) = true
  query : queryPhase r (digestW (heapStream heap 0#64) (rootWord r)) (arenaProof r heap)
    ((coinsAt r (heapStream heap 0#64)).rs.take (totalFolds r)) (arenaProof r heap).final
    (coinsAt r (heapStream heap 0#64)).qIdx = .ok ()

/-- **The obligations give the bound verifier's accept** on the arena's proof, its root and claim,
from any sponge state whose lanes are the arena's start state. -/
theorem verifyBound_of_obligations (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (h : Obligations r heap) (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec = heapStream heap 0#64 (stateWord r + j)) :
    verifyBound r (digestW (heapStream heap 0#64) (rootWord r))
      [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (arenaProof r heap) (resumed ks) = .ok () := by
  rw [verifyBound_ok_iff, h.coins ks hks]
  exact ⟨h.shape.1, h.shape.2, h.field.1, h.field.2, h.pow.2, h.pow.1, rfl, h.query⟩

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

/-- **The child's opening, stated on the parent's words.** For the book the emitter writes
(`bookChecked`), whose binding step is `bindProg (bindPairs ..)` on the opening's state, root and
claim words of row `r` and whose opening is `openingBook r desc (4 + nRegions steps)`, in an
accepted run over the real sponge, with `A` and `E` the absorbed and exports streams: when the
open lemmas hold of the arena (`Obligations`), the bound verifier accepts the proof the arena
holds, against the six words of `A` from `rootPos` as the commitment root and the claim the
closing step exported (`r.bitVars` coordinates and the value, six words apart from `claimOff`),
resuming from any sponge state whose lanes are the state of the duplex run of `calls` on `A`
under Keccak-p[1600, 12]. Who discharges the hypotheses: `hop` and `hchk` are how
`TransparentEmit.emit` builds and checks the book; `hder`, `hreg`, `hsel`, `hstatus` as in
`TransparentDuplex.driver_sound_real`; `hobl` the open lemmas, from the opening's entry
derivation that `opening_inputs` gives. -/
theorem opening_accepts_of_obligations (steps : List TransparentEmit.Step) (calls : List (Nat × Bool))
    (op : TransparentEmit.Opening) (r : Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), TransparentOpening.openingBook r desc (4 + TransparentEmit.nRegions steps),
      openingPlan r⟩)
    (hchk : TransparentEmit.bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : PanZk.Zkvm.SemVmRefine.SRec)
    (hder : PanZk.Zkvm.SemVmRefine.BookSem (TransparentEmit.book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (hobl : Obligations r heap) (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec =
      (TransparentDuplex.stateOf (perm 12) calls (heapStream heap (heap r0.arg0).1)).getD j 0#64) :
    verifyBound r (digestW (heapStream heap (heap r0.arg0).1) rootPos)
      [claimAt (heapStream heap (heap (r0.arg0 + 1#64)).1) claimOff 6 r.bitVars] (arenaProof r heap)
      (resumed ks) = .ok () := by
  obtain ⟨hS, hR, hC, -⟩ := TransparentDuplex.opening_inputs steps calls op rootPos claimOff r.bitVars
    (stateWord r) (rootWord r) (claimWord r) (by rw [hop]) hchk heap 12 0x1F r0 hder hreg hsel hstatus
  have hroot : digestW (heapStream heap (heap r0.arg0).1) rootPos = digestW (heapStream heap 0#64) (rootWord r) := by
    unfold digestW
    exact flatMap_congr _ _ _ fun i hi => by rw [hR i (List.mem_range.mp hi)]
  have hclaim : claimAt (heapStream heap (heap (r0.arg0 + 1#64)).1) claimOff 6 r.bitVars =
      claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars := by
    unfold claimAt
    congr 1
    · apply List.map_congr_left
      intro j hj
      exact (extW_congr _ _ _ _ fun k hk => (hC j (by have := List.mem_range.mp hj; omega) k hk)).symm
    · exact (extW_congr _ _ _ _ fun k hk => (hC r.bitVars (Nat.le_refl _) k hk)).symm
  rw [hroot, hclaim]
  exact verifyBound_of_obligations r heap hobl ks fun j hj => by rw [hks j hj, hS j hj]

#assert_std_axioms verifyBound_of_obligations flatMap_congr extW_congr opening_accepts_of_obligations

end PanZk.Zkvm.TransparentOpeningSound
