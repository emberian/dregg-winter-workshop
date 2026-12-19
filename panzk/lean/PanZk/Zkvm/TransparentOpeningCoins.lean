import PanZk.Zkvm.TransparentOpeningSound

/-! # The opening's coins are the copies its arena holds

`BinPcsVerify.coinsBound` draws the opening's coins from the transcript model
`Dsig.Emit.Duplex` on sponge states (`KeccakState`), resuming from the state
the replay chain hands over. This file runs that model on events
(`TransparentDuplex.Event`: absorb a word, draw a word) and ties it to the word
model the rest of the lane reasons about:

* `runT_sim`: on any event list, the transcript model and
  `TransparentDuplex.Duplex` over `perm 12` (Keccak-p[1600, 12] on 25 words)
  stay in step: their states have the same lanes and they draw the same words
  (`call_lanes`, and `wordAt_output`: word `i < 17` of a state's rate bytes is
  its lane `i`).
* `runT_draws`: with the cursor of `TransparentDuplex.run_inv`, from a resumed
  aligned state `st0`, the `k`-th word drawn is `squeezedFrom (perm 12) A calls
  st0 0 0` at the cursor's `k`-th draw offset, `calls` the cursor's call table
  and `A` the absorbed words in order. -/

namespace PanZk.Zkvm.TransparentOpeningCoins

open PanZk.Zkvm.TransparentDuplex (perm perm_length squeezedFrom stateFrom Event cursorRun absorbs)
open PanZk.Zkvm.TransparentReplay (padBlock drawn)
open Dsig.Spine.BinPcsVerify (Transcript)
open Dsig.Emit (KeccakState getLaneKs squeezeByteList)
open PanZk.WitnessedCall.Text (lanesOf squeeze_eq)

set_option autoImplicit false

/-- The word model of `TransparentDuplex` (state as 25 words). -/
abbrev TD := PanZk.Zkvm.TransparentDuplex.Duplex
/-- The transcript model of `Dsig.Emit.Duplex` (state as a `KeccakState`). -/
abbrev KD := Dsig.Emit.Duplex.Duplex

/-! ## A word of a state's rate bytes is its lane -/

theorem foldr_bytes_testBit : ∀ (bs : List UInt8) (i : Nat),
    (bs.foldr (fun (b : UInt8) (acc : UInt64) => (acc <<< 8) ||| b.toUInt64) (0 : UInt64)).toNat.testBit i =
      (decide (i < 64) && (bs.getD (i / 8) 0).toNat.testBit (i % 8))
  | [], i => by simp
  | b :: bs, i => by
    have ih := foldr_bytes_testBit bs (i - 8)
    simp only [List.foldr_cons]
    generalize hacc : bs.foldr (fun (b : UInt8) (acc : UInt64) => (acc <<< 8) ||| b.toUInt64) (0 : UInt64) = acc at ih
    rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
    have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
    rw [h8, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have hb : b.toNat < 2 ^ 8 := b.toNat_lt
    by_cases hi : i < 8
    · have hz : (b :: bs).getD (i / 8) 0 = b := by rw [Nat.div_eq_of_lt hi]; rfl
      rw [hz, Nat.mod_eq_of_lt hi]
      simp [show ¬ (i ≥ 8) by omega, show i < 64 by omega]
    · have hz : (b :: bs).getD (i / 8) 0 = bs.getD ((i - 8) / 8) 0 := by
        rw [show i / 8 = (i - 8) / 8 + 1 by omega]; rfl
      have hbit : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
        (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hz, hbit, Bool.or_false, show i % 8 = (i - 8) % 8 by omega]
      by_cases h64 : i < 64
      · simp [h64, show i ≥ 8 by omega, ih, show i - 8 < 64 by omega]
      · simp [h64]

/-- The rate bytes of a state, word by word. -/
theorem output_getD (st : KeccakState) (i k : Nat) (hi : i < 17) (hk : k < 8) :
    (((Dsig.Emit.Duplex.output st).drop (8 * i)).take 8).getD k 0 =
      (getLaneKs st i >>> (k * 8).toUInt64).toUInt8 := by
  unfold Dsig.Emit.Duplex.output
  rw [show Dsig.Emit.keccakRate = 136 from rfl, squeeze_eq st 136 0 (by decide)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop,
    List.getElem?_map, List.getElem?_range (show 8 * i + k < 136 by omega), Option.map_some, Option.getD_some,
    Nat.zero_add]
  rw [show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]

/-- **Word `i < 17` of a state's rate bytes is its lane `i`.** -/
theorem wordAt_output (st : KeccakState) (i : Nat) (hi : i < 17) :
    Dsig.Emit.Duplex.wordAt (Dsig.Emit.Duplex.output st) i = getLaneKs st i := by
  unfold Dsig.Emit.Duplex.wordAt
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, foldr_bytes_testBit]
  by_cases hj : j < 64
  · rw [output_getD st i (j / 8) hi (by omega), UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
    have hs : ((j / 8 * 8).toUInt64).toNat % 64 = j / 8 * 8 := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [hs, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hj, show j % 8 < 8 by omega, show j / 8 * 8 + j % 8 = j by omega]
  · have : (getLaneKs st i).toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (getLaneKs st i).toNat_lt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj, this]

/-! ## The two models in step -/

/-- The transcript model `t` and the word model `d` agree: the same lanes, the same pending
words, the same mode and position, at most 16 pending words and a read position at most 17. -/
structure Sim (t : KD) (d : TD) : Prop where
  lanes : ∀ j < 25, lanesOf t.st j = d.state.getD j 0#64
  pending : t.pending.map UInt64.toBitVec = d.pending
  plen : t.pending.length ≤ 16
  squeezing : t.squeezing = d.squeezing
  pos : t.pos = d.pos
  posle : t.squeezing = true → t.pos ≤ 17

/-- A call of the transcript model is a call of the word model over `perm 12`. -/
theorem sim_call (ks : KeccakState) (st : List (BitVec 64)) (hst : ∀ j < 25, lanesOf ks j = st.getD j 0#64)
    (sigma : List UInt64) (hs : sigma.length ≤ 16) :
    ∀ j < 25, lanesOf (Dsig.Emit.Duplex.call ks sigma) j =
      (TransparentDuplex.Duplex.call (perm 12) st (sigma.map UInt64.toBitVec)).getD j 0#64 := by
  intro j hj
  have hsig : sigma = (List.range sigma.length).map fun k => UInt64.ofBitVec ((sigma.getD k 0).toBitVec) := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp [List.getD_eq_getElem?_getD, h1]
  have := TransparentOpeningSound.call_lanes ks st hst (fun k => (sigma.getD k 0).toBitVec) sigma.length hs j hj
  rw [← hsig] at this
  have hf : (fun k => (sigma.getD k 0).toBitVec) = (fun i => (sigma.map UInt64.toBitVec).getD i 0#64) := by
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases sigma[i]? <;> rfl
  rw [this]
  unfold TransparentDuplex.Duplex.call
  rw [List.length_map, hf]

theorem sim_drop {t : KD} {d : TD} (h : Sim t d) :
    Sim { t with squeezing := false, pending := [] } { d with squeezing := false, pending := [] } :=
  ⟨h.lanes, rfl, by simp, rfl, h.pos, fun h => absurd h (by simp)⟩

theorem sim_doCall {t : KD} {d : TD} (h : Sim t d) :
    Sim { t.doCall t.pending with pending := [] }
      { d with state := TransparentDuplex.Duplex.call (perm 12) d.state d.pending, pending := [] } := by
  refine ⟨fun j hj => ?_, rfl, by simp, h.squeezing, h.pos, h.posle⟩
  show lanesOf (Dsig.Emit.Duplex.call t.st t.pending) j = _
  rw [← h.pending]
  exact sim_call t.st d.state h.lanes t.pending h.plen j hj

theorem sim_push {t : KD} {d : TD} (h : Sim t d) (hl : t.pending.length < 16) (w : BitVec 64) :
    Sim { t with pending := t.pending ++ [UInt64.ofBitVec w] } { d with pending := d.pending ++ [w] } :=
  ⟨h.lanes, by simp [← h.pending], by simp; omega, h.squeezing, h.pos, h.posle⟩

theorem sim_absorb {t : KD} {d : TD} (h : Sim t d) (w : BitVec 64) :
    Sim (Dsig.Emit.Duplex.absorb t (UInt64.ofBitVec w)) (d.absorb (perm 12) w) := by
  have step2 : ∀ (t1 : KD) (d1 : TD), Sim t1 d1 → t1.squeezing = false →
      Sim (Dsig.Emit.Duplex.absorb t1 (UInt64.ofBitVec w)) (TransparentDuplex.Duplex.absorb (perm 12) d1 w) := by
    intro t1 d1 h1 hs1
    have hd1 : d1.squeezing = false := h1.squeezing ▸ hs1
    unfold Dsig.Emit.Duplex.absorb TransparentDuplex.Duplex.absorb
    rw [hs1, hd1]
    simp only [Bool.false_eq_true, ite_false, Dsig.Emit.Duplex.blockWords]
    have hl : d1.pending.length = t1.pending.length := by rw [← h1.pending, List.length_map]
    by_cases hc : t1.pending.length = 16
    · rw [ite_eq_left hc, ite_eq_left (hl.trans hc)]
      exact sim_push (sim_doCall h1) (by simp [Dsig.Emit.Duplex.Duplex.doCall]) w
    · rw [ite_eq_right hc, ite_eq_right (by rw [hl]; exact hc)]
      exact sim_push h1 (by have := h1.plen; omega) w
  cases hs : t.squeezing
  · exact step2 t d h hs
  · have hd : d.squeezing = true := h.squeezing ▸ hs
    have e1 : Dsig.Emit.Duplex.absorb t (UInt64.ofBitVec w) =
        Dsig.Emit.Duplex.absorb { t with squeezing := false, pending := [] } (UInt64.ofBitVec w) := by
      unfold Dsig.Emit.Duplex.absorb; simp [hs]
    have e2 : TransparentDuplex.Duplex.absorb (perm 12) d w =
        TransparentDuplex.Duplex.absorb (perm 12) { d with squeezing := false, pending := [] } w := by
      unfold TransparentDuplex.Duplex.absorb; simp [hd]
    rw [e1, e2]
    exact step2 _ _ (sim_drop h) rfl

theorem toBitVec_wordAt (st : KeccakState) (i : Nat) (hi : i < 17) :
    (Dsig.Emit.Duplex.wordAt (Dsig.Emit.Duplex.output st) i).toBitVec = lanesOf st i := by
  rw [wordAt_output st i hi]; rfl

theorem sim_draw {t : KD} {d : TD} (h : Sim t d) :
    Sim (Dsig.Emit.Duplex.draw t).2 (d.draw (perm 12)).2 ∧
      (Dsig.Emit.Duplex.draw t).1.toBitVec = (d.draw (perm 12)).1 := by
  unfold Dsig.Emit.Duplex.draw Dsig.Emit.Duplex.drawCall TransparentDuplex.Duplex.draw
  rw [← h.squeezing, ← h.pos]
  cases hs : t.squeezing
  · have hc := sim_doCall h
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨⟨hc.lanes, rfl, by simp, rfl, rfl, fun _ => by simp [Dsig.Emit.Duplex.Duplex.doCall]⟩, ?_⟩
    show (Dsig.Emit.Duplex.wordAt (Dsig.Emit.Duplex.output (Dsig.Emit.Duplex.call t.st t.pending)) 0).toBitVec = _
    rw [toBitVec_wordAt _ 0 (by decide)]
    exact hc.lanes 0 (by decide)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hp := h.posle hs
    by_cases h17 : t.pos = 17
    · have hc : ∀ jj < 25, lanesOf (Dsig.Emit.Duplex.call t.st []) jj =
          (TransparentDuplex.Duplex.call (perm 12) d.state []).getD jj 0#64 := fun jj hj => by
        have := sim_call t.st d.state h.lanes [] (by simp) jj hj
        simpa using this
      simp only [Dsig.Emit.Duplex.rateWords, h17, ↓reduceIte]
      refine ⟨⟨hc, h.pending, h.plen, by simp only [Dsig.Emit.Duplex.Duplex.doCall]; exact hs, rfl,
        fun _ => by simp⟩, ?_⟩
      show (Dsig.Emit.Duplex.wordAt (Dsig.Emit.Duplex.output (Dsig.Emit.Duplex.call t.st [])) 0).toBitVec = _
      rw [toBitVec_wordAt _ 0 (by decide)]
      exact hc 0 (by decide)
    · simp only [Dsig.Emit.Duplex.rateWords, h17, ↓reduceIte]
      refine ⟨⟨h.lanes, h.pending, h.plen, h.squeezing, by show t.pos + 1 = d.pos + 1; rw [h.pos],
        fun _ => by show t.pos + 1 ≤ 17; omega⟩, ?_⟩
      rw [toBitVec_wordAt _ t.pos (by omega), h.lanes t.pos (by omega), h.pos]

/-- The duplex of a duplex transcript (the statements below take `.duplex` transcripts; a chain
transcript has none and reads as the initial duplex). -/
def duplexOf : Transcript → Dsig.Emit.Duplex.Duplex
  | .duplex d => d
  | .chain _ => Dsig.Emit.Duplex.init

theorem sim_align {t : KD} {d : TD} (h : Sim t d) :
    Sim (duplexOf (Transcript.align (.duplex t))) (d.align (perm 12)) := by
  simp only [Transcript.align, duplexOf]
  unfold TransparentDuplex.Duplex.align
  have hl : d.pending.length = t.pending.length := by rw [← h.pending, List.length_map]
  have hc : (!t.squeezing && !t.pending.isEmpty) = (!d.squeezing && decide (d.pending.length > 0)) := by
    rw [← h.squeezing, hl]
    cases t.pending <;> simp
  dsimp only
  rw [hc]
  split
  · have := sim_doCall h
    exact ⟨this.lanes, rfl, by simp, rfl, rfl, fun h => absurd h (by simp)⟩
  · exact ⟨h.lanes, rfl, by simp, rfl, rfl, fun h => absurd h (by simp)⟩

/-- The transcript model on an event list: the words drawn, in order, and the transcript after
it. An absorbed word is `absorbWord` of its value, a draw `drawWord`, an alignment `align`. -/
def runT : List Event → Transcript → List UInt64 × Transcript
  | [], t => ([], t)
  | .absorb w :: es, t => runT es (t.absorbWord w.toNat)
  | .draw :: es, t =>
    (t.drawWord64.1 :: (runT es t.drawWord64.2).1, (runT es t.drawWord64.2).2)
  | .align :: es, t => runT es t.align

theorem ofNat_toNat (w : BitVec 64) : UInt64.ofNat w.toNat = UInt64.ofBitVec w := by
  apply UInt64.eq_of_toBitVec_eq
  simp

/-- **The transcript model is the word model.** From agreeing states, the two models draw the
same words on every event list and end agreeing. -/
theorem runT_sim : ∀ (es : List Event) (t : Dsig.Emit.Duplex.Duplex) (d : TD), Sim t d →
    Sim (duplexOf (runT es (.duplex t)).2) (TransparentDuplex.Duplex.run (perm 12) es d).2 ∧
      (runT es (.duplex t)).1.map UInt64.toBitVec = (TransparentDuplex.Duplex.run (perm 12) es d).1
  | [], _, _, h => ⟨h, rfl⟩
  | .absorb w :: es, t, d, h => by
    simp only [runT, TransparentDuplex.Duplex.run]
    apply runT_sim es
    show Sim (Dsig.Emit.Duplex.absorb t (UInt64.ofNat w.toNat)) _
    rw [ofNat_toNat]
    exact sim_absorb h w
  | .draw :: es, t, d, h => by
    simp only [runT, TransparentDuplex.Duplex.run, List.map_cons, Transcript.drawWord64]
    obtain ⟨h1, h2⟩ := sim_draw h
    obtain ⟨i1, i2⟩ := runT_sim es (Dsig.Emit.Duplex.draw t).2 _ h1
    exact ⟨i1, by rw [h2, i2]⟩
  | .align :: es, t, d, h => by
    simp only [runT, TransparentDuplex.Duplex.run]
    exact runT_sim es _ _ (sim_align h)

theorem runT_append : ∀ (es₁ es₂ : List Event) (t : Transcript),
    runT (es₁ ++ es₂) t = ((runT es₁ t).1 ++ (runT es₂ (runT es₁ t).2).1, (runT es₂ (runT es₁ t).2).2)
  | [], _, _ => rfl
  | .absorb _ :: es, es₂, t => runT_append es es₂ _
  | .draw :: es, es₂, t => by
    simp only [List.cons_append, runT]
    rw [runT_append es es₂]
  | .align :: es, es₂, t => runT_append es es₂ _

/-- **The words drawn from a resumed state.** From a transcript whose state has the lanes of
`st0`, nothing pending and nothing read, with `A` holding the absorbed words of `es` in order:
the transcript model draws as many words as the cursor gives draw offsets, and the `k`-th word
drawn is `squeezedFrom (perm 12) A calls st0 0 0` at the `k`-th offset, below `17 * drawn calls`,
`calls` the cursor's call table. -/
theorem runT_draws (es : List Event) (A : Nat → BitVec 64)
    (hA : ∀ k (h : k < (absorbs es).length), A k = (absorbs es)[k]) (t₀ : Dsig.Emit.Duplex.Duplex)
    (st0 : List (BitVec 64)) (hsim : Sim t₀ ⟨st0, [], false, 0⟩) :
    (runT es (.duplex t₀)).1.length = (cursorRun es {}).doffs.length ∧
      ∀ k < (runT es (.duplex t₀)).1.length,
        ((runT es (.duplex t₀)).1.getD k 0).toBitVec =
            squeezedFrom (perm 12) A (cursorRun es {}).calls st0 0 0 ((cursorRun es {}).doffs.getD k 0) ∧
          (cursorRun es {}).doffs.getD k 0 < 17 * drawn (cursorRun es {}).calls := by
  obtain ⟨-, -, -, i4, i5⟩ := TransparentDuplex.run_inv (perm 12) A st0 es ⟨st0, [], false, 0⟩ {} []
    (TransparentDuplex.inv_new (perm 12) A st0) (fun k hk => by
      rw [show ({} : TransparentVm.Cursor).apos = 0 from rfl, Nat.zero_add]; exact hA k hk)
  obtain ⟨-, hm⟩ := runT_sim es t₀ _ hsim
  rw [List.nil_append] at i5
  have hlen : (runT es (.duplex t₀)).1.length = (TransparentDuplex.Duplex.run (perm 12) es ⟨st0, [], false, 0⟩).1.length := by
    rw [← hm, List.length_map]
  refine ⟨hlen.trans i4, fun k hk => ?_⟩
  obtain ⟨e1, e2⟩ := i5 k (by omega) (by omega)
  have hx : ((runT es (.duplex t₀)).1.getD k 0).toBitVec = (TransparentDuplex.Duplex.run (perm 12) es ⟨st0, [], false, 0⟩).1[k]'(by omega) := by
    simp only [← hm, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hd : (cursorRun es {}).doffs.getD k 0 = (cursorRun es {}).doffs[k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hx, hd]
  exact ⟨e1, e2⟩

#assert_std_axioms foldr_bytes_testBit output_getD wordAt_output sim_call sim_absorb sim_draw sim_align runT_sim
  runT_append runT_draws

/-! ## The opening's transcript as events over its arena

`coinsO r offs` is the event list `coinsBound` runs on the proof `arenaProof` reads from the
arena, each absorbed word named by its arena offset (`none`: a zero word, where the proof reads a
field past the offsets the plan has): the lane values, the two coins `eta` and `alpha`, the fold
rounds stage by stage with an inner root after every stage but the last, the final polynomial,
the tail rounds, the nonce and the grinding word, and the queries. -/

open Dsig.Spine.BinPcsVerify (Proof Coins coinsBound foldStages runRounds foldRound tailRound sampleQueries le64
  leNat totalFolds)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open PanZk.Zkvm.SemVmTranscript (StreamOffsets TxPlan)
open PanZk.Zkvm.TransparentOpeningSound (extW digestW arenaProof resumed)
open PanZk.Zkvm.TransparentOpening (OEv wordsO drawsO pairO foldRoundO tailRoundO roundsO stagesO lanesO finalO coinsO
  coinWords extN mkCoins oCursor absOffs copyPos coinPos qBaseOf coinsChecked)
open Dsig.BinField (BinExt320 GF2_64)

/-- The word at an offset of `W` (`none`: zero). -/
def wordOf (W : Nat → BitVec 64) : Option Nat → BitVec 64
  | some o => W o
  | none => 0#64

def OEv.inst (W : Nat → BitVec 64) : OEv → Event
  | .abs o => .absorb (wordOf W o)
  | .draw => .draw

/-- Five drawn words from `k` as a field value. -/
def ofDraws (ds : List UInt64) (k : Nat) : BinExt320 :=
  BinExt320.ofWords (ds.getD k 0).toNat (ds.getD (k + 1) 0).toNat (ds.getD (k + 2) 0).toNat
    (ds.getD (k + 3) 0).toNat (ds.getD (k + 4) 0).toNat

/-- The number of draws of an event list. -/
def nDraws : List Event → Nat
  | [] => 0
  | .draw :: es => nDraws es + 1
  | _ :: es => nDraws es

theorem runT_length : ∀ (es : List Event) (t : Transcript), (runT es t).1.length = nDraws es
  | [], _ => rfl
  | .absorb _ :: es, t => runT_length es _
  | .draw :: es, t => by simp only [runT, List.length_cons, nDraws, runT_length es]
  | .align :: es, t => runT_length es _

theorem nDraws_append : ∀ (es₁ es₂ : List Event), nDraws (es₁ ++ es₂) = nDraws es₁ + nDraws es₂
  | [], _ => by simp [nDraws]
  | .absorb _ :: es, es₂ => nDraws_append es es₂
  | .draw :: es, es₂ => by simp only [List.cons_append, nDraws, nDraws_append es es₂]; omega
  | .align :: es, es₂ => nDraws_append es es₂

theorem runT_absorbs : ∀ (ws : List (BitVec 64)) (t : Transcript),
    runT (ws.map Event.absorb) t = ([], t.absorbWords (ws.map BitVec.toNat))
  | [], _ => rfl
  | w :: ws, t => by
    simp only [List.map_cons, runT]
    rw [runT_absorbs ws]
    rfl

theorem wordsO_inst (W : Nat → BitVec 64) (o : Option Nat) (n : Nat) :
    (wordsO o n).map (OEv.inst W) = ((List.range n).map fun i => wordOf W (o.map (· + i))).map Event.absorb := by
  simp [wordsO, OEv.inst]

theorem getD_append_left {α : Type} (l₁ l₂ : List α) (d : α) (k : Nat) (h : k < l₁.length) :
    (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type} (l₁ l₂ : List α) (d : α) (k : Nat) :
    (l₁ ++ l₂).getD (l₁.length + k) d = l₂.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem ofDraws_append_right (l₁ l₂ : List UInt64) (k : Nat) : ofDraws (l₁ ++ l₂) (l₁.length + k) = ofDraws l₂ k := by
  unfold ofDraws
  simp only [show ∀ j, l₁.length + k + j = l₁.length + (k + j) from fun j => by omega, getD_append_right]

theorem ofDraws_append_left (l₁ l₂ : List UInt64) (k : Nat) (h : k + 4 < l₁.length) :
    ofDraws (l₁ ++ l₂) k = ofDraws l₁ k := by
  unfold ofDraws
  rw [getD_append_left _ _ _ _ (by omega), getD_append_left _ _ _ _ (by omega), getD_append_left _ _ _ _ (by omega),
    getD_append_left _ _ _ _ (by omega), getD_append_left _ _ _ _ (by omega)]

theorem challengeExt_runT (t : Transcript) :
    t.challengeExt = (ofDraws (runT (List.replicate 5 Event.draw) t).1 0, (runT (List.replicate 5 Event.draw) t).2) :=
  rfl

/-- The field value at an offset (`none`: zero). -/
def extOf (W : Nat → BitVec 64) : Option Nat → BinExt320
  | some o => extW W o
  | none => Dsig.Piop.CommRingOps.zero

/-- A round message at an offset: two field values five words apart (`none`: zeros). -/
def pairOf (W : Nat → BitVec 64) (o : Option Nat) : BinExt320 × BinExt320 :=
  (extOf W o, extOf W (o.map (· + 5)))

theorem runT_abs (W : Nat → BitVec 64) (l : List (Option Nat)) (t : Transcript) :
    runT ((l.map OEv.abs).map (OEv.inst W)) t = ([], t.absorbWords (l.map fun o => (wordOf W o).toNat)) := by
  rw [List.map_map, show (OEv.inst W ∘ OEv.abs) = Event.absorb ∘ wordOf W from rfl, ← List.map_map, runT_absorbs,
    List.map_map]
  rfl

theorem wordsO_eq (o : Option Nat) (n : Nat) : wordsO o n = ((List.range n).map fun i => o.map (· + i)).map OEv.abs := by
  simp [wordsO]

theorem absorbExt_extOf (W : Nat → BitVec 64) (o : Option Nat) (t : Transcript) :
    t.absorbExt (extOf W o) = t.absorbWords ((List.range 5).map fun i => (wordOf W (o.map (· + i))).toNat) := by
  unfold Transcript.absorbExt
  congr 1
  cases o with
  | none => rfl
  | some o =>
    simp only [extOf, extW, BinExt320.ofWords, GF2_64.ofNat, List.map_cons, List.map_nil, Option.map_some, wordOf,
      Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl

theorem absorbWords_append (t : Transcript) (a b : List Nat) :
    t.absorbWords (a ++ b) = (t.absorbWords a).absorbWords b := by
  unfold Transcript.absorbWords; rw [List.foldl_append]

/-- Absorbing a round message read at an offset is the run of its ten absorb events. -/
theorem pair_runT (W : Nat → BitVec 64) (o : Option Nat) (t : Transcript) :
    runT ((pairO o).map (OEv.inst W)) t = ([], t.absorbExts [(pairOf W o).1, (pairOf W o).2]) := by
  rw [pairO, wordsO_eq, wordsO_eq, ← List.map_append, runT_abs]
  refine Prod.ext rfl ?_
  show t.absorbWords _ = Transcript.absorbExts t _
  unfold Transcript.absorbExts
  simp only [List.foldl_cons, List.foldl_nil, pairOf, absorbExt_extOf, List.map_append, absorbWords_append,
    List.map_map]
  rfl

theorem runT_rep5_10 (t : Transcript) :
    runT (List.replicate 10 Event.draw) t =
      ((runT (List.replicate 5 Event.draw) t).1 ++
          (runT (List.replicate 5 Event.draw) (runT (List.replicate 5 Event.draw) t).2).1,
        (runT (List.replicate 5 Event.draw) (runT (List.replicate 5 Event.draw) t).2).2) := by
  rw [show List.replicate 10 Event.draw = List.replicate 5 Event.draw ++ List.replicate 5 Event.draw from rfl,
    runT_append]

theorem drawsO_inst (W : Nat → BitVec 64) (n : Nat) : (drawsO n).map (OEv.inst W) = List.replicate n Event.draw := by
  simp [drawsO, OEv.inst]

theorem nDraws_rep (n : Nat) : nDraws (List.replicate n Event.draw) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, nDraws, ih]

/-- **A fold round is the run of its events**: the message absorbed, then `(alpha_j, beta_j)`, the
draws' first and second five words. -/
theorem foldRound_runT (W : Nat → BitVec 64) (offs : StreamOffsets) (pf : Proof)
    (hsc : ∀ i, pf.sumcheck.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.sumcheck[i]?)
    (htm : ∀ i, pf.terms.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.terms[i]?)
    (i : Nat) (t : Transcript) :
    foldRound pf i t = ((ofDraws (runT ((foldRoundO offs i).map (OEv.inst W)) t).1 0,
      ofDraws (runT ((foldRoundO offs i).map (OEv.inst W)) t).1 5), (runT ((foldRoundO offs i).map (OEv.inst W)) t).2) := by
  unfold foldRound
  rw [hsc, htm]
  simp only [pairOf]
  rw [foldRoundO, List.map_append, List.map_append, runT_append, runT_append, pair_runT, pair_runT, drawsO_inst,
    runT_rep5_10]
  simp only [pairOf, List.nil_append]
  rw [challengeExt_runT, challengeExt_runT]
  dsimp only
  rw [ofDraws_append_left _ _ 0 (by rw [runT_length, nDraws_rep]; decide)]
  have h5 := ofDraws_append_right (runT (List.replicate 5 Event.draw)
      (((t.absorbExts [extOf W offs.sumcheck[i]?, extOf W (Option.map (fun x => x + 5) offs.sumcheck[i]?)]).absorbExts
        [extOf W offs.terms[i]?, extOf W (Option.map (fun x => x + 5) offs.terms[i]?)]))).1
    (runT (List.replicate 5 Event.draw) (runT (List.replicate 5 Event.draw)
      (((t.absorbExts [extOf W offs.sumcheck[i]?, extOf W (Option.map (fun x => x + 5) offs.sumcheck[i]?)]).absorbExts
        [extOf W offs.terms[i]?, extOf W (Option.map (fun x => x + 5) offs.terms[i]?)]))).2).1 0
  rw [runT_length, nDraws_rep, Nat.add_zero] at h5
  rw [h5]

theorem roundsO_map {α β : Type} (h : α → β) (f : Nat → List α) :
    ∀ (i n : Nat), (roundsO f i n).map h = roundsO (fun i => (f i).map h) i n
  | _, 0 => rfl
  | i, n + 1 => by simp only [roundsO, List.map_append, roundsO_map h f (i + 1) n]

theorem drop_append_len {α : Type} (l₁ l₂ : List α) (k : Nat) : (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  rw [← List.drop_drop, List.drop_left]

/-- **Rounds are the run of their events.** A round function `f` that is the run of events `g i`
drawing `m` words, whose value `val` reads at most its first `m` drawn words: `runRounds f i n`
is the run of the rounds' events, the `j`-th value read from the drawn words after the `j`-th
`m`. -/
theorem runRounds_runT (f : Nat → Transcript → (BinExt320 × BinExt320) × Transcript) (g : Nat → List Event)
    (m : Nat) (val : List UInt64 → BinExt320 × BinExt320) (hf : ∀ i t, f i t = (val (runT (g i) t).1, (runT (g i) t).2))
    (hm : ∀ i t, (runT (g i) t).1.length = m) (hval : ∀ l₁ l₂, m ≤ l₁.length → val (l₁ ++ l₂) = val l₁) :
    ∀ (n i : Nat) (t : Transcript), Dsig.Spine.BinPcsVerify.runRounds f i n t =
      ((List.range n).map fun j => val ((runT (roundsO g i n) t).1.drop (m * j)), (runT (roundsO g i n) t).2)
  | 0, _, _ => rfl
  | n + 1, i, t => by
    simp only [Dsig.Spine.BinPcsVerify.runRounds, roundsO]
    rw [hf, runRounds_runT f g m val hf hm hval n (i + 1), runT_append]
    dsimp only
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine Prod.ext ?_ rfl
    dsimp only
    rw [Nat.mul_zero, List.drop_zero, hval _ _ (by rw [hm]; exact Nat.le_refl _)]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    rw [show m * (j + 1) = (runT (g i) t).1.length + m * j by rw [hm, Nat.mul_succ, Nat.add_comm], drop_append_len]

theorem ofDraws_drop (l : List UInt64) (k j : Nat) : ofDraws (l.drop k) j = ofDraws l (k + j) := by
  unfold ofDraws
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

theorem nDraws_abs (W : Nat → BitVec 64) (l : List (Option Nat)) : nDraws ((l.map OEv.abs).map (OEv.inst W)) = 0 := by
  rw [← runT_length _ (.duplex Dsig.Emit.Duplex.init), runT_abs]; rfl

theorem nDraws_wordsO (W : Nat → BitVec 64) (o : Option Nat) (n : Nat) : nDraws ((wordsO o n).map (OEv.inst W)) = 0 := by
  rw [wordsO_eq, nDraws_abs]

theorem nDraws_pairO (W : Nat → BitVec 64) (o : Option Nat) : nDraws ((pairO o).map (OEv.inst W)) = 0 := by
  rw [pairO, List.map_append, nDraws_append, nDraws_wordsO, nDraws_wordsO]

theorem nDraws_foldRoundO (W : Nat → BitVec 64) (offs : StreamOffsets) (i : Nat) :
    nDraws ((foldRoundO offs i).map (OEv.inst W)) = 10 := by
  rw [foldRoundO, List.map_append, List.map_append, nDraws_append, nDraws_append, nDraws_pairO, nDraws_pairO,
    drawsO_inst, nDraws_rep]

theorem nDraws_tailRoundO (W : Nat → BitVec 64) (offs : StreamOffsets) (i : Nat) :
    nDraws ((tailRoundO offs i).map (OEv.inst W)) = 5 := by
  rw [tailRoundO, List.map_append, nDraws_append, nDraws_pairO, drawsO_inst, nDraws_rep]

theorem nDraws_roundsO (g : Nat → List Event) (m : Nat) (hg : ∀ i, nDraws (g i) = m) :
    ∀ (i n : Nat), nDraws (roundsO g i n) = m * n
  | _, 0 => rfl
  | i, n + 1 => by rw [roundsO, nDraws_append, hg, nDraws_roundsO g m hg (i + 1) n, Nat.mul_succ, Nat.add_comm]

theorem length_flatMap_range8 {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 8) :
    ∀ n, ((List.range n).flatMap f).length = 8 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, length_flatMap_range8 f hf n,
      hf, Nat.mul_succ]

/-- The leaves of a flattened table of eight-word rows: row `i` is the eight words from `8 i`. -/
theorem flatMap_drop_take {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 8) :
    ∀ (n i : Nat), i < n → (((List.range n).flatMap f).drop (8 * i)).take 8 = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hl : ((List.range n).flatMap f).length = 8 * n := length_flatMap_range8 f hf n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hi : i < n
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
        flatMap_drop_take f hf n i hi]
    · rw [show i = n by omega, List.drop_left' hl, List.take_of_length_le (by rw [hf]; exact Nat.le_refl 8)]

theorem le64_length (n : Nat) : (le64 n).length = 8 := by simp [le64]

theorem leNat_digits8 (x : Nat) : ∀ (k s : Nat),
    leNat ((List.range' s k).map fun i => ((x >>> (8 * i)) % 256).toUInt8) = (x >>> (8 * s)) % 256 ^ k
  | 0, s => by simp [leNat, Nat.mod_one]
  | k + 1, s => by
    rw [List.range'_succ, List.map_cons]
    show (((x >>> (8 * s)) % 256).toUInt8).toNat + 256 * leNat ((List.range' (s + 1) k).map fun i =>
      ((x >>> (8 * i)) % 256).toUInt8) = _
    have e1 : (((x >>> (8 * s)) % 256).toUInt8).toNat = (x >>> (8 * s)) % 256 := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat']
    have e2 : x >>> (8 * (s + 1)) = (x >>> (8 * s)) / 256 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        show 8 * (s + 1) = 8 * s + 8 by omega, Nat.pow_add]
    rw [leNat_digits8 x k (s + 1), Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul, e1, e2]

theorem leNat_le64 (n : Nat) : leNat (le64 n) = n % 2 ^ 64 := by
  have := leNat_digits8 n 8 0
  rw [Nat.mul_zero, Nat.shiftRight_zero, show (256 : Nat) ^ 8 = 2 ^ 64 by decide] at this
  rw [← this, le64, List.range_eq_range']

/-- The digest at an offset (`none`: the empty digest). -/
def digestOf (dw : Nat) (W : Nat → BitVec 64) : Option Nat → List UInt8
  | some o => digestW dw W o
  | none => []

theorem absorbDigest_digestOf (dw : Nat) (W : Nat → BitVec 64) (o : Option Nat) (t : Transcript) :
    t.absorbDigest (8 * dw) (digestOf dw W o) =
      t.absorbWords ((List.range dw).map fun i => (wordOf W (o.map (· + i))).toNat) := by
  unfold Transcript.absorbDigest
  rw [show 8 * dw / 8 = dw by omega]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi6 := List.mem_range.mp hi
  cases o with
  | none => simp [digestOf, wordOf, leNat]
  | some o =>
    simp only [digestOf, digestW, Option.map_some, wordOf]
    rw [flatMap_drop_take (fun i => le64 (W (o + i)).toNat) (fun _ => le64_length _) dw i hi6, leNat_le64,
      Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- A tail round is the run of its events: the message absorbed, then `r_j`. -/
theorem tailRound_runT (W : Nat → BitVec 64) (offs : StreamOffsets) (pf : Proof)
    (hsc : ∀ i, pf.sumcheck.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.sumcheck[i]?)
    (i : Nat) (t : Transcript) :
    tailRound pf i t = ((ofDraws (runT ((tailRoundO offs i).map (OEv.inst W)) t).1 0, Dsig.Piop.CommRingOps.zero),
      (runT ((tailRoundO offs i).map (OEv.inst W)) t).2) := by
  unfold tailRound
  rw [hsc]
  simp only [pairOf]
  rw [tailRoundO, List.map_append, runT_append, pair_runT, drawsO_inst]
  simp only [pairOf, List.nil_append]
  rw [challengeExt_runT]

theorem valF_append (l₁ l₂ : List UInt64) (h : 10 ≤ l₁.length) :
    (ofDraws (l₁ ++ l₂) 0, ofDraws (l₁ ++ l₂) 5) = (ofDraws l₁ 0, ofDraws l₁ 5) := by
  rw [ofDraws_append_left _ _ 0 (by omega), ofDraws_append_left _ _ 5 (by omega)]

theorem digest_runT (dw : Nat) (W : Nat → BitVec 64) (o : Option Nat) (t : Transcript) :
    runT ((wordsO o dw).map (OEv.inst W)) t = ([], t.absorbDigest (8 * dw) (digestOf dw W o)) := by
  rw [wordsO_eq, runT_abs, absorbDigest_digestOf, List.map_map]
  rfl

/-- **The fold rounds of all stages are the run of their events**, an inner root absorbed after
every stage but the last: round `j`'s `(alpha_j, beta_j)` are the drawn words after the `j`-th
ten. -/
theorem foldStages_runT (dw : Nat) (W : Nat → BitVec 64) (offs : StreamOffsets) (pf : Proof)
    (hsc : ∀ i, pf.sumcheck.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.sumcheck[i]?)
    (htm : ∀ i, pf.terms.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.terms[i]?)
    (hroots : ∀ s, pf.roots.getD s [] = digestOf dw W offs.innerRoots[s]?) (nStages : Nat) :
    ∀ (ks : List Nat) (s i : Nat) (t : Transcript),
      foldStages (8 * dw) pf nStages ks s i t =
        ((List.range ks.sum).map fun j =>
            (ofDraws ((runT ((stagesO dw offs nStages ks s i).map (OEv.inst W)) t).1.drop (10 * j)) 0,
              ofDraws ((runT ((stagesO dw offs nStages ks s i).map (OEv.inst W)) t).1.drop (10 * j)) 5),
          (runT ((stagesO dw offs nStages ks s i).map (OEv.inst W)) t).2) ∧
      (runT ((stagesO dw offs nStages ks s i).map (OEv.inst W)) t).1.length = 10 * ks.sum
  | [], _, _, _ => ⟨rfl, rfl⟩
  | k :: ks, s, i, t => by
    have hR := runRounds_runT (foldRound pf) (fun i => (foldRoundO offs i).map (OEv.inst W)) 10
      (fun ds => (ofDraws ds 0, ofDraws ds 5)) (foldRound_runT W offs pf hsc htm)
      (fun i t => by rw [runT_length, nDraws_foldRoundO]) (fun l₁ l₂ h => valF_append l₁ l₂ h) k i t
    have hRl : (runT (roundsO (fun i => (foldRoundO offs i).map (OEv.inst W)) i k) t).1.length = 10 * k := by
      rw [runT_length, nDraws_roundsO _ 10 (fun i => nDraws_foldRoundO W offs i)]
    have hroot : ∀ t1 : Transcript, (if s + 1 < nStages then t1.absorbDigest (8 * dw) (pf.roots.getD s []) else t1) =
        (runT ((if s + 1 < nStages then wordsO offs.innerRoots[s]? dw else []).map (OEv.inst W)) t1).2 ∧
        (runT ((if s + 1 < nStages then wordsO offs.innerRoots[s]? dw else []).map (OEv.inst W)) t1).1 = [] := by
      intro t1
      split
      · rw [digest_runT dw, hroots]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    obtain ⟨hr1, hr2⟩ := hroot (runT (roundsO (fun i => (foldRoundO offs i).map (OEv.inst W)) i k) t).2
    obtain ⟨hS, hSl⟩ := foldStages_runT dw W offs pf hsc htm hroots nStages ks (s + 1) (i + k)
      (runT ((if s + 1 < nStages then wordsO offs.innerRoots[s]? dw else []).map (OEv.inst W))
        (runT (roundsO (fun i => (foldRoundO offs i).map (OEv.inst W)) i k) t).2).2
    rw [foldStages, hR]
    dsimp only
    rw [hr1, hS]
    dsimp only
    rw [stagesO, List.map_append, List.map_append, roundsO_map, runT_append, runT_append, hr2]
    generalize (runT ((stagesO dw offs nStages ks (s + 1) (i + k)).map (OEv.inst W))
      (runT ((if s + 1 < nStages then wordsO offs.innerRoots[s]? dw else []).map (OEv.inst W))
        (runT (roundsO (fun i => (foldRoundO offs i).map (OEv.inst W)) i k) t).2).2).1 = D3 at hSl ⊢
    generalize (runT (roundsO (fun i => (foldRoundO offs i).map (OEv.inst W)) i k) t).1 = D1 at hRl ⊢
    simp only [List.nil_append, List.append_nil, List.length_append, List.length_nil, Nat.add_zero, List.sum_cons]
    refine ⟨Prod.ext ?_ rfl, by rw [hRl, hSl, Nat.mul_add]⟩
    dsimp only
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [List.drop_append_of_le_length (by omega), valF_append _ _ (by rw [List.length_drop]; omega)]
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      rw [show 10 * (k + j) = D1.length + 10 * j by rw [hRl, Nat.mul_add], drop_append_len]

/-- A sampled query: the low `bits` bits of a drawn word (`challengeIndex`). -/
def qv (bits : Nat) (w : UInt64) : Nat := if bits = 0 then 0 else w.toNat % 2 ^ bits

theorem sampleQueries_runT (bits : Nat) : ∀ (n : Nat) (t : Transcript),
    sampleQueries bits n t =
      ((List.range n).map fun i => qv bits ((runT (List.replicate n Event.draw) t).1.getD i 0),
        (runT (List.replicate n Event.draw) t).2)
  | 0, _ => rfl
  | n + 1, t => by
    simp only [sampleQueries, List.replicate_succ, runT]
    rw [show t.challengeIndex bits = (qv bits t.drawWord64.1, t.drawWord64.2) from rfl,
      sampleQueries_runT bits n]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.getD_cons_zero]
    rfl

theorem absorbExts_cons (t : Transcript) (a : BinExt320) (as : List BinExt320) :
    t.absorbExts (a :: as) = (t.absorbExt a).absorbExts as := rfl

/-- Absorbing field values read at offsets is absorbing their words. -/
theorem absorbExts_extW (W : Nat → BitVec 64) (h : Nat → Nat) :
    ∀ (xs : List Nat) (t : Transcript), t.absorbExts (xs.map fun x => extW W (h x)) =
      t.absorbWords (xs.flatMap fun x => (List.range 5).map fun i => (W (h x + i)).toNat)
  | [], _ => rfl
  | x :: xs, t => by
    have e := absorbExt_extOf W (some (h x)) t
    simp only [extOf, Option.map_some, wordOf] at e
    rw [List.map_cons, absorbExts_cons, e, absorbExts_extW W h xs, List.flatMap_cons, absorbWords_append]

theorem lanes_runT (W : Nat → BitVec 64) (offs : StreamOffsets) (t : Transcript) :
    (offs.lanes.map fun o => (List.range 64).map fun u => extW W (o + 5 * u)).foldl (fun t s => t.absorbExts s) t =
      (runT ((lanesO offs).map (OEv.inst W)) t).2 ∧ (runT ((lanesO offs).map (OEv.inst W)) t).1 = [] := by
  have hl : lanesO offs = (offs.lanes.flatMap fun o => (List.range 64).flatMap fun u =>
      (List.range 5).map fun i => some (o + 5 * u + i)).map OEv.abs := by
    simp [lanesO, wordsO, List.map_flatMap, Function.comp_def]
  have e : ((offs.lanes.flatMap fun o => (List.range 64).flatMap fun u =>
      (List.range 5).map fun i => some (o + 5 * u + i)).map fun o => (wordOf W o).toNat) =
      offs.lanes.flatMap fun o => (List.range 64).flatMap fun u => (List.range 5).map fun i => (W (o + 5 * u + i)).toNat := by
    simp [List.map_flatMap, wordOf, Function.comp_def]
  rw [hl, runT_abs, e]
  refine ⟨?_, rfl⟩
  dsimp only
  generalize offs.lanes = ls
  induction ls generalizing t with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons, List.foldl_cons, List.flatMap_cons, absorbWords_append, ih,
      absorbExts_extW W (fun u => o + 5 * u) (List.range 64) t]

theorem final_runT (W : Nat → BitVec 64) (r : Row) (offs : StreamOffsets) (t : Transcript) :
    t.absorbExts ((List.range (2 ^ r.finalVars + 1)).map fun i => extW W (offs.finalPos + 5 * i)) =
      (runT ((finalO r offs).map (OEv.inst W)) t).2 ∧ (runT ((finalO r offs).map (OEv.inst W)) t).1 = [] := by
  have hl : finalO r offs = ((List.range (2 ^ r.finalVars + 1)).flatMap fun i =>
      (List.range 5).map fun j => some (offs.finalPos + 5 * i + j)).map OEv.abs := by
    simp [finalO, wordsO, List.map_flatMap, Function.comp_def]
  have e : (((List.range (2 ^ r.finalVars + 1)).flatMap fun i =>
      (List.range 5).map fun j => some (offs.finalPos + 5 * i + j)).map fun o => (wordOf W o).toNat) =
      (List.range (2 ^ r.finalVars + 1)).flatMap fun i => (List.range 5).map fun j => (W (offs.finalPos + 5 * i + j)).toNat := by
    simp [List.map_flatMap, wordOf, Function.comp_def]
  rw [hl, runT_abs, absorbExts_extW W (fun i => offs.finalPos + 5 * i), e]
  exact ⟨rfl, rfl⟩

/-! ## The coins `coinsBound` draws, by position in the drawn words -/

theorem ofDraws_app (A B : List UInt64) (a k : Nat) (h : A.length = a) : ofDraws (A ++ B) (a + k) = ofDraws B k := by
  subst h; exact ofDraws_append_right A B k

theorem getD_app (A B : List UInt64) (a k : Nat) (h : A.length = a) : (A ++ B).getD (a + k) 0 = B.getD k 0 := by
  subst h; exact getD_append_right A B 0 k

theorem ofDraws_drop_app (A B : List UInt64) (k j : Nat) (h : k + j + 4 < A.length) :
    ofDraws (A ++ B) (k + j) = ofDraws (A.drop k) j := by
  rw [ofDraws_append_left _ _ _ h, ofDraws_drop]

/-- **The coins `coinsBound` draws are the drawn words of the opening's events**, by position:
with `D` the words the transcript model draws on `coinsO r offs` over the arena `W`, from the
transcript `bindBound t`, the coins are `mkCoins` of `D`, every query the low bits of its word.
The proof's fields are the arena's words at the offsets (`hl` .. `hnon`). -/
theorem coinsBound_runT (r : Row) (W : Nat → BitVec 64) (offs : StreamOffsets) (pf : Proof)
    (hl : pf.lanes = offs.lanes.map fun o => (List.range 64).map fun u => extW W (o + 5 * u))
    (hsc : ∀ i, pf.sumcheck.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.sumcheck[i]?)
    (htm : ∀ i, pf.terms.getD i (Dsig.Piop.CommRingOps.zero, Dsig.Piop.CommRingOps.zero) = pairOf W offs.terms[i]?)
    (hroots : ∀ s, pf.roots.getD s [] = digestOf (SemVmTranscript.digestWords r) W offs.innerRoots[s]?)
    (hfin : pf.final = (List.range (2 ^ r.finalVars + 1)).map fun i => extW W (offs.finalPos + 5 * i))
    (hnon : pf.nonce = (W offs.noncePos).toNat) (t : Transcript) :
    coinsBound (.turboShake r.target.digestBytes) r pf t =
      mkCoins r (fun k => ((runT ((coinsO r offs).map (OEv.inst W)) (Dsig.Spine.BinPcsVerify.bindBound t)).1.getD k 0).toNat)
        ((List.range r.queries).map fun i => qv (Dsig.Spine.BinPcsVerify.d0 r - r.folds.headD 0)
          ((runT ((coinsO r offs).map (OEv.inst W)) (Dsig.Spine.BinPcsVerify.bindBound t)).1.getD (coinWords r + i) 0)) := by
  unfold coinsBound Dsig.Spine.BinPcsVerify.coinsFrom
  generalize Dsig.Spine.BinPcsVerify.bindBound t = t0
  obtain ⟨L1, L2⟩ := lanes_runT W offs t0
  dsimp only [Dsig.Spine.BinPcsVerify.MerkleSuite.db]
  rw [← SemVmTranscript.digestWords_bytes r, hl, L1, challengeExt_runT]
  dsimp only
  rw [challengeExt_runT]
  dsimp only
  generalize hT1 : (runT ((lanesO offs).map (OEv.inst W)) t0).2 = T1
  generalize hT2 : (runT (List.replicate 5 Event.draw) T1).2 = T2
  generalize hT3 : (runT (List.replicate 5 Event.draw) T2).2 = T3
  obtain ⟨F1, F2⟩ := foldStages_runT (SemVmTranscript.digestWords r) W offs pf hsc htm hroots r.folds.length r.folds 0 0 T3
  rw [F1]
  dsimp only
  generalize hT4 : (runT ((stagesO (SemVmTranscript.digestWords r) offs r.folds.length r.folds 0 0).map (OEv.inst W)) T3).2 = T4
  obtain ⟨G1, G2⟩ := final_runT W r offs T4
  rw [hfin, G1]
  generalize hT5 : (runT ((finalO r offs).map (OEv.inst W)) T4).2 = T5
  rw [runRounds_runT (tailRound pf) (fun i => (tailRoundO offs i).map (OEv.inst W)) 5
    (fun ds => (ofDraws ds 0, Dsig.Piop.CommRingOps.zero)) (tailRound_runT W offs pf hsc)
    (fun i t => by rw [runT_length, nDraws_tailRoundO])
    (fun l₁ l₂ h => by rw [ofDraws_append_left _ _ 0 (by omega)])]
  dsimp only
  generalize hT6 : (runT (roundsO (fun i => (tailRoundO offs i).map (OEv.inst W)) (totalFolds r) r.finalVars) T5).2 = T6
  rw [hnon, show (T6.absorbWord (W offs.noncePos).toNat).drawWord =
    (((runT [Event.absorb (W offs.noncePos), Event.draw] T6).1.getD 0 0).toNat,
      (runT [Event.absorb (W offs.noncePos), Event.draw] T6).2) from rfl]
  dsimp only
  rw [sampleQueries_runT]
  dsimp only
  have hD : (runT ((coinsO r offs).map (OEv.inst W)) t0).1 =
      (runT (List.replicate 5 Event.draw) T1).1 ++ ((runT (List.replicate 5 Event.draw) T2).1 ++
        ((runT ((stagesO (SemVmTranscript.digestWords r) offs r.folds.length r.folds 0 0).map (OEv.inst W)) T3).1 ++
        ((runT (roundsO (fun i => (tailRoundO offs i).map (OEv.inst W)) (totalFolds r) r.finalVars) T5).1 ++
        ((runT [Event.absorb (W offs.noncePos), Event.draw] T6).1 ++
        (runT (List.replicate r.queries Event.draw) (runT [Event.absorb (W offs.noncePos), Event.draw] T6).2).1)))) := by
    have hn : ([OEv.abs (some offs.noncePos), OEv.draw].map (OEv.inst W)) =
        [Event.absorb (W offs.noncePos), Event.draw] := rfl
    simp only [coinsO, List.map_append, runT_append, drawsO_inst, roundsO_map, hn, L2, hT1, runT_rep5_10, hT2, hT3,
      hT4, G2, hT5, hT6, List.nil_append, List.append_nil, List.append_assoc]
  have hDe : (runT (List.replicate 5 Event.draw) T1).1.length = 5 := by rw [runT_length, nDraws_rep]
  have hDa : (runT (List.replicate 5 Event.draw) T2).1.length = 5 := by rw [runT_length, nDraws_rep]
  have hDt : (runT (roundsO (fun i => (tailRoundO offs i).map (OEv.inst W)) (totalFolds r) r.finalVars) T5).1.length =
      5 * r.finalVars := by
    rw [runT_length, nDraws_roundsO _ 5 (fun i => nDraws_tailRoundO W offs i)]
  have hDn : (runT [Event.absorb (W offs.noncePos), Event.draw] T6).1.length = 1 := rfl
  rw [hD]
  generalize (runT (List.replicate 5 Event.draw) T1).1 = De at hDe ⊢
  generalize (runT (List.replicate 5 Event.draw) T2).1 = Da at hDa ⊢
  generalize (runT ((stagesO (SemVmTranscript.digestWords r) offs r.folds.length r.folds 0 0).map (OEv.inst W)) T3).1 = Df at F2 ⊢
  generalize (runT (roundsO (fun i => (tailRoundO offs i).map (OEv.inst W)) (totalFolds r) r.finalVars) T5).1 = Dt
    at hDt ⊢
  generalize (runT (List.replicate r.queries Event.draw) (runT [Event.absorb (W offs.noncePos), Event.draw] T6).2).1
    = Dq
  generalize (runT [Event.absorb (W offs.noncePos), Event.draw] T6).1 = Dn at hDn ⊢
  simp only [mkCoins]
  congr 1
  · show _ = ofDraws _ 0
    rw [ofDraws_append_left _ _ 0 (by rw [hDe]; decide)]
  · show _ = ofDraws _ 5
    rw [show (5 : Nat) = 5 + 0 from rfl, ofDraws_app De _ 5 0 hDe, ofDraws_append_left _ _ 0 (by rw [hDa]; decide)]
  · congr 1
    · apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      show _ = (ofDraws _ (10 + 10 * j), ofDraws _ (15 + 10 * j))
      rw [show 10 + 10 * j = 5 + (5 + (10 * j + 0)) by omega, show 15 + 10 * j = 5 + (5 + (10 * j + 5)) by omega,
        ofDraws_app De _ 5 _ hDe, ofDraws_app De _ 5 _ hDe, ofDraws_app Da _ 5 _ hDa, ofDraws_app Da _ 5 _ hDa,
        ofDraws_drop_app Df _ (10 * j) 0 (by omega), ofDraws_drop_app Df _ (10 * j) 5 (by omega)]
    · apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      show _ = (ofDraws _ (10 + 10 * r.folds.sum + 5 * j), _)
      rw [show 10 + 10 * r.folds.sum + 5 * j = 5 + (5 + (10 * r.folds.sum + (5 * j + 0))) by omega,
        ofDraws_app De _ 5 _ hDe, ofDraws_app Da _ 5 _ hDa, ofDraws_app Df _ _ _ F2,
        ofDraws_drop_app Dt _ (5 * j) 0 (by omega)]
  · rw [show 10 + 10 * r.folds.sum + 5 * r.finalVars = 5 + (5 + (10 * r.folds.sum + (5 * r.finalVars + 0))) by omega,
      getD_app De _ 5 _ hDe, getD_app Da _ 5 _ hDa, getD_app Df _ _ _ F2, getD_app Dt _ _ _ hDt,
      getD_append_left _ _ _ 0 (by rw [hDn]; decide)]
  · apply List.map_congr_left
    intro i _
    rw [show coinWords r + i = 5 + (5 + (10 * r.folds.sum + (5 * r.finalVars + (1 + i)))) by unfold coinWords; omega,
      getD_app De _ 5 _ hDe, getD_app Da _ 5 _ hDa, getD_app Df _ _ _ F2, getD_app Dt _ _ _ hDt, getD_app Dn _ 1 _ hDn]

#assert_std_axioms runT_length nDraws_append runT_absorbs pair_runT foldRound_runT runRounds_runT leNat_le64
  absorbDigest_digestOf tailRound_runT foldStages_runT sampleQueries_runT absorbExts_extW lanes_runT final_runT
  coinsBound_runT

/-! ## The coins are the arena's copies -/

open PanZk.Zkvm.TransparentOpening (openingPlan planChecked planChecked_facts laneCalls)
open PanZk.Zkvm.TransparentOpeningSound (coinsAt)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)

theorem cursorRun_inst (W : Nat → BitVec 64) : ∀ (l : List OEv) (c : TransparentVm.Cursor),
    (cursorRun (l.map (OEv.inst W)) c).doffs = (oCursor l c).1 ∧
      (cursorRun (l.map (OEv.inst W)) c).calls = (oCursor l c).2
  | [], _ => ⟨rfl, rfl⟩
  | .abs _ :: es, c => by
    obtain ⟨h1, h2⟩ := cursorRun_inst W es c.absorb.1
    exact ⟨h1, by simp only [List.map_cons, OEv.inst, cursorRun, oCursor, h2]⟩
  | .draw :: es, c => by
    obtain ⟨h1, h2⟩ := cursorRun_inst W es c.draw.2.1
    exact ⟨by simp only [List.map_cons, OEv.inst, cursorRun, oCursor, h1],
      by simp only [List.map_cons, OEv.inst, cursorRun, oCursor, h2]⟩

theorem absorbs_inst (W : Nat → BitVec 64) : ∀ (l : List OEv), absorbs (l.map (OEv.inst W)) = (absOffs l).map (wordOf W)
  | [] => rfl
  | .abs _ :: es => by simp only [List.map_cons, OEv.inst, absorbs, absOffs, absorbs_inst W es]
  | .draw :: es => by simp only [List.map_cons, OEv.inst, absorbs, absOffs, absorbs_inst W es]

theorem mkCoins_congr (r : Row) (x y : Nat → Nat) (qs : List Nat) (h : ∀ k < coinWords r, x k = y k) :
    mkCoins r x qs = mkCoins r y qs := by
  unfold mkCoins extN
  unfold coinWords at h
  congr 1
  · rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
  · rw [h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega)]
  · congr 1
    · apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      have hF : r.folds.sum ≥ j + 1 := this
      rw [h (10 + 10 * j) (by omega), h (10 + 10 * j + 1) (by omega), h (10 + 10 * j + 2) (by omega),
        h (10 + 10 * j + 3) (by omega), h (10 + 10 * j + 4) (by omega), h (15 + 10 * j) (by omega),
        h (15 + 10 * j + 1) (by omega), h (15 + 10 * j + 2) (by omega), h (15 + 10 * j + 3) (by omega),
        h (15 + 10 * j + 4) (by omega)]
    · apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      rw [h (10 + 10 * r.folds.sum + 5 * j) (by omega), h (10 + 10 * r.folds.sum + 5 * j + 1) (by omega),
        h (10 + 10 * r.folds.sum + 5 * j + 2) (by omega), h (10 + 10 * r.folds.sum + 5 * j + 3) (by omega),
        h (10 + 10 * r.folds.sum + 5 * j + 4) (by omega)]
  · exact h _ (by omega)

theorem toNat_and_mask (x : BitVec 64) (b : Nat) (hb : b < 64) :
    (x &&& BitVec.ofNat 64 (if b = 0 then 0 else 2 ^ b - 1)).toNat = if b = 0 then 0 else x.toNat % 2 ^ b := by
  by_cases h0 : b = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 ^ b - 1 < 2 ^ 64 by
        have := Nat.pow_lt_pow_right (show 1 < 2 by decide) hb; omega),
      Nat.and_two_pow_sub_one_eq_mod]

/-- **The coins the bound verifier draws are the arena's copies.** For a row whose plan the
emitter checks (`planChecked`, `coinsChecked`), if the transcript chain of the opening's plan
meets `TxCalls` over the real sponge from the 25 words `st` (`SemVmTranscriptSound.txPlan_sound`
gives it from the chain's record), then from any sponge state whose lanes are `st`, the coins
`coinsBound` draws on the proof the arena holds are `coinsAt`: the copies of the drawn words at
the positions the field half reads them, and the query words.

Who discharges the hypotheses: `hplan` and `hco` are decided by the emitter on the plan it writes;
`hcalls` is `txPlan_sound` for the record of the transcript chain the opening's entry calls with
the state at its state cell; `hst` relates `ks` to that state. -/
theorem coins_eq (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (ks : KeccakState) (st : List (BitVec 64))
    (hst : ∀ j < 25, lanesOf ks j = st.getD j 0#64) (hplan : planChecked (openingPlan r) = true)
    (hco : coinsChecked r (openingPlan r) = true)
    (hcalls : PanZk.Zkvm.SemVmTranscript.TxCalls (realSponge 12 0x1F) heap (openingPlan r).stream (openingPlan r).arena
      (openingPlan r).chals
      (BitVec.ofNat 64 (if (openingPlan r).bits = 0 then 0 else 2 ^ (openingPlan r).bits - 1))
      (BitVec.ofNat 64 (if (openingPlan r).powBits = 0 then 0 else 2 ^ (openingPlan r).powBits - 1))
      (openingPlan r).lanes st) :
    coinsBound (.turboShake r.target.digestBytes) r (arenaProof r heap) (resumed ks) = coinsAt r (heapStream heap 0#64) := by
  have hpf := coinsBound_runT r (heapStream heap 0#64) (openingPlan r).offsets (arenaProof r heap) rfl
    (fun i => by
      show ((openingPlan r).offsets.sumcheck.map _).getD i _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (openingPlan r).offsets.sumcheck[i]? <;> rfl)
    (fun i => by
      show ((openingPlan r).offsets.terms.map _).getD i _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (openingPlan r).offsets.terms[i]? <;> rfl)
    (fun s => by
      show ((openingPlan r).offsets.innerRoots.map _).getD s _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (openingPlan r).offsets.innerRoots[s]? <;> rfl)
    rfl rfl (resumed ks)
  rw [hpf]
  have hbb : Dsig.Spine.BinPcsVerify.bindBound (resumed ks) = resumed ks := rfl
  rw [hbb]
  simp only [coinsChecked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨habs, hcl⟩, hpos⟩, hlen⟩, hq⟩, hb64⟩, -⟩, hbits⟩, -⟩ := hco
  obtain ⟨n, hn⟩ : ∃ n, (absOffs (coinsO r (openingPlan r).offsets)).length = n := ⟨_, rfl⟩
  rw [hn] at habs
  have hA : ∀ k (h : k < (absorbs ((coinsO r (openingPlan r).offsets).map (OEv.inst (heapStream heap 0#64)))).length),
      heapStream heap 0#64 k = (absorbs ((coinsO r (openingPlan r).offsets).map (OEv.inst (heapStream heap 0#64))))[k] := by
    intro k h
    have e : absorbs ((coinsO r (openingPlan r).offsets).map (OEv.inst (heapStream heap 0#64))) =
        (List.range n).map (heapStream heap 0#64) := by
      rw [absorbs_inst, habs, List.map_map]; rfl
    simp only [e, List.getElem_map, List.getElem_range]
  have hsim : Sim ⟨ks, [], [], false, 0⟩ ⟨st, [], false, 0⟩ :=
    ⟨fun j hj => hst j hj, rfl, by simp, rfl, rfl, fun h => absurd h (by simp)⟩
  obtain ⟨hDlen, hDk⟩ := runT_draws _ _ hA ⟨ks, [], [], false, 0⟩ st hsim
  rw [show (Transcript.duplex ⟨ks, [], [], false, 0⟩) = resumed ks from rfl] at hDlen hDk
  obtain ⟨hdo, hca⟩ := cursorRun_inst (heapStream heap 0#64) (coinsO r (openingPlan r).offsets) {}
  rw [hdo, hca, hcl] at hDk
  rw [hdo] at hDlen
  obtain ⟨hC, -, -, -, -⟩ := planChecked_facts _ hplan
  obtain ⟨R1, -, -, R4⟩ := TransparentOpeningSound.txCalls_real 12 0x1F heap _ _ _ _ _ _ st 0 0 hcalls hC
  unfold coinsAt
  generalize (runT ((coinsO r (openingPlan r).offsets).map (OEv.inst (heapStream heap 0#64))) (resumed ks)).1 = D
    at hDlen hDk ⊢
  generalize (oCursor (coinsO r (openingPlan r).offsets) {}).1 = ds at hDlen hDk hlen hpos hq
  generalize squeezedFrom (perm 12) (heapStream heap 0#64) (laneCalls (openingPlan r).lanes) st 0 0 = Dsq at hDk R1 R4
  generalize heapStream heap 0#64 = W at R1 R4 ⊢
  have hcopy : ∀ k, k < coinWords r + r.queries → W (copyPos (openingPlan r).arena (ds.getD k 0)) = (D.getD k 0).toBitVec := by
    intro k hk
    obtain ⟨e1, e2⟩ := hDk k (by omega)
    rw [e1]
    have h1 := R1 (ds.getD k 0 / 17) (ds.getD k 0 % 17) (Nat.zero_le _) (by omega) (Nat.mod_lt _ (by decide))
    rw [show 17 * (ds.getD k 0 / 17) + ds.getD k 0 % 17 = ds.getD k 0 by omega] at h1
    exact h1
  have hcp : ∀ k < coinWords r, (coinPos r (openingPlan r)).getD k 0 = copyPos (openingPlan r).arena (ds.getD k 0) := by
    intro k hk
    rw [← hpos, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, ite_eq_left hk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < ds.length by omega)]
    rfl
  rw [mkCoins_congr r _ (fun k => (W ((coinPos r (openingPlan r)).getD k 0)).toNat) _ (fun k hk => by
    show _ = (W ((coinPos r (openingPlan r)).getD k 0)).toNat
    rw [hcp k hk, hcopy k (by omega), UInt64.toNat_toBitVec])]
  refine congrArg (mkCoins r _) ?_
  apply List.map_congr_left
  intro i hi
  obtain ⟨hmem, hqb⟩ := hq i hi
  have hi' := List.mem_range.mp hi
  obtain ⟨e1, e2⟩ := hDk (coinWords r + i) (by omega)
  have h4 := R4 (ds.getD (coinWords r + i) 0 / 17) (Nat.zero_le _) (by omega)
    (ds.getD (coinWords r + i) 0 % 17, i) (List.elem_iff.mp hmem) (Nat.mod_lt _ (by decide))
  have hqB : SemVmTranscript.qBase (openingPlan r).arena
      (SemVmTranscript.blockWords (openingPlan r).chals (ds.getD (coinWords r + i) 0 / 17)).2 =
      qBaseOf (openingPlan r).arena
      (SemVmTranscript.blockWords (openingPlan r).chals (ds.getD (coinWords r + i) 0 / 17)).2 := rfl
  rw [hqB, hqb, show 17 * (ds.getD (coinWords r + i) 0 / 17) + ds.getD (coinWords r + i) 0 % 17 =
    ds.getD (coinWords r + i) 0 by omega, ← e1] at h4
  rw [← h4, toNat_and_mask _ _ hb64, UInt64.toNat_toBitVec, qv, hbits]

#assert_std_axioms cursorRun_inst absorbs_inst mkCoins_congr toNat_and_mask coins_eq

/-! ## The proof's shape -/

open PanZk.Zkvm.TransparentOpening (shapeChecked claimWord)
open PanZk.Zkvm.TransparentOpeningSound (claimAt)

/-- **The open lemma `shape`.** On a row whose plan the emitter checks (`shapeChecked`), the claim
the arena holds is well formed and the proof the arena holds has the row's shape: one claim's
lanes, `wordVars` sum-check messages, an inner root per stage but the last, `totalFolds` fold
round terms, a final polynomial of `2 ^ finalVars + 1` values and an opening per stage. -/
theorem obligations_shape (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (hs : shapeChecked r (openingPlan r) = true) :
    Dsig.Spine.BinPcsVerify.claimsBad r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] = false ∧
      Dsig.Spine.BinPcsVerify.shapeBad r [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars]
        (arenaProof r heap) = false := by
  simp only [shapeChecked, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  refine ⟨by simp [Dsig.Spine.BinPcsVerify.claimsBad, claimAt], ?_⟩
  have hst : (SemVmQueryPhase.qpStages r (openingPlan r)).length = r.folds.length := by
    simp [SemVmQueryPhase.qpStages]
  simp [Dsig.Spine.BinPcsVerify.shapeBad, arenaProof, h1, h2, h3, h4, hst]

#assert_std_axioms obligations_shape

/-! ## The grinding word -/

open PanZk.WitnessedCall.Text (ksOf lanesOf_ksOf)

/-- Every word the opening's cursor draws is drawn by its calls: its offset is below `17` times
their drawn-from blocks. -/
theorem draw_bound (r : Row) (hco : coinsChecked r (openingPlan r) = true) :
    ∀ k < coinWords r + r.queries,
      (oCursor (coinsO r (openingPlan r).offsets) {}).1.getD k 0 < 17 * drawn (laneCalls (openingPlan r).lanes) := by
  simp only [coinsChecked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨habs, hcl⟩, -⟩, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hco
  obtain ⟨n, hn⟩ : ∃ n, (absOffs (coinsO r (openingPlan r).offsets)).length = n := ⟨_, rfl⟩
  rw [hn] at habs
  let W : Nat → BitVec 64 := fun _ => 0#64
  have hA : ∀ k (h : k < (absorbs ((coinsO r (openingPlan r).offsets).map (OEv.inst W))).length),
      W k = (absorbs ((coinsO r (openingPlan r).offsets).map (OEv.inst W)))[k] := by
    intro k h
    have e : absorbs ((coinsO r (openingPlan r).offsets).map (OEv.inst W)) = (List.range n).map W := by
      rw [absorbs_inst, habs, List.map_map]; rfl
    simp only [e, List.getElem_map, List.getElem_range]
  have hsim : Sim ⟨ksOf [], [], [], false, 0⟩ ⟨[], [], false, 0⟩ :=
    ⟨fun j hj => lanesOf_ksOf [] j hj, rfl, by simp, rfl, rfl, fun h => absurd h (by simp)⟩
  obtain ⟨hDlen, hDk⟩ := runT_draws _ _ hA ⟨ksOf [], [], [], false, 0⟩ [] hsim
  obtain ⟨hdo, hca⟩ := cursorRun_inst W (coinsO r (openingPlan r).offsets) {}
  rw [hdo, hca, hcl] at hDk
  rw [hdo] at hDlen
  intro k hk
  exact (hDk k (by omega)).2

/-- **The grinding word the arena holds is clear under the grinding mask.** For a row whose plan
the emitter checks, if the opening's transcript chain meets `TxCalls` over the real sponge from
any state, the grinding coin `coinsAt` reads is `0` modulo `2 ^ powBits`. -/
theorem powWord_clear (r : Row) (heap : BitVec 64 → BitVec 64 × BitVec 64) (st : List (BitVec 64))
    (hplan : planChecked (openingPlan r) = true) (hco : coinsChecked r (openingPlan r) = true)
    (hcalls : PanZk.Zkvm.SemVmTranscript.TxCalls (realSponge 12 0x1F) heap (openingPlan r).stream (openingPlan r).arena
      (openingPlan r).chals
      (BitVec.ofNat 64 (if (openingPlan r).bits = 0 then 0 else 2 ^ (openingPlan r).bits - 1))
      (BitVec.ofNat 64 (if (openingPlan r).powBits = 0 then 0 else 2 ^ (openingPlan r).powBits - 1))
      (openingPlan r).lanes st) :
    (coinsAt r (heapStream heap 0#64)).powWord % 2 ^ r.powBits = 0 := by
  have hbound := draw_bound r hco
  simp only [coinsChecked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hpos⟩, hlen⟩, -⟩, -⟩, hp64⟩, -⟩, hpw0, hpw1⟩ := hco
  obtain ⟨hC, -, -, -, -⟩ := planChecked_facts _ hplan
  obtain ⟨R1, -, R3, -⟩ := TransparentOpeningSound.txCalls_real 12 0x1F heap _ _ _ _ _ _ st 0 0 hcalls hC
  generalize (oCursor (coinsO r (openingPlan r).offsets) {}).1 = ds at hbound hpos hlen hpw0 hpw1
  have hk : coinWords r - 1 < coinWords r := by unfold coinWords; omega
  have hcp : (coinPos r (openingPlan r)).getD (coinWords r - 1) 0 =
      copyPos (openingPlan r).arena (ds.getD (coinWords r - 1) 0) := by
    rw [← hpos, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, ite_eq_left hk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show coinWords r - 1 < ds.length by omega)]
    rfl
  have hdb := hbound (coinWords r - 1) (by omega)
  generalize ds.getD (coinWords r - 1) 0 = d at hcp hdb hpw0 hpw1
  have hw : (coinsAt r (heapStream heap 0#64)).powWord =
      (heapStream heap 0#64 ((coinPos r (openingPlan r)).getD (coinWords r - 1) 0)).toNat := by
    rw [show coinWords r - 1 = 10 + 10 * r.folds.sum + 5 * r.finalVars by unfold coinWords; omega]
    rfl
  rw [hw, hcp]
  unfold copyPos
  rw [show d % 17 = 0 by simpa using hpw0, R1 (d / 17) 0 (Nat.zero_le _) (by omega) (by decide), Nat.add_zero]
  have h3 := R3 (d / 17) (Nat.zero_le _) (by omega) (by simpa using hpw1)
  have := toNat_and_mask (squeezedFrom (perm 12) (heapStream heap 0#64) (laneCalls (openingPlan r).lanes) st 0 0
    (17 * (d / 17))) _ hp64
  rw [h3] at this
  by_cases h0 : (openingPlan r).powBits = 0
  · have : r.powBits = 0 := h0
    rw [this, Nat.pow_zero, Nat.mod_one]
  · rw [ite_eq_right h0] at this
    exact this.symm

#assert_std_axioms draw_bound powWord_clear

end PanZk.Zkvm.TransparentOpeningCoins
