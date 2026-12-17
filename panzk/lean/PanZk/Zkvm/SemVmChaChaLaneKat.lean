import PanZk.Zkvm.SemVmChaChaBook

/-! # `PanZk.Zkvm.SemVmChaChaLaneKat` — the RFC 8439 lane satisfies the hosted ChaCha20 block

One check of one lane: all 182 words of `rfcLane`, the 160 round sums included, satisfy
`chachaBlockCircuit`.

The kernel never builds the emitted rows. `emitChaCha20Rounds_complete` says, for every number of
double rounds, every symbolic start state and every assignment, that the rows of
`emitChaCha20Rounds` hold as soon as the assignment's round words are the sums `roundsSums` that
the reference rounds compute from the start state's values. So the lane's round words are checked
against `roundsSums 10` of its own inputs (160 32-bit-pair additions on concrete words), and its
eight keystream rows follow from `tooth_rfc_block`. -/

namespace PanZk.Zkvm.SemVmChaCha

open PanZk.Zkvm.WordCompile
open PanZk.ZkTls.ChaChaPolyEmit

set_option autoImplicit false

/-! ## The round sums the reference rounds compute -/

/-- The assignment `w` holds the values `vs` at words `k, k + 1, ..`. -/
def TraceAt (w : Nat → BitVec 64) : Nat → List (BitVec 64) → Prop
  | _, [] => True
  | k, v :: vs => w k = v ∧ TraceAt w (k + 1) vs

instance TraceAt.dec (w : Nat → BitVec 64) : (k : Nat) → (vs : List (BitVec 64)) → Decidable (TraceAt w k vs)
  | _, [] => isTrue trivial
  | k, v :: vs =>
    haveI := TraceAt.dec w (k + 1) vs
    inferInstanceAs (Decidable (w k = v ∧ TraceAt w (k + 1) vs))

theorem traceAt_append (w : Nat → BitVec 64) :
    ∀ (k : Nat) (a b : List (BitVec 64)), TraceAt w k (a ++ b) → TraceAt w k a ∧ TraceAt w (k + a.length) b
  | _, [], _, h => ⟨trivial, h⟩
  | k, x :: as, b, ⟨hv, h⟩ => by
    obtain ⟨ha, hb⟩ := traceAt_append w (k + 1) as b h
    have hk : k + (x :: as).length = k + 1 + as.length := by rw [List.length_cons]; omega
    exact ⟨⟨hv, ha⟩, hk ▸ hb⟩

/-- The four sums one quarter-round pair writes (`a1, c1, a2, c2` of `qrPairBV`). -/
def qrSums (a b c d : BitVec 64) : List (BitVec 64) :=
  let a1 := add32Pair a b
  let d1 := rotr32BV 16 (d ^^^ a1)
  let c1 := add32Pair c d1
  let b1 := rotr32BV 20 (b ^^^ c1)
  let a2 := add32Pair a1 b1
  let d2 := rotr32BV 24 (d1 ^^^ a2)
  let c2 := add32Pair c1 d2
  [a1, c1, a2, c2]

/-- The sixteen sums one double round writes, in the order `emitDoubleRound` names their words. -/
def doubleRoundSums (st : ChaChaStateBV) : List (BitVec 64) :=
  let q0 := qrPairBV (st 0) (st 2) (st 4) (st 6)
  let q1 := qrPairBV (st 1) (st 3) (st 5) (st 7)
  let d1 := rotRowLeft1BV q0.2.1 q1.2.1
  let d3 := rotRowRight1BV q0.2.2.2 q1.2.2.2
  qrSums (st 0) (st 2) (st 4) (st 6) ++ qrSums (st 1) (st 3) (st 5) (st 7) ++
    qrSums q0.1 d1.1 q1.2.2.1 d3.1 ++ qrSums q1.1 d1.2 q0.2.2.1 d3.2

/-- The `16 n` sums `n` double rounds write. -/
def roundsSums : Nat → ChaChaStateBV → List (BitVec 64)
  | 0, _ => []
  | k + 1, st => doubleRoundSums st ++ roundsSums k (chacha20DoubleRoundBV st)

/-! ## The emitted rows hold on the reference sums -/

private theorem initLin_lane32Only (i : Fin 8) : (chachaInitLin i).Lane32Only := by
  match i with
  | ⟨0, _⟩ => exact WordLin.lane32Only_const _
  | ⟨1, _⟩ => exact WordLin.lane32Only_const _
  | ⟨2, _⟩ => exact WordLin.lane32Only_word _
  | ⟨3, _⟩ => exact WordLin.lane32Only_word _
  | ⟨4, _⟩ => exact WordLin.lane32Only_word _
  | ⟨5, _⟩ => exact WordLin.lane32Only_word _
  | ⟨6, _⟩ => exact WordLin.lane32Only_word _
  | ⟨7, _⟩ => exact WordLin.lane32Only_word _

/-- **A quarter-round pair's rows hold on its sums**, and its four outputs are lane-local and
evaluate to `qrPairBV` of its inputs. -/
theorem emitQrPair_complete {a b c d : WordLin} (ha : a.Lane32Only) (hb : b.Lane32Only)
    (hc : c.Lane32Only) (hd : d.Lane32Only) (nextW : Nat) (w : Nat → BitVec 64)
    (h : TraceAt w nextW (qrSums (a.eval w) (b.eval w) (c.eval w) (d.eval w))) :
    let res := (emitQrPair a b c d nextW).1
    (∀ r ∈ (emitQrPair a b c d nextW).2.1, r.Sat w) ∧
    (res.1.Lane32Only ∧ res.2.1.Lane32Only ∧ res.2.2.1.Lane32Only ∧ res.2.2.2.Lane32Only) ∧
    (res.1.eval w, res.2.1.eval w, res.2.2.1.eval w, res.2.2.2.eval w) =
      qrPairBV (a.eval w) (b.eval w) (c.eval w) (d.eval w) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  have ha1L : (WordLin.word nextW).Lane32Only := WordLin.lane32Only_word _
  have hc1L : (WordLin.word (nextW + 1)).Lane32Only := WordLin.lane32Only_word _
  have ha2L : (WordLin.word (nextW + 2)).Lane32Only := WordLin.lane32Only_word _
  have hc2L : (WordLin.word (nextW + 3)).Lane32Only := WordLin.lane32Only_word _
  have hd1X := WordLin.lane32Only_xorC hd ha1L
  have hd1L := WordLin.lane32Only_applyRotr32 hd1X 16
  have hb1X := WordLin.lane32Only_xorC hb hc1L
  have hb1L := WordLin.lane32Only_applyRotr32 hb1X 20
  have hd2X := WordLin.lane32Only_xorC hd1L ha2L
  have hd2L := WordLin.lane32Only_applyRotr32 hd2X 24
  have hb2X := WordLin.lane32Only_xorC hb1L hc2L
  have hb2L := WordLin.lane32Only_applyRotr32 hb2X 25
  have hd1E : ((d.xorC (WordLin.word nextW)).applyRotr32 16).eval w = rotr32BV 16 (d.eval w ^^^ w nextW) := by
    rw [WordLin.eval_applyRotr32 hd1X, WordLin.eval_xorC, WordLin.eval_word]; rfl
  have hb1E : ((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).eval w =
      rotr32BV 20 (b.eval w ^^^ w (nextW + 1)) := by
    rw [WordLin.eval_applyRotr32 hb1X, WordLin.eval_xorC, WordLin.eval_word]; rfl
  have hd2E : ((((d.xorC (WordLin.word nextW)).applyRotr32 16).xorC (WordLin.word (nextW + 2))).applyRotr32 24).eval w =
      rotr32BV 24 (rotr32BV 16 (d.eval w ^^^ w nextW) ^^^ w (nextW + 2)) := by
    rw [WordLin.eval_applyRotr32 hd2X, WordLin.eval_xorC, WordLin.eval_word, hd1E]; rfl
  have hb2E : ((((b.xorC (WordLin.word (nextW + 1))).applyRotr32 20).xorC (WordLin.word (nextW + 3))).applyRotr32 25).eval w =
      rotr32BV 25 (rotr32BV 20 (b.eval w ^^^ w (nextW + 1)) ^^^ w (nextW + 3)) := by
    rw [WordLin.eval_applyRotr32 hb2X, WordLin.eval_xorC, WordLin.eval_word, hb1E]; rfl
  have e0 : w nextW = add32Pair (a.eval w) (b.eval w) := h0
  have e1 : w (nextW + 1) = add32Pair (c.eval w) (rotr32BV 16 (d.eval w ^^^ w nextW)) := by
    rw [e0]; exact h1
  have e2 : w (nextW + 2) = add32Pair (w nextW) (rotr32BV 20 (b.eval w ^^^ w (nextW + 1))) := by
    rw [e1, e0]; exact h2
  have e3 : w (nextW + 3) =
      add32Pair (w (nextW + 1)) (rotr32BV 24 (rotr32BV 16 (d.eval w ^^^ w nextW) ^^^ w (nextW + 2))) := by
    rw [e2, e1, e0]; exact h3
  refine ⟨?_, ⟨ha2L, hb2L, hc2L, hd2L⟩, ?_⟩
  · intro r hr
    simp only [emitQrPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact add32SingleEntryLin_complete ha hb ha1L w (by rw [WordLin.eval_word]; exact e0)
    · exact add32SingleEntryLin_complete hc hd1L hc1L w (by rw [WordLin.eval_word, hd1E]; exact e1)
    · exact add32SingleEntryLin_complete ha1L hb1L ha2L w
        (by rw [WordLin.eval_word, WordLin.eval_word, hb1E]; exact e2)
    · exact add32SingleEntryLin_complete hc1L hd2L hc2L w
        (by rw [WordLin.eval_word, WordLin.eval_word, hd2E]; exact e3)
  · simp only [emitQrPair, WordLin.eval_word, hb2E, hd2E]
    rw [e3, e2, e1, e0]
    rfl

/-- **A double round's rows hold on its sums.** -/
theorem emitDoubleRound_complete (st : ChaChaStateLin) (hst : ∀ i, (st i).Lane32Only)
    (nextW : Nat) (w : Nat → BitVec 64)
    (h : TraceAt w nextW (doubleRoundSums (fun i => (st i).eval w))) :
    ∀ r ∈ (emitDoubleRound st nextW).2.1, r.Sat w := by
  have hlen : ∀ a b c d, (qrSums a b c d).length = 4 := fun _ _ _ _ => rfl
  obtain ⟨h012, h3⟩ := traceAt_append w _ _ _ h
  obtain ⟨h01, h2⟩ := traceAt_append w _ _ _ h012
  obtain ⟨h0, h1⟩ := traceAt_append w _ _ _ h01
  simp only [List.length_append, hlen] at h1 h2 h3
  obtain ⟨s0, ⟨l00, l10, l20, l30⟩, e0⟩ := emitQrPair_complete (hst 0) (hst 2) (hst 4) (hst 6) nextW w h0
  obtain ⟨s1, ⟨l01, l11, l21, l31⟩, e1⟩ :=
    emitQrPair_complete (hst 1) (hst 3) (hst 5) (hst 7) (nextW + 4) w h1
  have hw1 : (emitQrPair (st 0) (st 2) (st 4) (st 6) nextW).2.2 = nextW + 4 := rfl
  have hw2 : (emitQrPair (st 1) (st 3) (st 5) (st 7) (nextW + 4)).2.2 = nextW + 8 := rfl
  unfold emitDoubleRound
  generalize emitQrPair (st 0) (st 2) (st 4) (st 6) nextW = q0 at s0 l00 l10 l20 l30 e0 hw1 ⊢
  rcases q0 with ⟨⟨r00, r10, r20, r30⟩, rows0, w1⟩
  dsimp only at s0 l00 l10 l20 l30 e0 hw1 ⊢
  subst hw1
  generalize emitQrPair (st 1) (st 3) (st 5) (st 7) (nextW + 4) = q1 at s1 l01 l11 l21 l31 e1 hw2 ⊢
  rcases q1 with ⟨⟨r01, r11, r21, r31⟩, rows1, w2⟩
  dsimp only at s1 l01 l11 l21 l31 e1 hw2 ⊢
  subst hw2
  simp only [Prod.ext_iff] at e0 e1
  obtain ⟨e00, e10, e20, e30⟩ := e0
  obtain ⟨e01, e11, e21, e31⟩ := e1
  have hd1L := WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove l10 true false)
    (WordLin.lane32Only_laneMove l11 false true)
  have hd1L' := WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove l11 true false)
    (WordLin.lane32Only_laneMove l10 false true)
  have hd3L := WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove l31 true false)
    (WordLin.lane32Only_laneMove l30 false true)
  have hd3L' := WordLin.lane32Only_xorC (WordLin.lane32Only_laneMove l30 true false)
    (WordLin.lane32Only_laneMove l31 false true)
  have ed10 : ((r10.laneMove true false).xorC (r11.laneMove false true)).eval w =
      laneMoveBV true false (r10.eval w) ^^^ laneMoveBV false true (r11.eval w) := by
    rw [WordLin.eval_xorC, WordLin.eval_laneMove l10, WordLin.eval_laneMove l11]
  have ed11 : ((r11.laneMove true false).xorC (r10.laneMove false true)).eval w =
      laneMoveBV true false (r11.eval w) ^^^ laneMoveBV false true (r10.eval w) := by
    rw [WordLin.eval_xorC, WordLin.eval_laneMove l10, WordLin.eval_laneMove l11]
  have ed30 : ((r31.laneMove true false).xorC (r30.laneMove false true)).eval w =
      laneMoveBV true false (r31.eval w) ^^^ laneMoveBV false true (r30.eval w) := by
    rw [WordLin.eval_xorC, WordLin.eval_laneMove l30, WordLin.eval_laneMove l31]
  have ed31 : ((r30.laneMove true false).xorC (r31.laneMove false true)).eval w =
      laneMoveBV true false (r30.eval w) ^^^ laneMoveBV false true (r31.eval w) := by
    rw [WordLin.eval_xorC, WordLin.eval_laneMove l30, WordLin.eval_laneMove l31]
  obtain ⟨s2, -⟩ := emitQrPair_complete l00 hd1L l21 hd3L (nextW + 8) w (by
    rw [ed10, ed30, e00, e10, e11, e21, e30, e31]; exact h2)
  have hw3 : (emitQrPair r00 ((r10.laneMove true false).xorC (r11.laneMove false true)) r21
      ((r31.laneMove true false).xorC (r30.laneMove false true)) (nextW + 8)).2.2 = nextW + 12 := rfl
  obtain ⟨s3, -⟩ := emitQrPair_complete l01 hd1L' l20 hd3L' (nextW + 12) w (by
    rw [ed11, ed31, e01, e10, e11, e20, e30, e31]; exact h3)
  intro r hr
  simp only [rotRowLeft1Lin, rotRowRight1Lin, hw3, List.mem_append] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · exact s0 r hr
  · exact s1 r hr
  · exact s2 r hr
  · exact s3 r hr

theorem emitChaCha20Rounds_next :
    ∀ (n : Nat) (st : ChaChaStateLin) (nextW : Nat), (emitChaCha20Rounds n st nextW).2.2 = nextW + 16 * n
  | 0, _, _ => rfl
  | k + 1, st, nextW => by
    unfold emitChaCha20Rounds
    dsimp only
    rw [emitChaCha20Rounds_next k, show (emitDoubleRound st nextW).2.2 = nextW + 16 from rfl]
    omega

/-- **The rounds' rows hold on the reference sums.** For every number of double rounds, every
lane-local start state and every assignment `w` holding `roundsSums n` of the start state's values
at the round words, every row of `emitChaCha20Rounds` holds. -/
theorem emitChaCha20Rounds_complete :
    ∀ (n : Nat) (st : ChaChaStateLin) (_ : ∀ i, (st i).Lane32Only) (nextW : Nat) (w : Nat → BitVec 64),
      TraceAt w nextW (roundsSums n (fun i => (st i).eval w)) →
      ∀ r ∈ (emitChaCha20Rounds n st nextW).2.1, r.Sat w
  | 0, _, _, _, _, _ => by intro r hr; simp [emitChaCha20Rounds] at hr
  | k + 1, st, hst, nextW, w, h => by
    obtain ⟨h1, h2⟩ := traceAt_append w _ _ _ h
    have s1 := emitDoubleRound_complete st hst nextW w h1
    have hs1 : ∀ r ∈ (emitChaCha20Rounds 1 st nextW).2.1, r.Sat w := by
      intro r hr
      simp only [emitChaCha20Rounds, List.append_nil] at hr
      exact s1 r hr
    obtain ⟨hst1, hev1⟩ := emitChaCha20Rounds_sound 1 st hst nextW w hs1
    have hlen : (doubleRoundSums (fun i => (st i).eval w)).length = 16 := rfl
    rw [hlen] at h2
    have hev : (fun i => ((emitDoubleRound st nextW).1 i).eval w) =
        chacha20DoubleRoundBV (fun i => (st i).eval w) := hev1
    have s2 := emitChaCha20Rounds_complete k (emitDoubleRound st nextW).1 hst1
      (emitDoubleRound st nextW).2.2 w (by
        rw [hev, show (emitDoubleRound st nextW).2.2 = nextW + 16 from rfl]; exact h2)
    intro r hr
    unfold emitChaCha20Rounds at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact s1 r hr
    · exact s2 r hr

/-! ## The known-answer lane -/

private theorem rfc_rounds : TraceAt (rfcW ∘ chachaPerm) 6 (roundsSums 10 (chachaInitBV rfcW)) := by
  decide +kernel

/-- **The known-answer lane satisfies the hosted block.** -/
theorem tooth_rfc_lane_sat : chachaBlockCircuit.Sat rfcW := by
  rw [chachaBlockCircuit_sat_iff]
  have hinit : chachaInitBV (rfcW ∘ chachaPerm) = chachaInitBV rfcW :=
    chachaInitBV_congr fun k hk => by simp [chachaPerm, hk]
  have hrounds : ∀ r ∈ (emitChaCha20Rounds 10 chachaInitLin 6).2.1, r.Sat (rfcW ∘ chachaPerm) := by
    refine emitChaCha20Rounds_complete 10 chachaInitLin initLin_lane32Only 6 _ ?_
    change TraceAt _ 6 (roundsSums 10 (chachaInitBV (rfcW ∘ chachaPerm)))
    rw [hinit]
    exact rfc_rounds
  obtain ⟨hstL, hstE⟩ := emitChaCha20Rounds_sound 10 chachaInitLin initLin_lane32Only 6 _ hrounds
  have hnext : (emitChaCha20Rounds 10 chachaInitLin 6).2.2 = 166 := emitChaCha20Rounds_next 10 _ 6
  intro r hr
  change r ∈ (emitChaCha20Rounds 10 chachaInitLin 6).2.1 ++ _ at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hrounds r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
  dsimp only
  apply add32SingleEntryLin_complete (hstL i) (initLin_lane32Only i)
    (WordLin.lane32Only_xorC (WordLin.lane32Only_word _) (WordLin.lane32Only_word _))
  rw [WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_word, hnext]
  have hE : ((emitChaCha20Rounds 10 chachaInitLin 6).1 i).eval (rfcW ∘ chachaPerm) =
      chacha20RoundsBV 10 (chachaInitBV rfcW) i := by
    rw [← hinit]; exact congrFun hstE i
  have hI : (chachaInitLin i).eval (rfcW ∘ chachaPerm) = chachaInitBV rfcW i := by
    rw [← hinit]; rfl
  rw [hE, hI]
  have hp1 : chachaPerm (166 + 8 + i.val) = 174 + i.val := by
    have := i.isLt; simp only [chachaPerm]; repeat' split
    all_goals omega
  have hp2 : chachaPerm (166 + i.val) = 6 + i.val := by
    have := i.isLt; simp only [chachaPerm]; repeat' split
    all_goals omega
  simp only [Function.comp_apply, hp1, hp2]
  rw [← tooth_rfc_block i]
  unfold chachaOut
  rw [BitVec.xor_comm (rfcW (6 + i.val)), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end PanZk.Zkvm.SemVmChaCha

#assert_std_axioms PanZk.Zkvm.SemVmChaCha.emitChaCha20Rounds_complete
#assert_std_axioms PanZk.Zkvm.SemVmChaCha.tooth_rfc_lane_sat
