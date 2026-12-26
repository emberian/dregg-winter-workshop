import Dsig.Logic.WfsSingleCircuit
import Dsig.Logic.WfsSingleCheck
import Dsig.Logic.WfsSingleExamples
import Dsig.Logic.WfsRounds
import Dsig.Logic.WfsSingleSize

/-!
# Single-rank certificates for exact well-founded semantics

The specification, rank conversion and alternating fixed point are in
`WfsSingleSpec` and `WfsSingleProof`. This module connects them to the
compiled array scan and the emitted circuit, including the individual
rank words supplied to the two checkers.
-/

namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

/-- An untrusted answer admits a rank array exactly for the well-founded model.
Malformed programs and answers of the wrong length cannot be certified. -/
theorem checkSingle_exact (P : GroundProgram) (s : Array WfsVal) :
    (∃ k, checkSingle P s k = true) ↔ P.WF ∧ s.size = P.numAtoms ∧
      SameSet (trueSet s) (wfsT P) ∧ SameSet (falseSet s) (wfsF P) := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨wf, hs, _, hc⟩ := (checkSingle_iff_wf P s k).mp h
    exact ⟨wf, hs, (wfsSingleRank_iff wf.2.2 _ _).mp ⟨_, hc⟩⟩
  · rintro ⟨wf, hs, ht, hf⟩
    refine ⟨canonicalRanks P, (checkSingle_iff wf _ _).mpr ⟨hs, ?_⟩⟩
    rw [funext ht, funext hf]
    exact canonicalRanks_spec wf

/-- The linear conversion of an existing dual certificate always passes
the executable scan. The input functions supply the solver's two columns. -/
theorem checkSingle_generate {P : GroundProgram} (wf : P.WF) {s : Array WfsVal}
    (hs : s.size = P.numAtoms) {sigma ellS : Nat → BitVec 64}
    (hc : DualRankCert P (trueSet s) (falseSet s) sigma ellS) :
    checkSingle P s (generate P.numAtoms (trueSet s) (falseSet s) sigma ellS) = true :=
  (checkSingle_iff wf _ _).mpr ⟨hs, generate_spec wf hc⟩

/-- Supply materialized columns for constant-time key access. The array
views use zero on absent indices, so callers can omit unused trailing
zeros when they have a valid dual certificate for those views. -/
def generateFromArrays (s : Array WfsVal) (sigma ellS : Array (BitVec 64)) : Array Nat :=
  generate s.size (trueSet s) (falseSet s) (fun a => sigma.getD a 0) (fun a => ellS.getD a 0)

theorem checkSingle_generateFromArrays {P : GroundProgram} (wf : P.WF) {s : Array WfsVal}
    (hs : s.size = P.numAtoms) (sigma ellS : Array (BitVec 64))
    (hc : DualRankCert P (trueSet s) (falseSet s)
      (fun a => sigma.getD a 0) (fun a => ellS.getD a 0)) :
    checkSingle P s (generateFromArrays s sigma ellS) = true := by
  unfold generateFromArrays
  rw [hs]
  exact checkSingle_generate wf hs hc

variable {P : GroundProgram}

theorem emitWfsSingleRankCircuit_sat_iff (wf : P.WF) (hm : P.rules.length < 2^32)
    (pub : List (BitVec 64)) :
    (∃ w, (emitWfsSingleRankCircuit P).Sat pub w) ↔ pub = wfsPubIo P := by
  constructor
  · rintro ⟨_, h⟩
    exact (emitWfsSingleRankCircuit_decode wf hm h).1
  · rintro rfl
    obtain ⟨w, hs, _⟩ := emitWfsSingleRankCircuit_complete wf hm (canonicalRanks_spec wf).2
    exact ⟨w, hs⟩

private theorem changeRank (wf : P.WF) {t f : AtomSet} {k l : Nat → Nat}
    (hc : SingleRankCert P t f k) (he : ∀ a, a < P.numAtoms → k a = l a) :
    SingleRankCert P t f l := by
  refine ⟨⟨hc.bounded_t, hc.bounded_f, hc.disjoint, ?_, hc.closed_t, ?_, ?_⟩, ?_⟩
  · intro a ha
    rw [← he a ha]
    exact hc.bounded_rank a ha
  · intro a ht
    obtain ⟨r, hr, eq, hp, hn⟩ := hc.t_rank a ht
    refine ⟨r, hr, eq, ?_, ?_⟩
    · intro b hb
      rw [← he b ((wf.2.2 r hr).2.1 b hb), ← he a (hc.bounded_t a ht)]
      exact hp b hb
    · intro b hb
      rw [← he b ((wf.2.2 r hr).2.2 b hb), ← he a (hc.bounded_t a ht)]
      exact hn b hb
  · intro a hf r hr eq
    rcases hc.f_unfounded a hf r hr eq with ⟨b, hb, fb, le⟩ | ⟨c, hc', tc, lt⟩
    · exact Or.inl ⟨b, hb, fb, by rwa [← he b (hc.bounded_f b fb), ← he a (hc.bounded_f a hf)]⟩
    · exact Or.inr ⟨c, hc', tc, by rwa [← he c (hc.bounded_t c tc), ← he a (hc.bounded_f a hf)]⟩
  · intro a ha ht hf
    obtain ⟨r, hr, eq, hn, hp⟩ := hc.u_rank a ha ht hf
    refine ⟨r, hr, eq, hn, ?_⟩
    intro b hb
    rw [← he b ((wf.2.2 r hr).2.1 b hb), ← he a ha]
    exact hp b hb

/-- Two public words per atom, in order T then F. Undefined is (0,0). -/
def statusWords (s : Array WfsVal) : List (BitVec 64) :=
  (List.range s.size).flatMap fun a => [bitW (trueSet s a), bitW (falseSet s a)]

private theorem bits_eq {u v : Bool} : bitW u = bitW v ↔ u = v := by
  cases u <;> cases v <;> decide

private theorem statusWords_eq {s : Array WfsVal} (hs : s.size = P.numAtoms) :
    statusWords s = wfsPubIo P ↔
      SameSet (trueSet s) (wfsT P) ∧ SameSet (falseSet s) (wfsF P) := by
  unfold statusWords
  rw [hs]
  constructor
  · intro h
    have eq (l : List Nat)
        (e : (l.flatMap fun a => [bitW (trueSet s a), bitW (falseSet s a)]) =
             (l.flatMap fun a => [bitW (wfsT P a), bitW (wfsF P a)])) :
        ∀ a ∈ l, trueSet s a = wfsT P a ∧ falseSet s a = wfsF P a := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
          bits_eq] at e
        exact List.forall_mem_cons.mpr ⟨⟨e.1, e.2.1⟩, ih e.2.2⟩
    have onAtoms (a : Nat) : trueSet s a = wfsT P a ∧ falseSet s a = wfsF P a := by
      by_cases ha : a < P.numAtoms
      · exact eq _ h a (List.mem_range.mpr ha)
      · have h1 : wfsT P a = false := Bool.eq_false_iff.mpr (fun h => ha (wfs_bounded_T P h))
        have h2 : wfsF P a = false := Bool.eq_false_iff.mpr (fun h => ha (wfs_bounded_F P h))
        simp [trueSet, falseSet, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none
          (show s.size ≤ a by omega), h1, h2]
    exact ⟨fun a => (onAtoms a).1, fun a => (onAtoms a).2⟩
  · rintro ⟨ht, hf⟩
    rw [funext ht, funext hf]
    rfl

/-- The array checker and circuit accept precisely the same *individual*
certificates, even when an answer admits several different orders. -/
theorem emitWfsSingleRankCircuit_rank_iff (wf : P.WF) (hm : P.rules.length < 2^32)
    (s : Array WfsVal) (k : Array Nat) (hs : s.size = P.numAtoms) (hk : k.size = P.numAtoms) :
    (∃ w, (emitWfsSingleRankCircuit P).Sat (statusWords s) w ∧
      ∀ a, a < P.numAtoms → (w (atomSigma a)).toNat = k.getD a 0) ↔
      checkSingle P s k = true := by
  rw [checkSingle_iff wf, and_iff_right hs, and_iff_right hk]
  constructor
  · rintro ⟨w, h, he⟩
    obtain ⟨hp, hc⟩ := emitWfsSingleRankCircuit_decode wf hm h
    obtain ⟨ht, hf⟩ := (statusWords_eq hs).mp hp
    rw [funext ht, funext hf]
    exact changeRank wf hc he
  · intro hc
    rw [(statusWords_eq hs).mpr ((wfsSingleRank_iff wf.2.2 _ _).mp ⟨_, hc⟩)]
    exact emitWfsSingleRankCircuit_complete wf hm hc

#assert_std_axioms wfsSingleRank_iff wfsSingleRank_gamma_iff checkSingle_exact checkSingle_generate
  checkSingle_generateFromArrays checkSingle_eq_fast checkSingleProfile_eq emitWfsDualRankCircuit_sat_iff
  emitWfsSingleRankCircuit_sat_iff emitWfsSingleRankCircuit_rank_iff
  selfLoop_needs_u_rank positiveCycle_forces_false negativeCycle_forces_undefined factChain_tight

end Dsig.Logic.WfsSingleRank
