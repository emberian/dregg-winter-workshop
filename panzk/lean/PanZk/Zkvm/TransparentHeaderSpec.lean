import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.TransparentVmSpec

/-! # What the header step of a transparent child checks

The emitter's first step is `TransparentEmit.headerProg header free`, run
from the empty duplex position: it absorbs the native verifier's header words
in order, checking each against the receiver's word, except the words at the
positions `free` names (the commitment root), which it absorbs unchecked.

* `headerProg_spec`: from any position, the program checks exactly that every
  word of the absorbed stream at `apos + i` outside the free positions is
  `header[i]`, and it ends at the position `absorbN header.length`.
* `headerProg_accepts_iff`: the program the emitter builds (from the empty
  position) accepts on streams `S` exactly when `S 0 i = header[i]` for every
  `i` outside the free positions. -/

namespace PanZk.Zkvm.TransparentHeaderSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec

set_option autoImplicit false

variable {F : Dsig.BinField.ChallengeField}

variable {S : Streams}

/-- **The header's checks.** Run from `s`, `headerProg words free` checks that
the absorbed word at `apos + i` is `words[i]` for every `i` that `free` does
not name, and ends `words.length` absorbed words later. -/
theorem headerProg_spec {s : St F} (h : Inv S s) (words : List Nat) (free : Nat → Bool) :
    Spec S s (TransparentEmit.headerProg words free)
      (∀ i (hi : i < words.length), free i = false → S 0 (s.cur.apos + i) = BitVec.ofNat 64 words[i])
      (fun _ s' => s'.cur = absorbN words.length s.cur ∧ s'.epos = s.epos) := by
  unfold TransparentEmit.headerProg
  refine (Spec.forM _ words.zipIdx (fun i s' => s'.cur = absorbN i s.cur ∧ s'.epos = s.epos)
    (fun i => free i = false → S 0 (s.cur.apos + i) = BitVec.ofNat 64 (words.getD i 0)) ?_ s h
    ⟨rfl, rfl⟩).conseq ?_ ?_
  · rintro i hi s1 h1 ⟨hc, he⟩
    have hi' : i < words.length := by simpa using hi
    have hl : words.zipIdx[i] = (words[i], i) := by simp
    rw [hl]
    dsimp only
    have hpos : s1.cur.apos = s.cur.apos + i := by rw [hc, absorbN_apos]
    have hw : words.getD i 0 = words[i] := by simp [hi']
    cases hf : free i
    · rw [ite_eq_right (by simp)]
      refine (absorbConst_spec h1 _).conseq ?_ ?_
      · rw [hpos, hw]; simp
      · rintro _ s2 _ ⟨hc2, he2⟩
        exact ⟨by rw [hc2, hc]; rfl, he2.trans he⟩
    · rw [ite_eq_left rfl]
      refine Spec.bindT (absorbFree_spec h1 1) ?_
      rintro _ s2 hE ⟨-, hc2, he2⟩
      exact (Spec.pure hE.inv PUnit.unit ⟨by rw [hc2, hc]; rfl, he2.trans he⟩).conseq
        (by simp) fun _ _ _ hq => hq
  · rw [List.length_zipIdx]
    constructor
    · intro hq i hi hf
      have := hq i hi hf
      simpa [hi] using this
    · intro hq i hi hf
      simpa [hi] using hq i hi hf
  · rintro _ s' _ hq
    rw [List.length_zipIdx] at hq
    exact hq

/-- **The header step's meaning.** The program the emitter builds for the
header (from the empty duplex position) accepts on streams `S` exactly when
every absorbed word `i` outside the free positions is the receiver's
`header[i]`. -/
theorem headerProg_accepts_iff (words : List Nat) (free : Nat → Bool) :
    accepts (build (F := F) {} (TransparentEmit.headerProg words free)).2.prog S ↔
      ∀ i (hi : i < words.length), free i = false → S 0 i = BitVec.ofNat 64 words[i] := by
  have h := (headerProg_spec (S := S) (s := ({ cur := {}, epos := 0 } : St F)) (inv_init {} 0) words free).1
  rw [build, accepts_iff _ {} 0 h]
  simp

#assert_std_axioms headerProg_spec headerProg_accepts_iff

/-! ## A check that takes the header from its key

A receiver that holds the header's words need not be sent them. It lays its own
words over the absorbed stream, at every position of the header that `free` does
not name, and runs the transcript on that. -/

/-- The streams with the receiver's header laid over them: absorbed word `i` of
the header is `words[i]` unless `free` names it; every other word is the
stream's own. -/
def laid (words : List Nat) (free : Nat → Bool) (S : Streams) : Streams := fun k i =>
  if k = 0 ∧ i < words.length ∧ free i = false then BitVec.ofNat 64 (words.getD i 0) else S k i

/-- Laying the header changes no word that `free` names and no word after the header. -/
theorem laid_free (words : List Nat) (free : Nat → Bool) (S : Streams) {i : Nat}
    (h : words.length ≤ i ∨ free i = true) : laid words free S 0 i = S 0 i := by
  unfold laid
  rcases h with h | h
  · rw [ite_eq_right (fun hc => absurd hc.2.1 (Nat.not_lt.mpr h))]
  · rw [ite_eq_right (fun hc => by rw [h] at hc; exact Bool.noConfusion hc.2.2)]

/-- Laying the header changes no stream but the absorbed one. -/
theorem laid_other (words : List Nat) (free : Nat → Bool) (S : Streams) {k : Nat} (h : k ≠ 0) (i : Nat) :
    laid words free S k i = S k i := by
  unfold laid
  rw [ite_eq_right (fun hc => h hc.1)]

/-- **The header step accepts what is laid.** Whatever the streams hold, the
header's program accepts them with the receiver's words laid over them. -/
theorem headerProg_accepts_laid (words : List Nat) (free : Nat → Bool) (S : Streams) :
    accepts (build (F := F) {} (TransparentEmit.headerProg words free)).2.prog (laid words free S) := by
  rw [headerProg_accepts_iff]
  intro i hi hf
  have hw : words.getD i 0 = words[i] := by simp [hi]
  unfold laid
  rw [ite_eq_left ⟨rfl, hi, hf⟩, hw]

/-- **Laying is the identity on accepted streams.** Streams the header step
accepts already hold the receiver's words, so a check that lays them accepts
exactly the proofs a check that compares them accepts, and reads the same words. -/
theorem laid_of_accepts (words : List Nat) (free : Nat → Bool) (S : Streams)
    (h : accepts (build (F := F) {} (TransparentEmit.headerProg words free)).2.prog S) :
    laid words free S = S := by
  rw [headerProg_accepts_iff] at h
  funext k i
  unfold laid
  split
  · rename_i hc
    obtain ⟨rfl, hi, hf⟩ := hc
    have hw : words.getD i 0 = words[i] := by simp [hi]
    rw [hw, h i hi hf]
  · rfl

#assert_std_axioms laid_free laid_other headerProg_accepts_laid laid_of_accepts

end PanZk.Zkvm.TransparentHeaderSpec
