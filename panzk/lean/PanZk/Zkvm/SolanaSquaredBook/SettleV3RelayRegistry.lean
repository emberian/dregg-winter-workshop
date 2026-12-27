-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelaySound
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanProgram

/-!
# Bind the two descriptor names to the intended state programs

The registration check reads constants in the lowered segments of the
child itself. A caller-supplied book label is insufficient. The eight words
immediately before the 39-word statement have to be the digest of the
encoded state book, its domain and its rounds. The descriptor name is
computed with the same word duplex as the machine in the relay.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.Relay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentMachine (Child IsProof nameOf absorbAll describes)
open PanZk.Zkvm.TransparentDuplex (perm)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.SemVmBookDigest (bookDomain digestBytes)
open PanZk.WitnessedCall.Text (lanesOf)
open Dsig.Emit (KeccakState)

set_option autoImplicit false

/-- Read the descriptor in linear time using a word array and the native
word duplex. The descriptor is always a whole number of 16-word blocks. -/
private def absorb (a : Array Word) : Nat → Nat → KeccakState → KeccakState
  | 0, _, k => k
  | n+1, i, k =>
    absorb a n (i + 16) (Dsig.Emit.Duplex.call k
      ((List.range 16).map fun j => UInt64.ofBitVec (a.getD (i+j) 0#64)))

private theorem absorb_eq (D : List Word) (n i : Nat) (k : KeccakState) (st : List Word)
    (h : ∀ j < 25, lanesOf k j = st.getD j 0#64) :
    ∀ j < 25, lanesOf (absorb D.toArray n i k) j =
      (absorbAll (perm 12) (fun j => D.getD j 0#64) n i st).getD j 0#64 := by
  induction n generalizing i k st with
  | zero => exact h
  | succ n ih =>
    rw [absorb, absorbAll]
    apply ih
    simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using
      (TransparentOpeningSound.call_lanes k st h (fun j => D.getD (i+j) 0#64) 16 (by decide))

def descriptorName (D : List Word) : Dg :=
  let ks := absorb D.toArray (D.length / 16) 0 {}
  Fold.dgS (lanesOf ks) 0

theorem descriptorName_eq (D : List Word) :
    descriptorName D = Fold.dgS (fun i => (nameOf 12 D).getD i 0#64) 0 := by
  have h (j : Nat) (hj : j < 4) :
      lanesOf (absorb D.toArray (D.length / 16) 0 {}) j = (nameOf 12 D).getD j 0#64 := by
    rw [absorb_eq D _ _ _ (List.replicate 25 0#64) (fun i hi => by
      rw [TransparentOpeningSponge.lanesOf_empty i hi, TransparentMachine.zero_getD]) j (by omega)]
    simp [nameOf, List.getD_eq_getElem?_getD, hj]
  exact Dg.ext (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))

/-- These books all have the same state ABI, domain and rounds. -/
def identityWords (b : SemBook) : List Word :=
  let bs := encodeStateBook b custodyAbi
  let digest := Dsig.Emit.turboShake256List bs.data.toList bookDomain digestBytes
  ((List.range 6).map fun i => leWord ((digest.drop (8*i)).take 8)) ++ [0x1f#64, 12#64]

def Registered.forBook (d : Registered) (b : SemBook) : Bool :=
  let wanted := identityWords b
  decide (8 ≤ d.header) && (List.range 8).all fun i =>
    d.child.segs.any fun seg => seg.words.contains (0, d.header - 8 + i, wanted.getD i 0#64)

theorem Registered.pinned {d : Registered} {b : SemBook} (ok : d.forBook b = true)
    {S : Streams} (proof : IsProof d.child S) :
    8 ≤ d.header ∧ ∀ i < 8, S 0 (d.header - 8 + i) = (identityWords b).getD i 0#64 := by
  simp only [forBook, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  refine ⟨ok.1, fun i hi => ?_⟩
  obtain ⟨seg, hm, hw⟩ := List.any_eq_true.mp (ok.2 i hi)
  obtain ⟨_, hs⟩ := proof.segs _ hm
  exact hs.2.2 _ (List.contains_iff_mem.mp hw)

theorem Accepted.named {d : Registered} {tag : Word} {words : List Word} {b : SemBook}
    (accepted : Accepted d tag words) (ok : d.forBook b = true) :
    ∃ S : Streams, IsProof d.child S ∧
      (∀ i < 8, S 0 (d.header - 8 + i) = (identityWords b).getD i 0#64) ∧
      S 0 d.header = tag ∧ S 0 (d.header + 1) = 0#64 ∧ S 0 (d.header + 2) = 0#64 ∧
      S 0 (d.header + 3) = 4294967296#64 ∧ S 0 (d.header + 10) = 0#64 ∧
      words = LastProofSteps.Shown.custody.order.map (fun i => S 0 (d.header + i)) := by
  obtain ⟨S, proof, rest⟩ := accepted
  exact ⟨S, proof, (Registered.pinned ok proof).2, rest⟩

/-- Recover the hypothesis used by the run theorem from checked data.
The program's name is tested on this very child. -/
def register (D : List Word) (c : Child) (header : Nat) (b : SemBook) : Option Registered := do
  if hd : describes D c = true then
    if hs : c.stated = (List.range 39).map (header + ·) then
      let d : Registered := ⟨D, c, header, hd, hs⟩
      if d.forBook b then some d else none
    else none
  else none

theorem register_sound {D : List Word} {c : Child} {header : Nat} {b : SemBook} {d : Registered}
    (h : register D c header b = some d) :
    d.descriptor = D ∧ d.child = c ∧ d.header = header ∧ d.forBook b = true ∧ d.name = descriptorName D := by
  unfold register at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · rename_i ok
        cases h
        exact ⟨rfl, rfl, rfl, ok, (descriptorName_eq D).symm⟩
      · cases h
    · cases h
  · cases h

#tooth registered_book_word_refused : ∀ (d : Registered) (b : SemBook) (S : Streams) (i : Nat),
    d.forBook b = true → i < 8 → S 0 (d.header - 8 + i) ≠ (identityWords b).getD i 0#64 →
    ¬ IsProof d.child S := by
  intro d b S i ok hi wrong proof
  exact wrong ((Registered.pinned ok proof).2 i hi)

#assert_std_axioms descriptorName_eq Registered.pinned Accepted.named register_sound registered_book_word_refused
end PanZk.Zkvm.SolanaSquared.Book.Relay
