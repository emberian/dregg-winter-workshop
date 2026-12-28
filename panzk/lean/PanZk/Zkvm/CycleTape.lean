-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.Tape
import PanZk.Zkvm.TransparentDuplex

/-! # A tape's draws are the native duplex's

`Dsig.Sheetpan.Tape.calls_sound` makes each permutation call of a key's Keccak segment one duplex call. Here the calls of one
duplex, from its start to the next, are run together: `tape_draws` says that the rate words at the offsets a schedule draws
from are what `dsig_field::Duplex` draws on the absorbed words, for every event list whose cursor gives those calls. With
`Tape.state_sound` this holds of the state an opening continues from as well (`tape_state`).

`schedule_sound` supplies the native side. What is left for the caller is the schedule itself: that the call table and the
absorbed words of the key are those of the verifier it stands for. -/
namespace PanZk.Zkvm.CycleTape

open Dsig.Sheetpan
open PanZk.Zkvm.TransparentReplay (padBlock absorbed drawn)
open PanZk.Zkvm.TransparentDuplex
set_option autoImplicit false

/-- 64-bit words as the replay model holds them. -/
def bits (s : List UInt64) : List (BitVec 64) := s.map UInt64.toBitVec

theorem bits_getD (s : List UInt64) (i : Nat) : (bits s).getD i 0#64 = (s.getD i 0).toBitVec := by
  simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

/-- The block the rows absorb is the block the replay absorbs. -/
theorem block_bits (s : List UInt64) (msg : Nat → UInt64) (A : Nat → BitVec 64) (k : Nat)
    (hA : ∀ i < k, A i = (msg i).toBitVec) : bits (Tape.block s msg k) = padBlock (bits s) A k := by
  unfold Tape.block padBlock bits
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  have hs := bits_getD s i
  unfold bits at hs
  have h1 : (if i < k then msg i else 0).toBitVec = if i < k then A i else 0#64 := by
    split
    · next h => exact (hA i h).symm
    · rfl
  have h2 : (if i = k then (0x30 : UInt64) else 0).toBitVec = if i = k then 0x30#64 else 0#64 := by split <;> rfl
  have h3 : (if i = 16 then (0x8000000000000000 : UInt64) else 0).toBitVec =
      if i = 16 then 0x8000000000000000#64 else 0#64 := by split <;> rfl
  simp only [Function.comp, Tape.padWord, UInt64.toBitVec_xor]
  rw [h1, h2, h3, hs, BitVec.xor_assoc, BitVec.xor_assoc]

section tape
variable {seg : Nat → Seg} {perm : List UInt64 → List UInt64} {q : List (BitVec 64) → List (BitVec 64)}
  {n out : Nat} {starts : List Nat} {len : Nat → Nat} {msg : Nat → Nat → UInt64}

/-- What a table that satisfies the tape's pieces gives of its calls: `Tape.calls_sound`'s hypotheses. -/
structure Holds (seg : Nat → Seg) (perm : List UInt64 → List UInt64) (n out : Nat) (starts : List Nat) (len : Nat → Nat)
    (msg : Nat → Nat → UInt64) : Prop where
  first : Tape.st starts 0 = 0
  some : 0 < starts.length
  links : (Tape.links.piece (Tape.params n out starts)).Linked seg
  keccak : ({ seg := 0, src := 0, dst := out, stride := 5, count := n } : Perm).Holds perm (seg 0)
  origin : seg 0 25 = 0
  absorbs : Tape.Absorbs (seg 0) n out starts len msg
  short : ∀ c < n, len c ≤ 16

/-- The calls `cs` of one duplex: it starts at call `a` and no other start lies in it, and the words it absorbs are `A` in order. -/
structure Run (n : Nat) (starts : List Nat) (len : Nat → Nat) (msg : Nat → Nat → UInt64) (a : Nat) (cs : List (Nat × Bool))
    (A : Nat → BitVec 64) : Prop where
  start : a ∈ starts
  alone : ∀ i, 0 < i → i < cs.length → a + i ∉ starts
  fits : a + cs.length ≤ n
  len : ∀ i (h : i < cs.length), len (a + i) = cs[i].1
  words : ∀ i (h : i < cs.length), ∀ j < cs[i].1, A (absorbed (cs.take i) + j) = (msg (a + i) j).toBitVec

/-- **The output of each call is the state of the duplex after it.** -/
theorem tape_state (h : Holds seg perm n out starts len msg) (hq : ∀ s, bits (perm s) = q (bits s))
    {a : Nat} {cs : List (Nat × Bool)} {A : Nat → BitVec 64} (r : Run n starts len msg a cs A) :
    ∀ i, i < cs.length → bits (state25 (seg 0) (out + 32 * (a + i))) = stateOf q (cs.take (i + 1)) A := by
  have step : ∀ i (hi : i < cs.length), bits (Tape.before (seg 0) out starts (a + i)) = stateOf q (cs.take i) A →
      bits (state25 (seg 0) (out + 32 * (a + i))) = stateOf q (cs.take (i + 1)) A := by
    intro i hi hb
    rw [Tape.calls_sound perm n out starts len msg h.first h.some h.links h.keccak h.origin h.absorbs h.short (a + i)
      (by have := r.fits; omega), hq, block_bits _ _ (fun j => A (absorbed (cs.take i) + j)) _
      (fun j hj => r.words i hi j (by rwa [r.len i hi] at hj)), hb, r.len i hi, List.take_succ_eq_append_getElem hi]
    exact (stateFrom_snoc q A _ (cs.take i) cs[i].1 cs[i].2).symm
  intro i
  induction i with
  | zero =>
    intro hi
    refine step 0 hi ?_
    rw [Tape.before, ite_eq_left (by simpa using r.start)]
    simp [bits, stateOf, stateFrom]
  | succ i ih =>
    intro hi
    refine step (i + 1) hi ?_
    rw [Tape.before, ite_eq_right (r.alone (i + 1) (by omega) hi), show a + (i + 1) - 1 = a + i by omega]
    exact ih (by omega)

/-- The rate words of a call that is drawn from are the drawn words of the replay. -/
theorem tape_squeezed (h : Holds seg perm n out starts len msg) (hq : ∀ s, bits (perm s) = q (bits s))
    {a : Nat} {cs : List (Nat × Bool)} {A : Nat → BitVec 64} (r : Run n starts len msg a cs A)
    (i : Nat) (hi : i < cs.length) (hs : cs[i].2 = true) (j : Nat) (hj : j < 17) :
    (seg 0 (out + 32 * (a + i) + j)).toBitVec = squeezed q cs A (17 * drawn (cs.take i) + j) := by
  have e : cs.take (i + 1) = cs.take i ++ [(cs[i].1, true)] := by
    rw [List.take_succ_eq_append_getElem hi, ← hs]
  have hd : drawn (cs.take (i + 1)) = drawn (cs.take i) + 1 := by rw [e, drawn_append]; rfl
  have whole : squeezed q cs A (17 * drawn (cs.take i) + j) = squeezed q (cs.take (i + 1)) A (17 * drawn (cs.take i) + j) := by
    have := squeezed_append q A (cs.take (i + 1)) (cs.drop (i + 1)) (17 * drawn (cs.take i) + j) (by rw [hd]; omega)
    rwa [List.take_append_drop] at this
  rw [whole, ← Tape.state25_getD (seg 0) (out + 32 * (a + i)) j (by omega), ← bits_getD, tape_state h hq r i hi, e]
  exact (squeezed_last q A (cs.take i) cs[i].1 j hj).symm

/-- **Every draw of the native duplex is a rate word of the tape.** `es` is what the verifier does on one duplex: the words it
absorbs, its draws and alignments. The tape holds the calls that `es` makes and absorbs its words. Then the `k`-th word that
`dsig_field::Duplex` draws on `es` is rate word `doffs[k] - 17 s` of the call `i` drawn from after `s` others. -/
theorem tape_draws (h : Holds seg perm n out starts len msg) (hq : ∀ s, bits (perm s) = q (bits s)) {a : Nat} (es : List Event)
    {A : Nat → BitVec 64} (r : Run n starts len msg a (cursorRun es {}).calls A)
    (hA : ∀ k (hk : k < (absorbs es).length), A k = (absorbs es)[k])
    (k : Nat) (h₁ : k < (Duplex.run q es Duplex.new).1.length) (h₂ : k < (cursorRun es {}).doffs.length)
    (i : Nat) (hi : i < (cursorRun es {}).calls.length) (hs : (cursorRun es {}).calls[i].2 = true) (j : Nat) (hj : j < 17)
    (hd : (cursorRun es {}).doffs[k] = 17 * drawn ((cursorRun es {}).calls.take i) + j) :
    (Duplex.run q es Duplex.new).1[k] = (seg 0 (out + 32 * (a + i) + j)).toBitVec := by
  rw [((schedule_sound q es A hA).2.2.1 k h₁ h₂).1, hd]
  exact (tape_squeezed h hq r i hi hs j hj).symm

/-- The state that an opening continues from, in its data segment, is the native duplex's at the end of `es`. -/
theorem tape_end (h : Holds seg perm n out starts len msg) (hq : ∀ s, bits (perm s) = q (bits s)) {a : Nat} (es : List Event)
    {A : Nat → BitVec 64} (r : Run n starts len msg a (cursorRun es {}).calls A) (hc : (cursorRun es {}).calls ≠ [])
    (hA : ∀ k (hk : k < (absorbs es).length), A k = (absorbs es)[k]) (dst : Nat)
    (hl : (Tape.state.piece [out, a + (cursorRun es {}).calls.length, dst]).Linked seg) :
    bits (state25 (seg 1) dst) = (Duplex.run q es Duplex.new).2.state := by
  have hp : 0 < (cursorRun es {}).calls.length := List.length_pos_iff.2 hc
  rw [Tape.state_sound out _ dst hl, (schedule_sound q es A hA).2.2.2.2.2.2.2.1,
    show a + (cursorRun es {}).calls.length - 1 = a + ((cursorRun es {}).calls.length - 1) by omega,
    tape_state h hq r _ (by omega), show (cursorRun es {}).calls.length - 1 + 1 = (cursorRun es {}).calls.length by omega,
    List.take_length]

end tape

#assert_std_axioms tape_state tape_squeezed tape_draws tape_end

end PanZk.Zkvm.CycleTape
