-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabRun
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.PolytopePortfolioVault

/-!
# A hidden ladder under posted sets, as a circuit

Whoever sold four neighbouring bands of one price shows that the sets posted are enough, and not how many of each it sold. What is registered of the ladder is a commitment:
256 bits of TurboSHAKE256 of the four sizes and a salt (`bandCommit`). The circuit has the sets and the commitment as its public words. It hashes its private sizes and salt
to the commitment and compares each size with the sets; by `bands_covered_iff` that is all there is to covering them.

* `bandCircuit_sat_iff`: the circuit has a witness on the sets and a commitment exactly when the commitment opens to sizes that the sets cover.
* `registered_bands_covered`: a proof against the commitment that was registered for a ladder covers that ladder, or the six words in the proof and the six that were
  registered are two blocks of one digest (`BandBreak`).
* `tooth_underposted_band`: with one set posted and a band of two registered, every proof is such a pair of blocks. `bandCircuit_admits_unit`: four bands of one have a
  proof under one set, whatever the salt.

`solana_squared::polytope_margin::bands` proves and checks it.
-/

namespace PanZk.Zkvm.SolanaSquared.PolytopeVault

open Dsig.Compiler Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Bushel.UnimodularClearing (sumGoods)
open PanZk.Zkvm.SolanaSquared.PartitionMarket

set_option autoImplicit false

/-! ## The commitment -/

def bandCommitTag : List UInt8 := "SSQBANDS1".toUTF8.data.toList

/-- What is registered of a ladder: the first 32 bytes of TurboSHAKE256 of the tag, the four sizes in ladder order and a salt of two words, as four words. -/
def bandCommit (a b c d s t : BitVec 64) : List (BitVec 64) := turboShake1Block32 bandCommitTag [a, b, c, d, s, t]

/-! ## The circuit

Word 0 is the sets, words 1 to 4 the sizes, words 5 and 6 the salt: these seven are what a prover is given. Words 7 to 331 are the thirteen states of the hash, the last of
which begins with the commitment at 307; words 332 to 335 are the carries of the four comparisons. -/

/-- The block is absorbed, twelve rounds are taken, and for each size the carry out of `sets + ¬size + 1` is one. -/
def bandRows : List SlabAndRow :=
  (List.range 25).map (SlabKeccak.absorbRow 7 bandCommitTag [1, 2, 3, 4, 5, 6] 0x1F) ++ SlabKeccak.emitTurboShake12OneBlock 7 ++
    (List.range 4).flatMap fun m =>
      [carryRow (SlabLin.word 0) (SlabLin.word (m + 1)).not (SlabLin.const 1#64) (332 + m), topBitRow .always (332 + m) 1#64]

/-- The sets and the commitment are public; the sizes and the salt are hidden. -/
def bandCircuit : SlabCircuit where
  numWords := 336
  pubIoWords := [0, 307, 308, 309, 310]
  andRows := bandRows

theorem bandCircuit_sat (pub : List (BitVec 64)) (w : Nat → BitVec 64) :
    bandCircuit.Sat pub w ↔ pub = [w 0, w 307, w 308, w 309, w 310] ∧ ∀ r ∈ bandRows, r.Sat w := by
  rw [sat_iff_pubIo]
  constructor
  · rintro ⟨io, rows, -, -⟩
    exact ⟨io, rows⟩
  · rintro ⟨io, rows⟩
    exact ⟨io, rows, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- **What the rows say**, row for row. -/
theorem bandRows_sat (w : Nat → BitVec 64) :
    (∀ r ∈ bandRows, r.Sat w) ↔
      (∀ j, j < 25 → w (7 + j) = SlabKeccak.limbOfBytes
        (SlabKeccak.padBlockByte (bandCommitTag ++ [w 1, w 2, w 3, w 4, w 5, w 6].flatMap SlabKeccak.le8) 0x1F) j) ∧
      (∀ k, k < 12 → ∀ i, i < 25 →
        w (7 + 25 * (k + 1) + i) = SlabKeccak.keccakRoundBV (SlabKeccak.rc12 k) (fun j => w (7 + 25 * k + j)) i) ∧
      ∀ m, m < 4 → (carryRow (SlabLin.word 0) (SlabLin.word (m + 1)).not (SlabLin.const 1#64) (332 + m)).Sat w ∧
        (topBitRow .always (332 + m) 1#64).Sat w := by
  unfold bandRows
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_, fun m hm => ?_⟩
    · exact (SlabKeccak.absorbRow_sat_iff w 7 bandCommitTag [1, 2, 3, 4, 5, 6] 0x1F j).1
        (h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
    · exact (SlabKeccak.turboShake12OneBlock_sat_iff 7 w).1 fun r hr => h r (List.mem_append_left _ (List.mem_append_right _ hr))
    · have at_ : ∀ r, r ∈ [carryRow (SlabLin.word 0) (SlabLin.word (m + 1)).not (SlabLin.const 1#64) (332 + m), topBitRow .always (332 + m) 1#64] → r.Sat w :=
        fun r hr => h r (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, hr⟩))
      exact ⟨at_ _ List.mem_cons_self, at_ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨absorbed, rounds, compared⟩ r hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
        exact (SlabKeccak.absorbRow_sat_iff w 7 bandCommitTag [1, 2, 3, 4, 5, 6] 0x1F j).2 (absorbed j (List.mem_range.1 hj))
      · exact (SlabKeccak.turboShake12OneBlock_sat_iff 7 w).2 rounds r hr
    · obtain ⟨m, hm, hr⟩ := List.mem_flatMap.1 hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact (compared m (List.mem_range.1 hm)).1
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact (compared m (List.mem_range.1 hm)).2
        · exact absurd hr List.not_mem_nil

/-! ### From a witness -/

/-- The words at 307 are the commitment of the words at 1 to 6. -/
theorem band_digest {w : Nat → BitVec 64}
    (absorbed : ∀ j, j < 25 → w (7 + j) = SlabKeccak.limbOfBytes
      (SlabKeccak.padBlockByte (bandCommitTag ++ [w 1, w 2, w 3, w 4, w 5, w 6].flatMap SlabKeccak.le8) 0x1F) j)
    (rounds : ∀ k, k < 12 → ∀ i, i < 25 →
      w (7 + 25 * (k + 1) + i) = SlabKeccak.keccakRoundBV (SlabKeccak.rc12 k) (fun j => w (7 + 25 * k + j)) i) :
    [w 307, w 308, w 309, w 310] = bandCommit (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) := by
  have out : ∀ m, m < 25 → w (307 + m) =
      SlabKeccak.turboShakeOut (bandCommitTag ++ [w 1, w 2, w 3, w 4, w 5, w 6].flatMap SlabKeccak.le8) 0x1F m := by
    intro m hm
    have last := SlabKeccak.rounds_of_rel 7 w rounds 12 (Nat.le_refl _) m hm
    have e : 7 + 25 * 12 + m = 307 + m := by omega
    rw [e] at last
    exact last.trans (SlabKeccak.keccakRounds_congr absorbed 12 m hm)
  have e0 : w 307 = _ := out 0 (by decide)
  have e1 : w 308 = _ := out 1 (by decide)
  have e2 : w 309 = _ := out 2 (by decide)
  have e3 : w 310 = _ := out 3 (by decide)
  rw [e0, e1, e2, e3]
  rfl

/-- A comparison's two rows say that the size is at most the sets. -/
theorem band_le {w : Nat → BitVec 64} {m : Nat}
    (carried : (carryRow (SlabLin.word 0) (SlabLin.word (m + 1)).not (SlabLin.const 1#64) (332 + m)).Sat w)
    (top : (topBitRow .always (332 + m) 1#64).Sat w) : (w (m + 1)).toNat ≤ (w 0).toNat := by
  have one := topBitRow_sound top trivial
  have spec := (carryRow_spec (by rw [eval_const]; exact one_bits) carried).1
  rw [one, eval_word, eval_not, eval_word, eval_const, BitVec.toNat_not,
    show ((1#64 : BitVec 64).getLsbD 0).toNat = 1 from by decide, show (1#64 : BitVec 64).toNat = 1 from by decide] at spec
  have := (w (m + 1)).isLt
  have := (w 0).isLt
  split at spec <;> omega

/-- **What a proof says**: its public words are the sets and the commitment of the six words it has at 1 to 6, and none of the first four is over the sets. -/
theorem bandCircuit_sat_sound {pub : List (BitVec 64)} {w : Nat → BitVec 64} (h : bandCircuit.Sat pub w) :
    pub = w 0 :: bandCommit (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) ∧ ∀ m, m < 4 → (w (m + 1)).toNat ≤ (w 0).toNat := by
  obtain ⟨io, rows⟩ := (bandCircuit_sat pub w).1 h
  obtain ⟨absorbed, rounds, compared⟩ := (bandRows_sat w).1 rows
  refine ⟨?_, fun m hm => band_le (compared m hm).1 (compared m hm).2⟩
  rw [io, ← band_digest absorbed rounds]

/-! ### To a witness -/

/-- The carries of `A + B + c0` satisfy the carry row. -/
theorem carryWord_row (A B ci : BitVec 64) (c0 : Bool) (hci : ∀ i, 0 < i → ci.getLsbD i = false) (h0 : ci.getLsbD 0 = c0) :
    ((A ^^^ ((SlabCall.carryWord A B c0 <<< 1) ^^^ ci)) &&& (B ^^^ ((SlabCall.carryWord A B c0 <<< 1) ^^^ ci))) ^^^
      (SlabCall.carryWord A B c0 ^^^ ((SlabCall.carryWord A B c0 <<< 1) ^^^ ci)) = 0#64 := by
  have into : ∀ i, i < 64 → ((SlabCall.carryWord A B c0 <<< 1) ^^^ ci).getLsbD i = BitVec.carry i A B c0 := by
    intro i hi
    cases i with
    | zero =>
      have e : ((SlabCall.carryWord A B c0 <<< 1) ^^^ ci).getLsbD 0 = ci.getLsbD 0 := by simp
      rw [e, h0, BitVec.carry_zero]
    | succ n =>
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hci (n + 1) (by omega), decide_eq_true hi,
        decide_eq_false (show ¬ n + 1 < 1 by omega)]
      simp only [Bool.not_false, Bool.true_and, Bool.xor_false, Nat.add_sub_cancel]
      exact SlabCall.carryWord_bit A B c0 n (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have l := into i hi
  have c := SlabCall.carryWord_bit A B c0 i hi
  rw [BitVec.carry_succ] at c
  generalize (SlabCall.carryWord A B c0 <<< 1) ^^^ ci = L at l ⊢
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, l, c]
  cases A.getLsbD i <;> cases B.getLsbD i <;> cases BitVec.carry i A B c0 <;> rfl

/-- A word that holds the carries of its row's operands satisfies the row. -/
theorem carryRow_complete {A B : SlabLin} {c : Nat} {w : Nat → BitVec 64}
    (hw : w c = SlabCall.carryWord (A.eval w) (B.eval w) true) : (carryRow A B (SlabLin.const 1#64) c).Sat w := by
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const]
  rw [hw]
  exact carryWord_row _ _ 1#64 true one_bits (by decide)

/-- Where the size is at most the sets, the carry out of `sets + ¬size + 1` is one. -/
theorem carryWord_top {A X : BitVec 64} (h : X.toNat ≤ A.toNat) : SlabCall.carryWord A (~~~X) true >>> 63 = 1#64 := by
  have spec := (carry_spec (ci := 1#64) one_bits (carryWord_row A (~~~X) 1#64 true one_bits (by decide))).1
  rw [BitVec.toNat_not, show ((1#64 : BitVec 64).getLsbD 0).toNat = 1 from by decide] at spec
  have := X.isLt
  have := A.isLt
  apply BitVec.eq_of_toNat_eq
  rw [spec, if_pos (by omega)]
  decide

theorem topBitRow_complete {c : Nat} {v : BitVec 64} {w : Nat → BitVec 64} (h : w c >>> 63 = v) : (topBitRow .always c v).Sat w := by
  show (0#64 &&& 0#64) ^^^ ((sr63 c).xor (SlabLin.const v)).eval w = 0#64
  rw [eval_xor, eval_sr63, eval_const, h, BitVec.xor_self]
  decide

/-- The block that is hashed, as limbs. -/
def bandBlock (x : List (BitVec 64)) : Nat → BitVec 64 :=
  SlabKeccak.limbOfBytes (SlabKeccak.padBlockByte (bandCommitTag ++ x.flatMap SlabKeccak.le8) 0x1F)

/-- **The words of a proof**, for sets `s` and an opening `x` of six words: the opening, the states of the hash, the carries of the comparisons. -/
def bandTrace (s : BitVec 64) (x : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if i = 0 then s
  else if i < 7 then x.getD (i - 1) 0#64
  else if i < 332 then SlabKeccak.keccakRounds ((i - 7) / 25) (bandBlock x) ((i - 7) % 25)
  else SlabCall.carryWord s (~~~ x.getD (i - 332) 0#64) true

theorem bandTrace_in (s : BitVec 64) (x : List (BitVec 64)) {m : Nat} (hm : m < 6) : bandTrace s x (m + 1) = x.getD m 0#64 := by
  unfold bandTrace
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

theorem bandTrace_state (s : BitVec 64) (x : List (BitVec 64)) {k i : Nat} (hk : k ≤ 12) (hi : i < 25) :
    bandTrace s x (7 + 25 * k + i) = SlabKeccak.keccakRounds k (bandBlock x) i := by
  unfold bandTrace
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (7 + 25 * k + i - 7) / 25 = k from by omega, show (7 + 25 * k + i - 7) % 25 = i from by omega]

theorem bandTrace_carry (s : BitVec 64) (x : List (BitVec 64)) (m : Nat) :
    bandTrace s x (332 + m) = SlabCall.carryWord s (~~~ x.getD m 0#64) true := by
  unfold bandTrace
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

/-- **Sizes that the sets cover have a proof**, whatever the salt: `bandTrace` satisfies the circuit on the sets and their commitment. -/
theorem bandTrace_sat (s a b c d e f : BitVec 64) (ha : a.toNat ≤ s.toNat) (hb : b.toNat ≤ s.toNat) (hc : c.toNat ≤ s.toNat) (hd : d.toNat ≤ s.toNat) :
    bandCircuit.Sat (s :: bandCommit a b c d e f) (bandTrace s [a, b, c, d, e, f]) := by
  have absorbed : ∀ j, j < 25 → bandTrace s [a, b, c, d, e, f] (7 + j) = bandBlock [a, b, c, d, e, f] j := by
    intro j hj
    have h := bandTrace_state s [a, b, c, d, e, f] (k := 0) (Nat.zero_le _) hj
    rw [show 7 + 25 * 0 + j = 7 + j from by omega] at h
    exact h
  have rounds : ∀ k, k < 12 → ∀ i, i < 25 → bandTrace s [a, b, c, d, e, f] (7 + 25 * (k + 1) + i) =
      SlabKeccak.keccakRoundBV (SlabKeccak.rc12 k) (fun j => bandTrace s [a, b, c, d, e, f] (7 + 25 * k + j)) i := by
    intro k hk i hi
    rw [bandTrace_state s _ (k := k + 1) (by omega) hi, SlabKeccak.keccakRounds_succ]
    exact SlabKeccak.keccakRoundBV_congr _ (fun j hj => (bandTrace_state s _ (k := k) (by omega) hj).symm) i
  have under : ∀ m, m < 4 → ([a, b, c, d, e, f].getD m 0#64).toNat ≤ s.toNat := fun m hm =>
    match m, hm with
    | 0, _ => ha
    | 1, _ => hb
    | 2, _ => hc
    | 3, _ => hd
  have compared : ∀ m, m < 4 →
      (carryRow (SlabLin.word 0) (SlabLin.word (m + 1)).not (SlabLin.const 1#64) (332 + m)).Sat (bandTrace s [a, b, c, d, e, f]) ∧
      (topBitRow .always (332 + m) 1#64).Sat (bandTrace s [a, b, c, d, e, f]) := by
    intro m hm
    have carried : bandTrace s [a, b, c, d, e, f] (332 + m) = SlabCall.carryWord s (~~~ [a, b, c, d, e, f].getD m 0#64) true :=
      bandTrace_carry s _ m
    refine ⟨carryRow_complete ?_, topBitRow_complete ?_⟩
    · rw [eval_word, eval_not, eval_word, bandTrace_in s _ (show m < 6 by omega)]
      exact carried
    · rw [carried]
      exact carryWord_top (under m hm)
  have opened : ∀ j, j < 25 → bandTrace s [a, b, c, d, e, f] (7 + j) = SlabKeccak.limbOfBytes
      (SlabKeccak.padBlockByte (bandCommitTag ++ [bandTrace s [a, b, c, d, e, f] 1, bandTrace s [a, b, c, d, e, f] 2, bandTrace s [a, b, c, d, e, f] 3,
        bandTrace s [a, b, c, d, e, f] 4, bandTrace s [a, b, c, d, e, f] 5, bandTrace s [a, b, c, d, e, f] 6].flatMap SlabKeccak.le8) 0x1F) j :=
    absorbed
  refine (bandCircuit_sat _ _).2 ⟨?_, (bandRows_sat _).2 ⟨opened, rounds, compared⟩⟩
  exact congrArg (s :: ·) (band_digest opened rounds).symm

/-! ## What the circuit proves -/

/-- **The circuit has a witness exactly on the commitments of ladders that the sets cover**, at every joint outcome and at the failures. -/
theorem bandCircuit_sat_iff (sets : BitVec 64) (cm : List (BitVec 64)) :
    (∃ w, bandCircuit.Sat (sets :: cm) w) ↔
      ∃ (q : Nat → BitVec 64) (s t : BitVec 64), cm = bandCommit (q 0) (q 1) (q 2) (q 3) s t ∧
        ∀ ω, JointAttainable 4 ladder ω →
          0 ≤ ((sets.toNat * 100 : Nat) : Int) + sumGoods 4 fun m => rowAt (ladder m) (soldBands (fun m => (q m).toNat) m) (ω m) := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨io, le⟩ := bandCircuit_sat_sound h
    obtain ⟨rfl, rfl⟩ := List.cons.inj io
    exact ⟨fun m => w (m + 1), w 5, w 6, rfl, (bands_covered_iff _ _).1 le⟩
  · rintro ⟨q, s, t, rfl, covered⟩
    have le := (bands_covered_iff _ _).2 covered
    exact ⟨_, bandTrace_sat sets (q 0) (q 1) (q 2) (q 3) s t (le 0 (by decide)) (le 1 (by decide)) (le 2 (by decide)) (le 3 (by decide))⟩

/-- The six words of a proof are not the six registered, and have their digest. -/
def BandBreak (q : Nat → BitVec 64) (s t : BitVec 64) (w : Nat → BitVec 64) : Prop :=
  [w 1, w 2, w 3, w 4, w 5, w 6] ≠ [q 0, q 1, q 2, q 3, s, t] ∧ bandCommit (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) = bandCommit (q 0) (q 1) (q 2) (q 3) s t

/-- **A proof against a registered commitment covers the registered ladder.** The commitment is what was registered for the sizes `q` with the salt `s`, `t`. Then the
sets cover `q` at every joint outcome, or the proof's own six words are another block of the same digest. -/
theorem registered_bands_covered {sets s t : BitVec 64} {q : Nat → BitVec 64} {w : Nat → BitVec 64}
    (h : bandCircuit.Sat (sets :: bandCommit (q 0) (q 1) (q 2) (q 3) s t) w) :
    BandBreak q s t w ∨ ∀ ω, JointAttainable 4 ladder ω →
      0 ≤ ((sets.toNat * 100 : Nat) : Int) + sumGoods 4 fun m => rowAt (ladder m) (soldBands (fun m => (q m).toNat) m) (ω m) := by
  obtain ⟨io, le⟩ := bandCircuit_sat_sound h
  obtain ⟨rfl, same⟩ := List.cons.inj io
  by_cases e : [w 1, w 2, w 3, w 4, w 5, w 6] = [q 0, q 1, q 2, q 3, s, t]
  · right
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨e₀, e₁, e₂, e₃, -, -⟩ := e
    refine (bands_covered_iff _ _).1 fun m hm => ?_
    match m, hm with
    | 0, _ => exact e₀ ▸ le 0 (by decide)
    | 1, _ => exact e₁ ▸ le 1 (by decide)
    | 2, _ => exact e₂ ▸ le 2 (by decide)
    | 3, _ => exact e₃ ▸ le 3 (by decide)
  · exact .inl ⟨e, same.symm⟩

/-- **Four bands of one under one set have a proof**, whatever the salt. -/
theorem bandCircuit_admits_unit (s t : BitVec 64) : ∃ w, bandCircuit.Sat (1#64 :: bandCommit 1#64 1#64 1#64 1#64 s t) w :=
  ⟨_, bandTrace_sat 1#64 1#64 1#64 1#64 1#64 s t (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩

/-- **A band of two is not covered by one set**: against the commitment registered for sizes one, one, two and one, every proof under one posted set has another block of
the same digest. A proof of sizes that are all nothing is one of these. -/
#tooth tooth_underposted_band : ∀ (s t : BitVec 64) (w : Nat → BitVec 64),
    bandCircuit.Sat (1#64 :: bandCommit 1#64 1#64 2#64 1#64 s t) w → BandBreak (fun m => if m = 2 then 2#64 else 1#64) s t w :=
  fun s t w h => (registered_bands_covered (q := fun m => if m = 2 then 2#64 else 1#64) h).resolve_right fun covered =>
    absurd ((bands_covered_iff _ _).2 covered 2 (by decide)) (by decide)

/-- The circuit (`SLBC`), and the order in which its words are computed from the sets, the sizes and the salt (`SLRN`), which `Circuit.runOkFast` accepted. -/
def bandArtifacts : List (String × ByteArray) := StructuredKernels.artifact "bands4" 7 (some bandCircuit)

#guard bandArtifacts.length = 2

#assert_std_axioms bandCircuit_sat bandRows_sat band_digest band_le bandCircuit_sat_sound carryWord_row carryRow_complete carryWord_top topBitRow_complete
  bandTrace_in bandTrace_state bandTrace_carry bandTrace_sat bandCircuit_sat_iff registered_bands_covered bandCircuit_admits_unit tooth_underposted_band

end PanZk.Zkvm.SolanaSquared.PolytopeVault
