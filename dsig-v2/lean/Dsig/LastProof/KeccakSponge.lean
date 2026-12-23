-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.KeccakTable
import Dsig.Emit.Duplex

/-!
# `Dsig.LastProof.KeccakSponge` — the calls of the word duplex in the rows of the last proof's table

The binary proofs' transcript is `Dsig.Emit.Duplex`: a call xors at most 16 words into the state's rate, the pad byte `0x30` after them and
`0x80` into byte 135, and permutes with `Keccak-p[1600, 12]`. `Dsig.LastProof.KeccakTable` has the permutation as 37 rows. Here is the
rest of a call, and which rows are what.

A row's part in the hashing is fixed for a circuit, as its gate is (`HashRow`), in cells of word 31 that the prover does not choose
(`FixedHash`): cells 3 to 6 say that the row is a state after a round, a row of offsets, the first state of a call after another, or the
first state of a first call; cells `8 + l` and `32 + l` say where the call's words end. A call whose first state is row `s`:

    row `s - 2`    words 0 .. 24   the state before (the last state of the call before)      not in a first call
    row `s - 1`    words 0 .. 15   the call's words                                           not in a first call
    row `s`        words 0 .. 24   the first state; in a first call its first `len` words are the call's
    rows `s + 1 .. s + 36`         the twelve rounds; row `s + 36` is the state after, whose first 17 words are what is drawn

So a first call is 37 rows and every later one 38. One function of the cell, `hashDefect`, is the equation that cell must satisfy: (chi)
or (theta) by the row's kind, and in a first state

    S + 2 P B = P + B,   B = [l < len] M + [l = len] [u = 4, 5] + [l = 16] [u = 63]        words 0 .. 16 (the rate)
    S = P                                                                                   words 17 .. 24 (the capacity)

with `S`, `P`, `M` the cells at place `u` of word `l` of rows `s`, `s - 2`, `s - 1`: over the integers `S + 2 P B = P + B` makes `S` the sum
of `P` and `B` modulo two with no carry cell. A first call has `(1 - [l < len]) (S - pad) = 0` in the rate and `S = 0` in the capacity.
Every term is a product of at most four cells.

* `call_eq_xorRate`, `padBlock_bit`, `wordAt_output`: a call is the permutation of the state with its padded block xored in, bit by bit;
  word `i < 17` of a call's output is lane `i` of the state.
* `hashed_of_defects`: a table of digits with the fixed cells whose every cell satisfies `hashDefect` is `Hashed`: for every call of the
  schedule, the 25 words of its last row are `Dsig.Emit.Duplex.call` of the state before on the words the table holds.
* `chain_of_hashed`, `draw_of_hashed`: calls laid one after another are `Duplex.chain` from the zero state, and the word a reachable
  transcript with those calls draws is the word of the table at its place.
* `hash_point`: a cell that fails its equation is hidden by at most `(11 + k) / |S|` of the points of the check that sums `hashDefect`.
* `xorDefect_honest`, `keepDefect_honest`, `padDefect_honest`: on bits the equations of a first state hold.
* `rowDefectR`, `rowDefectR_off`, `row_points_on`: a hashing row's own equation of `K192` is switched off by a fixed cell, and the rows that
  are on are bound as before.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing
open Dsig.Emit
open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB)
open Dsig.Emit.Duplex (Permutation padBlock wordsBytes wordBytes wordsBytes_length absorbWith absorbWith_padBlock
  squeezeWith_keccakP12)

/-! ## A call, bit by bit -/

/-- **A call is one permutation of the state with its padded block xored into the rate.** -/
theorem call_eq_xorRate [H : Permutation] (st : KeccakState) (sigma : List UInt64) (h : sigma.length ≤ 16) :
    Duplex.call st sigma = H.perm (xorRate st fun pos => (padBlock sigma).getD pos 0) := by
  have hlen : (padBlock sigma).length = 136 := by
    simp only [padBlock, List.length_append, wordsBytes_length, List.length_singleton, List.length_replicate, keccakRate]
    omega
  have h1 := absorbWith_padBlock st sigma h
  rw [absorbWith_full_block H.perm (padBlock sigma) st (by omega), List.drop_of_length_le (by omega)] at h1
  exact (congrArg Prod.fst h1).symm

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := rfl

/-- Byte `j` of word `l` of the words' bytes. -/
theorem wordsBytes_getD : ∀ (ws : List UInt64) (l j : Nat), l < ws.length → j < 8 →
    (wordsBytes ws).getD (8 * l + j) 0 = (wordBytes (ws.getD l 0)).getD j 0
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, j, _, hj => by
    show (wordBytes w ++ wordsBytes ws).getD (8 * 0 + j) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [wordBytes_length]; omega), ← List.getD_eq_getElem?_getD,
      Nat.mul_zero, Nat.zero_add]
    rfl
  | w :: ws, l + 1, j, h, hj => by
    show (wordBytes w ++ wordsBytes ws).getD (8 * (l + 1) + j) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [wordBytes_length]; omega), wordBytes_length,
      show 8 * (l + 1) + j - 8 = 8 * l + j by omega, ← List.getD_eq_getElem?_getD,
      wordsBytes_getD ws l j (Nat.lt_of_succ_lt_succ h) hj]
    rfl

/-- Bit `i` of byte `j` of a word is its bit `8 j + i`. -/
theorem wordBytes_bit (w : UInt64) (j i : Nat) (hj : j < 8) (hi : i < 8) :
    ((wordBytes w).getD j 0).toNat.testBit i = w.toBitVec.getLsbD (8 * j + i) := by
  have key : ∀ s : UInt64, s.toNat < 64 → ((w >>> s).toUInt8).toNat.testBit i = w.toNat.testBit (s.toNat + i) := by
    intro s hs
    rw [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, UInt64.toNat_shiftRight,
      Nat.mod_eq_of_lt hs, Nat.testBit_shiftRight]
  match j, hj with
  | 0, _ =>
    show w.toUInt8.toNat.testBit i = w.toNat.testBit (8 * 0 + i)
    rw [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  | 1, _ => exact key 8 (by decide)
  | 2, _ => exact key 16 (by decide)
  | 3, _ => exact key 24 (by decide)
  | 4, _ => exact key 32 (by decide)
  | 5, _ => exact key 40 (by decide)
  | 6, _ => exact key 48 (by decide)
  | 7, _ => exact key 56 (by decide)
  | _ + 8, h => omega

/-- The bytes of a call's padded block: the words', the pad byte, zeros, and `0x80` last. -/
theorem padBlock_getD (sigma : List UInt64) (h : sigma.length ≤ 16) (i : Nat) (hi : i < 136) :
    (padBlock sigma).getD i 0 =
      if i < 8 * sigma.length then (wordsBytes sigma).getD i 0 else if i = 8 * sigma.length then 0x30 else if i = 135 then 0x80
      else 0 := by
  unfold padBlock
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, wordsBytes_length, List.length_singleton,
    List.length_replicate, Duplex.domain, keccakRate]
  have hlen := h
  by_cases h1 : i < 8 * sigma.length
  · have a1 : i < 8 * sigma.length + 1 := by omega
    have a2 : i < 8 * sigma.length + 1 + (136 - 2 - 8 * sigma.length) := by omega
    simp only [h1, a1, a2, ↓reduceIte]
  · by_cases h2 : i = 8 * sigma.length
    · have a1 : i < 8 * sigma.length + 1 := by omega
      have a2 : i < 8 * sigma.length + 1 + (136 - 2 - 8 * sigma.length) := by omega
      have a3 : i - 8 * sigma.length = 0 := by omega
      simp only [h1, eq_true h2, a1, a2, a3, ↓reduceIte]
      rfl
    · by_cases h3 : i = 135
      · have a2 : ¬ i < 8 * sigma.length + 1 + (136 - 2 - 8 * sigma.length) := by omega
        have a3 : i - (8 * sigma.length + 1 + (136 - 2 - 8 * sigma.length)) = 0 := by omega
        simp only [h1, h2, eq_true h3, a2, a3, ↓reduceIte]
        rfl
      · have a1 : ¬ i < 8 * sigma.length + 1 := by omega
        have a2 : i < 8 * sigma.length + 1 + (136 - 2 - 8 * sigma.length) := by omega
        have a3 : i - (8 * sigma.length + 1) < 136 - 2 - 8 * sigma.length := by omega
        simp only [h1, h2, h3, a1, a2, a3, ↓reduceIte, List.getElem?_replicate]
        rfl

/-- Bit `z` of word `l` of a call's padded block: the call's word below its length, then the pad byte's two bits in the word after the
last, and the top bit of word 16. -/
def padBit (sigma : List UInt64) (l z : Nat) : Bool :=
  if l < sigma.length then (sigma.getD l 0).toBitVec.getLsbD z
  else ((decide (l = sigma.length) && (decide (z = 4) || decide (z = 5))) ^^ (decide (l = 16) && decide (z = 63)))

theorem padBlock_bit (sigma : List UInt64) (h : sigma.length ≤ 16) (l z : Nat) (hl : l < 17) (hz : z < 64) :
    ((padBlock sigma).getD (8 * l + z / 8) 0).toNat.testBit (z % 8) = padBit sigma l z := by
  rw [padBlock_getD sigma h _ (by omega)]
  unfold padBit
  by_cases h1 : l < sigma.length
  · rw [ite_eq_left (by omega), ite_eq_left h1, wordsBytes_getD sigma l (z / 8) h1 (by omega),
      wordBytes_bit _ _ _ (by omega) (Nat.mod_lt _ (by decide)), show 8 * (z / 8) + z % 8 = z by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : 8 * l + z / 8 = 8 * sigma.length
    · have hl' : l = sigma.length := by omega
      have hz8 : z < 8 := by omega
      rw [ite_eq_left h2, decide_eq_true hl', Bool.true_and, show z % 8 = z by omega,
        show (decide (l = 16) && decide (z = 63)) = false by simp; omega, Bool.xor_false]
      have h30 : ∀ t, t < 8 → (0x30 : UInt8).toNat.testBit t = (decide (t = 4) || decide (t = 5)) := by decide
      exact h30 z hz8
    · rw [ite_eq_right h2]
      by_cases h3 : 8 * l + z / 8 = 135
      · have hl16 : l = 16 := by omega
        have h80 : ∀ t, t < 8 → (0x80 : UInt8).toNat.testBit t = decide (t = 7) := by decide
        rw [ite_eq_left h3, h80 _ (Nat.mod_lt _ (by decide)), decide_eq_true hl16, Bool.true_and,
          show (decide (z = 4) || decide (z = 5)) = false by simp; omega, Bool.and_false, Bool.false_xor]
        exact decide_eq_decide.mpr (by omega)
      · rw [ite_eq_right h3]
        have e1 : (decide (l = sigma.length) && (decide (z = 4) || decide (z = 5))) = false := by simp; omega
        have e2 : (decide (l = 16) && decide (z = 63)) = false := by simp; omega
        rw [e1, e2]
        exact Nat.zero_testBit _

/-- Bit `z < 64` of bytes read as a little-endian word: bit `z % 8` of byte `z / 8`. -/
theorem foldr_bytes_bit : ∀ (l : List UInt8) (z : Nat), z < 64 →
    (l.foldr (fun (b : UInt8) (acc : UInt64) => (acc <<< 8) ||| b.toUInt64) 0).toNat.testBit z = (l.getD (z / 8) 0).toNat.testBit (z % 8)
  | [], z, _ => by simp
  | b :: l, z, hz => by
    have hb : b.toNat < 2 ^ 8 := b.toNat_lt
    rw [List.foldr_cons, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hz,
      Bool.true_and, Nat.testBit_shiftLeft, UInt8.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl]
    by_cases h8 : z < 8
    · rw [show decide (z ≥ 8) = false by simp; omega, Bool.false_and, Bool.false_or, show z / 8 = 0 by omega,
        show z % 8 = z by omega]
      rfl
    · rw [show decide (z ≥ 8) = true by simp; omega, Bool.true_and, foldr_bytes_bit l (z - 8) (by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))), Bool.or_false,
        show z / 8 = (z - 8) / 8 + 1 by omega, List.getD_cons_succ, show (z - 8) % 8 = z % 8 by omega]

/-- **What is drawn.** Word `i < 17` of a state's output is its lane `i`. -/
theorem wordAt_output (st : KeccakState) (i : Nat) (hi : i < 17) : Duplex.wordAt (Duplex.output st) i = getLaneKs st i := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  show (Duplex.wordAt (Duplex.output st) i).toNat.testBit z = (getLaneKs st i).toBitVec.getLsbD z
  unfold Duplex.wordAt Duplex.output
  rw [foldr_bytes_bit _ z hz, ← squeezeWith_keccakP12, squeezeWith_bytes keccakP12 st keccakRate 0 (Nat.le_refl _),
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_map,
    List.getElem?_range (by unfold keccakRate; omega)]
  show (stateByte st (0 + (8 * i + z / 8))).toNat.testBit (z % 8) = _
  rw [Nat.zero_add, stateByte_testBit st _ _ (Nat.mod_lt _ (by decide))]
  unfold stateBit
  rw [show (8 * (8 * i + z / 8) + z % 8) / 64 = i by omega, show (8 * (8 * i + z / 8) + z % 8) % 64 = z by omega]

section Sponge

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-! ## The rows' kinds -/

/-- What a row is to the hashing: fixed for a circuit, as its gate is. -/
structure HashRow where
  /-- A state after a round: (chi) at every cell of its 25 words, of the state three rows up; its constant word is the round's. -/
  chi : Bool
  /-- The offsets of the state one row up, with their carries: (theta) at every cell of its first five words. -/
  theta : Bool
  /-- The first state of a call after another: the state two rows up with the padded words of the row above xored into its rate. -/
  absorb : Bool
  /-- The first state of a first call: its first `len` words are the call's, the rest of its rate the pad, its capacity zero. -/
  first : Bool
  /-- Words the call takes. -/
  len : Nat
  /-- The row's constant word. -/
  kappa : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A row is of one kind at most, and a call takes at most 16 words. -/
def HashRow.ok (h : HashRow) : Bool :=
  decide (h.chi.toNat + h.theta.toNat + h.absorb.toNat + h.first.toNat ≤ 1) && decide (h.len ≤ 16)

/-- Word `l` is the one after a call's last: the pad byte's. -/
def HashRow.pd (h : HashRow) (l : Nat) : Bool := (h.absorb || h.first) && decide (l = h.len)

/-- Word `l` is one of a call's. -/
def HashRow.ms (h : HashRow) (l : Nat) : Bool := (h.absorb || h.first) && decide (l < h.len)

theorem HashRow.ok_len {h : HashRow} (hok : h.ok = true) : h.len ≤ 16 := by
  simp only [HashRow.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

theorem HashRow.only {h : HashRow} (hok : h.ok = true) :
    (h.chi = true → h.theta = false ∧ h.absorb = false ∧ h.first = false) ∧
    (h.theta = true → h.chi = false ∧ h.absorb = false ∧ h.first = false) ∧
    (h.absorb = true → h.chi = false ∧ h.theta = false ∧ h.first = false) ∧
    (h.first = true → h.chi = false ∧ h.theta = false ∧ h.absorb = false) := by
  obtain ⟨c, t, a, f, len, kap⟩ := h
  simp only [HashRow.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 := hok.1
  cases c <;> cases t <;> cases a <;> cases f <;> simp at h1 ⊢

/-- The fixed cells of `T` are the schedule `Q`: the kinds in cells 3 to 6 of word 31, the end of a call's words in cells `8 + l` and
`32 + l`, the constant in word 27. -/
structure FixedHash (T : Nat → E) (Q : Nat → HashRow) (k : Nat) : Prop where
  chi : ∀ r, r < 2 ^ k → T (cellAt r 31 3) = bitE (Q r).chi
  theta : ∀ r, r < 2 ^ k → T (cellAt r 31 4) = bitE (Q r).theta
  absorb : ∀ r, r < 2 ^ k → T (cellAt r 31 5) = bitE (Q r).absorb
  first : ∀ r, r < 2 ^ k → T (cellAt r 31 6) = bitE (Q r).first
  pd : ∀ r l, r < 2 ^ k → l < 17 → T (cellAt r 31 (8 + l)) = bitE ((Q r).pd l)
  ms : ∀ r l, r < 2 ^ k → l < 16 → T (cellAt r 31 (32 + l)) = bitE ((Q r).ms l)
  kappa : ∀ r u, r < 2 ^ k → u < 64 → T (cellAt r 27 u) = bitE ((Q r).kappa.testBit u)

/-- The constant word of the hashing is the gate's: one wiring serves both. -/
theorem FixedHash.kappa_of_gates {T : Nat → E} {G : Nat → Gate} {Q : Nat → HashRow} {k nch : Nat} (hfix : FixedIs T G k nch)
    (hκ : ∀ r, r < 2 ^ k → (Q r).kappa = (G r).kappa) :
    ∀ r u, r < 2 ^ k → u < 64 → T (cellAt r 27 u) = bitE ((Q r).kappa.testBit u) := fun r u hr hu => by
  rw [hκ r hr]
  exact hfix.kappa r u hr hu

/-! ## The equation of a cell -/

/-- The pad at place `u` of word `l` of the call whose first state is row `r`: the byte `0x30` in the word after the call's last, and the
top bit of word 16. -/
def padE (T : Nat → E) (r l u : Nat) : E :=
  add (if u = 4 ∨ u = 5 then T (cellAt r 31 (8 + l)) else zero) (if l = 16 ∧ u = 63 then one else zero)

/-- Whether word `l` is one of the words of the call whose first state is row `r`. -/
def msE (T : Nat → E) (r l : Nat) : E := if l < 16 then T (cellAt r 31 (32 + l)) else zero

/-- Place `u` of word `l` of the padded block of the call whose first state is row `r`, its words in the row above. -/
def blockE (T : Nat → E) (r l u : Nat) : E := add (mul (msE T r l) (T (cellAt (r - 1) l u))) (padE T r l u)

/-- A word of the rate of a first state: `S + 2 P B = P + B`, its two sides subtracted. -/
def xorDefect (T : Nat → E) (r l u : Nat) : E :=
  sub (add (T (cellAt r l u)) (mul (natToRing 2) (mul (T (cellAt (r - 2) l u)) (blockE T r l u))))
    (add (T (cellAt (r - 2) l u)) (blockE T r l u))

/-- A word of the capacity of a first state: the state before's. -/
def keepDefect (T : Nat → E) (r l u : Nat) : E := sub (T (cellAt r l u)) (T (cellAt (r - 2) l u))

/-- A word of the rate of a first call's first state: past the call's words it is the pad. -/
def padDefect (T : Nat → E) (r l u : Nat) : E := mul (sub one (msE T r l)) (sub (T (cellAt r l u)) (padE T r l u))

/-- The equation of cell `u` of word `b` of row `r`, by the row's kind. -/
def rowDefectH (T : Nat → E) (r b u : Nat) : E :=
  add (add (add
    (mul (T (cellAt r 31 3)) (if b < 25 then chiDefect T (roundAt (r - 3)) b u else zero))
    (mul (T (cellAt r 31 4)) (if b < 5 then thetaDefect T (roundAt (r - 1)) b u else zero)))
    (mul (T (cellAt r 31 5)) (if b < 17 then xorDefect T r b u else if b < 25 then keepDefect T r b u else zero)))
    (mul (T (cellAt r 31 6)) (if b < 17 then padDefect T r b u else if b < 25 then T (cellAt r b u) else zero))

/-- **The hashing's equation of a cell**, as a function of the cell: what the hashing's check sums against `eq(τ, ·)`. -/
def hashDefect (T : Nat → E) (x : Nat) : E := rowDefectH T (x / 2048) (x % 32) (x / 32 % 64)

theorem hashDefect_cell (T : Nat → E) (r b u : Nat) (hb : b < 32) (hu : u < 64) : hashDefect T (cellAt r b u) = rowDefectH T r b u := by
  unfold hashDefect cellAt
  rw [show (b + 32 * u + 2048 * r) / 2048 = r by omega, show (b + 32 * u + 2048 * r) % 32 = b by omega,
    show (b + 32 * u + 2048 * r) / 32 % 64 = u by omega]

/-- A table of digits with the schedule's fixed cells, whose every cell satisfies its equation. -/
structure HashOk (k : Nat) (Q : Nat → HashRow) (T : Nat → E) : Prop where
  cells : Cells T (11 + k)
  fixed : FixedHash T Q k
  ok : ∀ r, r < 2 ^ k → (Q r).ok = true
  holds : ∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero

/-- **The hashing's point.** A cell that fails its equation is hidden by at most `(11 + k) / |S|` of the points `τ`. -/
theorem hash_point (S : List E) (hS : S.Nodup) (T : Nat → E) (k : Nat) (hbad : ∃ x, x < 2 ^ (11 + k) ∧ hashDefect T x ≠ zero) :
    ((tuples S (11 + k)).filter fun τ => decide (mle (hashDefect T) τ = zero)).length * S.length ≤ (11 + k) * S.length ^ (11 + k) :=
  mle_zero_count S hS _ _ hbad

theorem bitE_true : (bitE true : E) = one := rfl
theorem bitE_false : (bitE false : E) = zero := rfl

variable {k : Nat} {Q : Nat → HashRow} {T : Nat → E}

theorem HashOk.row (h : HashOk k Q T) {r b u : Nat} (hr : r < 2 ^ k) (hb : b < 32) (hu : u < 64) :
    add (add (add
      (mul (bitE (Q r).chi) (if b < 25 then chiDefect T (roundAt (r - 3)) b u else zero))
      (mul (bitE (Q r).theta) (if b < 5 then thetaDefect T (roundAt (r - 1)) b u else zero)))
      (mul (bitE (Q r).absorb) (if b < 17 then xorDefect T r b u else if b < 25 then keepDefect T r b u else zero)))
      (mul (bitE (Q r).first) (if b < 17 then padDefect T r b u else if b < 25 then T (cellAt r b u) else zero)) = (zero : E) := by
  have h0 := h.holds _ (cellAt_lt hr hb hu)
  rw [hashDefect_cell T r b u hb hu] at h0
  unfold rowDefectH at h0
  rwa [h.fixed.chi r hr, h.fixed.theta r hr, h.fixed.absorb r hr, h.fixed.first r hr] at h0

theorem HashOk.chi (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (hc : (Q r).chi = true) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    chiDefect T (roundAt (r - 3)) l z = zero := by
  have h0 := h.row hr (show l < 32 by omega) hz
  obtain ⟨ht, ha, hf⟩ := (HashRow.only (h.ok r hr)).1 hc
  rw [hc, ht, ha, hf] at h0
  simp only [bitE_true, bitE_false, one_mul, zero_mul, add_zero] at h0
  rwa [ite_eq_left hl] at h0

theorem HashOk.theta (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (ht : (Q r).theta = true) (x z : Nat) (hx : x < 5) (hz : z < 64) :
    thetaDefect T (roundAt (r - 1)) x z = zero := by
  have h0 := h.row hr (show x < 32 by omega) hz
  obtain ⟨hc, ha, hf⟩ := (HashRow.only (h.ok r hr)).2.1 ht
  rw [hc, ht, ha, hf] at h0
  simp only [bitE_true, bitE_false, one_mul, zero_mul, add_zero, zero_add] at h0
  rwa [ite_eq_left hx] at h0

theorem HashOk.absorb (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (ha : (Q r).absorb = true) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    (if l < 17 then xorDefect T r l z else keepDefect T r l z) = zero := by
  have h0 := h.row hr (show l < 32 by omega) hz
  obtain ⟨hc, ht, hf⟩ := (HashRow.only (h.ok r hr)).2.2.1 ha
  rw [hc, ht, ha, hf] at h0
  simp only [bitE_true, bitE_false, one_mul, zero_mul, add_zero, zero_add] at h0
  rwa [ite_eq_left hl] at h0

theorem HashOk.first (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (hf : (Q r).first = true) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    (if l < 17 then padDefect T r l z else T (cellAt r l z)) = zero := by
  have h0 := h.row hr (show l < 32 by omega) hz
  obtain ⟨hc, ht, ha⟩ := (HashRow.only (h.ok r hr)).2.2.2 hf
  rw [hc, ht, ha, hf] at h0
  simp only [bitE_true, bitE_false, one_mul, zero_mul, add_zero, zero_add] at h0
  rwa [ite_eq_left hl] at h0

/-! ## A first state over the integers -/

/-- The pad as a number: `pd` says the word is the one after the call's last. -/
def padN (pd l u : Nat) : Nat := (if u = 4 ∨ u = 5 then pd else 0) + (if l = 16 ∧ u = 63 then 1 else 0)

/-- A place of the padded block as a number. -/
def blockN (ms m pd l u : Nat) : Nat := ms * m + padN pd l u

theorem natToRing_ite (c : Prop) [Decidable c] (a b : Nat) : (natToRing (if c then a else b) : E) = if c then natToRing a else natToRing b := by
  split <;> rfl

theorem padE_nat (r l u pd : Nat) (hpd : T (cellAt r 31 (8 + l)) = natToRing pd) : padE T r l u = natToRing (padN pd l u) := by
  unfold padE padN
  rw [natToRing_add, natToRing_ite, natToRing_ite, hpd, natToRing_one']
  rfl

theorem blockE_nat (r l u ms m pd : Nat) (hms : msE T r l = natToRing ms) (hm : T (cellAt (r - 1) l u) = natToRing m)
    (hpd : T (cellAt r 31 (8 + l)) = natToRing pd) : blockE T r l u = natToRing (blockN ms m pd l u) := by
  unfold blockE blockN
  rw [natToRing_add, natToRing_mul, hms, hm, padE_nat r l u pd hpd]

theorem padN_le (pd l u : Nat) (h : pd ≤ 1) : padN pd l u ≤ 2 := by
  unfold padN
  split <;> split <;> omega

theorem odd_padN (len l z : Nat) :
    odd (padN (decide (l = len)).toNat l z) =
      ((decide (l = len) && (decide (z = 4) || decide (z = 5))) ^^ (decide (l = 16) && decide (z = 63))) := by
  unfold padN
  rw [odd_add]
  congr 1
  · by_cases h1 : z = 4 ∨ z = 5
    · rw [ite_eq_left h1, odd_toNat, show (decide (z = 4) || decide (z = 5)) = true by simpa using h1, Bool.and_true]
    · rw [ite_eq_right h1, show (decide (z = 4) || decide (z = 5)) = false by simpa using h1, Bool.and_false]
      rfl
  · by_cases h2 : l = 16 ∧ z = 63
    · rw [ite_eq_left h2, decide_eq_true h2.1, decide_eq_true h2.2]
      rfl
    · rw [ite_eq_right h2, show (decide (l = 16) && decide (z = 63)) = false by simpa using h2]
      rfl

/-- The padded block's bit, from the table's digits. -/
theorem odd_blockN (len l z m : Nat) (hlen : len ≤ 16) :
    odd (blockN (decide (l < len)).toNat m (decide (l = len)).toNat l z) =
      if l < len then odd m
      else ((decide (l = len) && (decide (z = 4) || decide (z = 5))) ^^ (decide (l = 16) && decide (z = 63))) := by
  unfold blockN
  rw [odd_add, odd_mul, odd_toNat, odd_padN]
  by_cases h1 : l < len
  · rw [ite_eq_left h1, decide_eq_true h1, Bool.true_and, show decide (l = len) = false by simp; omega,
      show decide (l = 16) = false by simp; omega]
    simp
  · rw [ite_eq_right h1, show decide (l < len) = false by simpa using h1, Bool.false_and, Bool.false_xor]

/-- `S + 2 P B = P + B` over the integers: `S` is `P + B` modulo two. -/
theorem odd_of_xor {s p b : Nat} (h : s + 2 * (p * b) = p + b) : odd s = (odd p ^^ odd b) := by
  have h1 := congrArg odd h
  rwa [odd_add_two_mul, odd_add] at h1

theorem xorDefect_nat (r l u s p b : Nat) (hs : T (cellAt r l u) = natToRing s) (hp : T (cellAt (r - 2) l u) = natToRing p)
    (hb : blockE T r l u = natToRing b) : xorDefect T r l u = sub (natToRing (s + 2 * (p * b))) (natToRing (p + b)) := by
  unfold xorDefect
  rw [hs, hp, hb, natToRing_add s, natToRing_mul 2, natToRing_mul p, natToRing_add p]

/-! ## The states of the rows -/

/-- The state in the 25 words of row `r`. -/
def rowState (T : Nat → E) (r : Nat) : KeccakState := tableState T fun l => 32 * r + l

/-- The first `len` words of row `m`, as the machine's. -/
def callWords (T : Nat → E) (m len : Nat) : List UInt64 := (List.range len).map fun l => wordU T (32 * m + l)

theorem callWords_length (m len : Nat) : (callWords T m len).length = len := by simp [callWords]

theorem callWords_bit (m len l z : Nat) (hl : l < len) (hz : z < 64) :
    ((callWords T m len).getD l 0).toBitVec.getLsbD z = odd (wordDig T (32 * m + l) z) := by
  unfold callWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  exact bit_wordU T _ z hz

theorem stateBit_rowState (r l z : Nat) (hl : l < 25) (hz : z < 64) :
    stateBit (rowState T r) (64 * l + z) = odd (wordDig T (32 * r + l) z) := by
  unfold rowState
  rw [stateBit_tableState T _ _ (by omega)]
  unfold lanesDig
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

theorem HashOk.cell (h : HashOk k Q T) {r l z : Nat} (hr : r < 2 ^ k) (hl : l < 32) (hz : z < 64) :
    T (cellAt r l z) = natToRing (wordDig T (32 * r + l) z) := by
  rw [← wordCell_row r l z hl]
  exact cell_dig h.cells (by omega) hz

theorem wordDig_row (r l z : Nat) (hl : l < 32) : wordDig T (32 * r + l) z = dig (T (cellAt r l z)) := by
  unfold wordDig
  rw [wordCell_row r l z hl]

/-- **The first state of a call after another**: the state two rows up with the padded block of the words one row up xored into its
rate. -/
theorem absorb_state (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) {s len : Nat} (hs : s < 2 ^ k) (h2 : 2 ≤ s) (ha : (Q s).absorb = true) (hlen : (Q s).len = len) :
    rowState T s = xorRate (rowState T (s - 2)) fun pos => (padBlock (callWords T (s - 1) len)).getD pos 0 := by
  have hlen16 : len ≤ 16 := hlen ▸ HashRow.ok_len (h.ok s hs)
  apply state_ext
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [← show 64 * (n / 64) + n % 64 = n by omega]
  generalize n / 64 = l at hl
  generalize n % 64 = z at hz
  rw [stateBit_rowState s l z hl hz, stateBit_xorRate _ _ l z hl hz, stateBit_rowState (s - 2) l z hl hz]
  have h0 := h.absorb hs ha l z hl hz
  by_cases h17 : l < 17
  · rw [ite_eq_left h17, padBlock_bit _ (by rw [callWords_length]; exact hlen16) l z h17 hz]
    rw [ite_eq_left h17] at h0
    have hms : msE T s l = natToRing (decide (l < len)).toNat := by
      unfold msE
      by_cases h16 : l < 16
      · rw [ite_eq_left h16, h.fixed.ms s l hs h16, bitE_nat]
        unfold HashRow.ms
        rw [ha, hlen, Bool.true_or, Bool.true_and]
      · rw [ite_eq_right h16, show decide (l < len) = false by simp; omega]
        rfl
    have hpd : T (cellAt s 31 (8 + l)) = natToRing (decide (l = len)).toNat := by
      rw [h.fixed.pd s l hs h17, bitE_nat]
      unfold HashRow.pd
      rw [ha, hlen, Bool.true_or, Bool.true_and]
    rw [xorDefect_nat s l z _ _ _ (h.cell hs (by omega) hz) (h.cell (by omega) (by omega) hz)
      (blockE_nat s l z _ _ _ hms (h.cell (by omega) (by omega) hz) hpd)] at h0
    have b1 := wordDig_le T (32 * s + l) z
    have b2 := wordDig_le T (32 * (s - 2) + l) z
    have b3 := wordDig_le T (32 * (s - 1) + l) z
    have b4 := padN_le (decide (l = len)).toNat l z (Bool.toNat_le _)
    have b5 : blockN (decide (l < len)).toNat (wordDig T (32 * (s - 1) + l) z) (decide (l = len)).toNat l z ≤ 6 := by
      unfold blockN
      have := Bool.toNat_le (decide (l < len))
      have := Nat.mul_le_mul this b3
      omega
    have b6 := Nat.mul_le_mul b2 b5
    have hnat := hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h0)
    rw [odd_of_xor hnat, odd_blockN len l z _ hlen16]
    unfold padBit
    rw [callWords_length]
    by_cases h1 : l < len
    · rw [ite_eq_left h1, ite_eq_left h1, callWords_bit (s - 1) len l z h1 hz]
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [ite_eq_right h17]
    rw [ite_eq_right h17] at h0
    rw [wordDig_row s l z (by omega), wordDig_row (s - 2) l z (by omega), LawfulCommRing.eq_of_sub_eq_zero h0]

/-- **The first state of a first call**: the padded block of its own first `len` words, from the zero state. -/
theorem first_state (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) {s len : Nat} (hs : s < 2 ^ k) (hf : (Q s).first = true) (hlen : (Q s).len = len) :
    rowState T s = xorRate {} fun pos => (padBlock (callWords T s len)).getD pos 0 := by
  have hlen16 : len ≤ 16 := hlen ▸ HashRow.ok_len (h.ok s hs)
  apply state_ext
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [← show 64 * (n / 64) + n % 64 = n by omega]
  generalize n / 64 = l at hl
  generalize n % 64 = z at hz
  rw [stateBit_rowState s l z hl hz, stateBit_xorRate _ _ l z hl hz, stateBit_empty]
  have h0 := h.first hs hf l z hl hz
  by_cases h17 : l < 17
  · rw [ite_eq_left h17, Bool.false_xor, padBlock_bit _ (by rw [callWords_length]; exact hlen16) l z h17 hz]
    rw [ite_eq_left h17] at h0
    unfold padBit
    rw [callWords_length]
    by_cases h1 : l < len
    · rw [ite_eq_left h1, callWords_bit s len l z h1 hz]
    · rw [ite_eq_right h1]
      have hms : msE T s l = zero := by
        unfold msE
        by_cases h16 : l < 16
        · rw [ite_eq_left h16, h.fixed.ms s l hs h16]
          unfold HashRow.ms
          rw [hlen, show decide (l < len) = false by simpa using h1, Bool.and_false]
          rfl
        · rw [ite_eq_right h16]
      have hpd : T (cellAt s 31 (8 + l)) = natToRing (decide (l = len)).toNat := by
        rw [h.fixed.pd s l hs h17, bitE_nat]
        unfold HashRow.pd
        rw [hf, hlen, Bool.or_true, Bool.true_and]
      unfold padDefect at h0
      rw [hms, sub_one_zero, one_mul, padE_nat s l z _ hpd, h.cell hs (by omega) hz] at h0
      have b1 := wordDig_le T (32 * s + l) z
      have b4 := padN_le (decide (l = len)).toNat l z (Bool.toNat_le _)
      rw [hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h0), odd_padN]
  · rw [ite_eq_right h17]
    rw [ite_eq_right h17] at h0
    rw [wordDig_row s l z (by omega), h0]
    show odd (dig (zero : E)) = false
    unfold dig
    rw [ite_eq_left rfl]
    rfl

/-! ## A call -/

/-- Rows `s .. s + 36` are a call of `len` words whose first state is row `s`: a first call, or one after the call whose last state is
row `s - 2`, its words in row `s - 1`. -/
structure IsCall (Q : Nat → HashRow) (s len : Nat) (fc : Bool) : Prop where
  first : (Q s).first = fc
  absorb : (Q s).absorb = !fc
  len : (Q s).len = len
  theta : ∀ j, j < 12 → (Q (s + 3 * j + 1)).theta = true
  chi : ∀ j, j < 12 → (Q (s + 3 * j + 3)).chi = true
  kappa : ∀ j, j < 12 → (Q (s + 3 * j + 3)).kappa = (rc12.getD j 0).toNat
  room : fc = false → 2 ≤ s

/-- The twelve rounds of a call's rows: its last state is `keccakP12` of its first. -/
theorem perm_rows (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) {s len : Nat} {fc : Bool} (hc : IsCall Q s len fc) (hs : s + 36 < 2 ^ k) :
    rowState T (s + 36) = keccakP12 (rowState T s) := by
  refine perm_words p hp hinj k T h.cells (permAt s) (fun j hj => ?_) (fun j z hj hz => ?_) (fun j x z hj hx hz => ?_)
    (fun j l z hj hl hz => ?_)
  · rw [permAt_round]
    exact roundAt_fits _ k (by omega)
  · show T (wordCell (32 * (s + 3 * j + 3) + 27) z) = _
    rw [wordCell_row _ _ _ (by omega), h.fixed.kappa _ z (by omega) hz, hc.kappa j hj]
  · rw [permAt_round]
    have h0 := h.theta (r := s + 3 * j + 1) (by omega) (hc.theta j hj) x z hx hz
    rwa [Nat.add_sub_cancel] at h0
  · rw [permAt_round]
    have h0 := h.chi (r := s + 3 * j + 3) (by omega) (hc.chi j hj) l z hl hz
    rwa [Nat.add_sub_cancel] at h0

/-- **What the hashing's rows say.** For every call of the schedule, the 25 words of its last row are `Dsig.Emit.Duplex.call` on the words
the table holds: of the zero state for a first call, and of the state two rows above its first state otherwise. -/
def Hashed (k : Nat) (Q : Nat → HashRow) (T : Nat → E) : Prop :=
  (∀ s len, IsCall Q s len true → s + 36 < 2 ^ k → rowState T (s + 36) = Duplex.call {} (callWords T s len)) ∧
  ∀ s len, IsCall Q s len false → s + 36 < 2 ^ k →
    rowState T (s + 36) = Duplex.call (rowState T (s - 2)) (callWords T (s - 1) len)

/-- **A table that satisfies the hashing's equations is hashed.** -/
theorem hashed_of_defects (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) : Hashed k Q T := by
  refine ⟨fun s len hc hs => ?_, fun s len hc hs => ?_⟩
  · have hl16 : len ≤ 16 := hc.len ▸ HashRow.ok_len (h.ok s (by omega))
    rw [perm_rows p hp hinj h hc hs, first_state p hp hinj h (by omega) hc.first hc.len,
      call_eq_xorRate _ _ (by rw [callWords_length]; exact hl16)]
    rfl
  · have hl16 : len ≤ 16 := hc.len ▸ HashRow.ok_len (h.ok s (by omega))
    rw [perm_rows p hp hinj h hc hs, absorb_state p hp hinj h (by omega) (hc.room rfl) hc.absorb hc.len,
      call_eq_xorRate _ _ (by rw [callWords_length]; exact hl16)]
    rfl

/-! ## A transcript -/

/-- The words of call `i` of the transcript whose first call's first state is row `s0`: in that row for the first call, and in the row
before its first state, row `s0 + 38 i`, for a later one. -/
def chainCall (T : Nat → E) (s0 : Nat) (lens : List Nat) (i : Nat) : List UInt64 :=
  callWords T (if i = 0 then s0 else s0 + 38 * i - 1) (lens.getD i 0)

/-- The first `n` calls of the transcript, by the words the table holds. -/
def chainWords (T : Nat → E) (s0 : Nat) (lens : List Nat) (n : Nat) : List (List UInt64) := (List.range n).map (chainCall T s0 lens)

/-- The schedule has the transcript's calls one after another: a first call of 37 rows, then 38 rows a call. -/
def IsChain (Q : Nat → HashRow) (s0 : Nat) (lens : List Nat) : Prop :=
  ∀ i, i < lens.length → IsCall Q (s0 + 38 * i) (lens.getD i 0) (decide (i = 0))

/-- **A transcript in the table.** After its first `n + 1` calls the state in the last row of call `n` is `Duplex.chain` of the words the
table holds, from the zero state: the state of `Dsig.Emit.Duplex` after those calls. -/
theorem chain_of_hashed (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (hc : IsChain Q s0 lens) :
    ∀ n, n < lens.length → s0 + 38 * n + 36 < 2 ^ k →
      rowState T (s0 + 38 * n + 36) = Duplex.chain (chainWords T s0 lens (n + 1)) {}
  | 0, hn, hfit => by
    have h0 := hc 0 hn
    rw [show s0 + 38 * 0 = s0 from rfl] at h0 hfit ⊢
    rw [hH.1 s0 _ h0 hfit]
    rfl
  | n + 1, hn, hfit => by
    have h1 := hc (n + 1) hn
    rw [show decide (n + 1 = 0) = false by simp] at h1
    have ih := chain_of_hashed hH s0 lens hc n (by omega) (by omega)
    rw [hH.2 _ _ h1 hfit, show s0 + 38 * (n + 1) - 2 = s0 + 38 * n + 36 by omega, ih]
    show _ = Duplex.chain ((List.range (n + 1 + 1)).map (chainCall T s0 lens)) {}
    rw [List.range_succ (n := n + 1), List.map_append, List.map_cons, List.map_nil, Duplex.chain_append]
    rfl

/-- **What is drawn is in the table.** A transcript of `Dsig.Emit.Duplex` reached by a schedule of absorbs and draws, whose calls up to
the one its next draw reads are the first `n + 1` of the table's: the word it draws is the word of the last row of call `n` at the place
the transcript reads, one of that row's first 17. -/
theorem draw_of_hashed (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (hc : IsChain Q s0 lens) (n : Nat) (hn : n < lens.length)
    (hfit : s0 + 38 * n + 36 < 2 ^ k) {d : Duplex.Duplex} (hd : Duplex.Reachable d)
    (hcalls : (Duplex.drawCall d).calls = chainWords T s0 lens (n + 1)) :
    (Duplex.draw d).1 = wordU T (32 * (s0 + 38 * n + 36) + (Duplex.drawCall d).pos) ∧ (Duplex.drawCall d).pos < 17 := by
  obtain ⟨hinv, _, hpos⟩ := Duplex.inv_drawCall (Duplex.reachable_inv hd).1 (Duplex.reachable_inv hd).2
  have hpos' : (Duplex.drawCall d).pos < 17 := hpos
  refine ⟨?_, hpos'⟩
  have hst : (Duplex.drawCall d).st = rowState T (s0 + 38 * n + 36) := by
    rw [hinv.st_eq, hcalls]
    exact (chain_of_hashed hH s0 lens hc n hn hfit).symm
  have hw : (Duplex.draw d).1 = Duplex.wordAt (Duplex.output (Duplex.drawCall d).st) (Duplex.drawCall d).pos := rfl
  rw [hw, hst, wordAt_output _ _ hpos']
  exact getLaneKs_stateOfLanes (fun l => wordU T (32 * (s0 + 38 * n + 36) + l)) _ (by omega)

/-! ## The equations of a first state on bits -/

/-- On bits, with the bit of the state before, the block's and their sum modulo two in place, the rate's equation holds. -/
theorem xorDefect_honest (r l u p b : Nat) (hp : p ≤ 1) (hb : b ≤ 1) (hprev : T (cellAt (r - 2) l u) = natToRing p)
    (hblk : blockE T r l u = natToRing b) (hs : T (cellAt r l u) = natToRing ((p + b) % 2)) : xorDefect T r l u = zero := by
  rw [xorDefect_nat r l u _ p b hs hprev hblk]
  have e : (p + b) % 2 + 2 * (p * b) = p + b := by
    have hp' : p = 0 ∨ p = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hp' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rfl
  rw [e]
  exact sub_self _

/-- A copied cell satisfies the capacity's equation. -/
theorem keepDefect_honest (r l u : Nat) (hs : T (cellAt r l u) = T (cellAt (r - 2) l u)) : keepDefect T r l u = zero := by
  unfold keepDefect
  rw [hs]
  exact sub_self _

/-- A cell that is the pad satisfies a first call's equation, whatever the word. -/
theorem padDefect_honest (r l u : Nat) (hs : T (cellAt r l u) = padE T r l u) : padDefect T r l u = zero := by
  unfold padDefect
  rw [hs, sub_self, mul_zero]

/-! ## Rows whose own product is off

A hashing row holds states, offsets and carries in the words where a row of `Dsig.LastProof.Wired` holds its quotients and carries, so
its own equation of `K192` cannot hold. Cell 7 of word 31, fixed, switches it off: the rows' check sums `(1 - raw) · rowDefectW`. -/

/-- A row's equation of `K192` at `β`, off where the row's fixed cell 7 of word 31 is one. -/
def rowDefectR (T : Nat → E) (G : Nat → Gate) (β : E) (r : Nat) : E := mul (sub one (T (cellAt r 31 7))) (rowDefectW T G β r)

/-- A row that is switched off satisfies the rows' equation whatever its words hold. -/
theorem rowDefectR_off (G : Nat → Gate) (β : E) {r : Nat} (hraw : T (cellAt r 31 7) = one) : rowDefectR T G β r = zero := by
  unfold rowDefectR
  rw [hraw, sub_self, zero_mul]

/-- **A row that is on.** Where a row that is not switched off does not hold in `K192`, its equation holds at no more than 383 points
`β`: what `Dsig.LastProof.beta_pointsW` says of every row, of the rows that are on. -/
theorem row_points_on (p : Nat) (hp : 5400 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (nch : Nat) (G : Nat → Gate) (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true) (hT : Cells T (11 + k)) (hfix : FixedIs T G k nch)
    {r : Nat} (hr : r < 2 ^ k) (hraw : T (cellAt r 31 7) = zero) (hne : ¬ RowHolds (memWord T) (G r) r) (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide (rowDefectR T G β r = zero)).length ≤ 383 := by
  refine Nat.le_trans (length_filter_mono S _ _ fun β _ hβ => ?_)
    (row_pointsK p hp hinj (rowW_ok T (G r) r) (fun h => hne (rowHolds_of_value hfix hG hr h)) S hS)
  have h := of_decide_eq_true hβ
  unfold rowDefectR at h
  rw [hraw, sub_one_zero, one_mul, rowDefectW_kron hT hfix hG β hr] at h
  exact decide_eq_true (LawfulCommRing.eq_of_sub_eq_zero h)

end Sponge

#assert_std_axioms call_eq_xorRate padBlock_bit wordAt_output hash_point absorb_state first_state perm_rows hashed_of_defects
  chain_of_hashed draw_of_hashed xorDefect_honest keepDefect_honest padDefect_honest rowDefectR_off row_points_on

end Dsig.LastProof
