-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.KeccakTable
import Dsig.Emit.Duplex

/-!
# `Dsig.LastProof.KeccakSponge` — sponge calls of `Keccak-p[1600, 12]` in the rows of the last proof's table

The binary proofs hash with `Keccak-p[1600, 12]` at rate 136: the transcript is the word duplex of `Dsig.Emit.Duplex` (a call xors at
most 16 words into the rate, the pad byte `0x30` after them and `0x80` into byte 135, and permutes), and the trees are `TurboSHAKE256`
of 17-word blocks with the domain bytes `0x1A` and `0x1B`. `Dsig.LastProof.KeccakTable` has the permutation as 26 rows. Here is the
rest of a call, and which rows are what.

A **call** xors one block of at most 17 words into the rate and permutes. Its block is the last of its message (`fin`) or not: the last
block has at most 16 words, the call's domain byte in the word after them and bit 63 of word 16 set; a block that is not the last has
its words and nothing else. A row's part in the hashing is fixed for a circuit, as its gate is (`HashRow`), in cells the prover does not
choose (`FixedHash`):

    word 31   cells 3, 4, 5, 6    the row's kind (`HashKind`): `theta0`, `sigma0`, `absorb`, `first`
              cells 26, 27, 28    `theta`, `sigma`, `out`
              cell 25             `fin`
              cells 8 + l         `pd l`: word `l` is the one after the call's last, in a last block        (l < 17)
              cells 32 + l        `ms l`: word `l` is one of the call's                                     (l < 17)
    word 27   cells 0 .. 7        the call's domain byte, in its first state's row (the word is `kappa`: a round's constant in a
                                  `theta` row and in the `out` row)

A call whose first state is row `s`:

    row `s - 2`    words 0 .. 24   the state before (the last state of the call before)      not in a first call
    row `s - 1`    words 0 .. 16   the call's words                                           not in a first call
    row `s`        words 0 .. 24   the first state (`absorb`, or `first` in a first call: its first `len` words are the call's)
    row `s + 1`                    `theta0`;  row `s + 2`  `sigma0`
    rows `s + 2 j + 1`, `s + 2 j + 2`   `theta`, `sigma`                                      j = 1 .. 11
    row `s + 25`                   `out`: the state after, whose first 17 words are what is drawn

So a first call is 26 rows and every later one 27. A cell has one equation by its row's kind, `hashDefect` (`kindDefect`: those of
`Dsig.LastProof.KeccakTable` for the rounds), and some a second, `hashBit` (`kindBit`: the cell is a bit, for a column's parity and for
every cell of a first state); the check sums `hashDefectL`, the two combined by a coin. In a first state

    S + 2 P B = P + B,   B = ms_l M + [u < 8] pd_l κ_u + [l = 16] [u = 63] fin              words 0 .. 16 (the rate)
    S = P                                                                                   words 17 .. 24 (the capacity)

with `S`, `P`, `M` the cells at place `u` of word `l` of rows `s`, `s - 2`, `s - 1` and `κ_u` cell `u` of word 27 of row `s`: over the
integers `S + 2 P B = P + B` makes `S` the sum of `P` and `B` modulo two with no carry cell. A first call has `(1 - ms_l) (S - pad) = 0` in
the rate and `S = 0` in the capacity.

* `callBlock_bit`, `wordAt_output`, `call_eq_xorRate`: a call's block bit by bit; word `i < 17` of a state's output is its lane `i`; a
  call of the duplex is the permutation of the state with its padded block xored in.
* `hashed_of_defects`: a table of digits with the fixed cells whose every cell satisfies its equations is `Hashed`: for every call of the
  schedule, the 25 words of its last row are `keccakP12` of the state before with the call's block (`callBlock`) xored into the rate.
* `call_of_hashed`, `chain_of_hashed`, `draw_of_hashed`: a last block with the domain byte `0x30` is `Dsig.Emit.Duplex.call`; such calls
  laid one after another are `Duplex.chain` from the zero state, and the word a reachable transcript with those calls draws is the word
  of the table at its place.
* `sponge_state`, `sponge_of_hashed`, `sponge_digest`: calls laid one after another, all of 17 words but the last, are a sponge: the
  last row's first 17 words are the first 136 bytes of `TurboSHAKE256` of the bytes of all the calls' words with the last call's
  domain byte, and its first `m` words the `8 m`-byte digest.
* `lambda_points`: a cell with a false equation satisfies the combination of its two for at most one value of the coin.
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
  squeezeWith_keccakP12 spongeWith spongeWith_keccakP12)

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

/-- Byte `pos` of a call's block: the bytes of its words and, when the block is the last of its message, the domain byte after them, zeros,
and `0x80` at byte 135. -/
def callBlock (ws : List UInt64) (fin : Bool) (dom : UInt8) (pos : Nat) : UInt8 :=
  if fin then padBlockByte (wordsBytes ws) dom 0 pos else (wordsBytes ws).getD pos 0

/-- Bit `z` of word `l` of a call's block: the call's word below its length; in a last block the domain byte in the word after the last,
and the top bit of word 16. -/
def blockBit (ws : List UInt64) (fin : Bool) (dom : UInt8) (l z : Nat) : Bool :=
  if l < ws.length then (ws.getD l 0).toBitVec.getLsbD z
  else ((fin && decide (l = ws.length) && dom.toNat.testBit z) ^^ (fin && decide (l = 16) && decide (z = 63)))

theorem uint8_testBit_ge (b : UInt8) (z : Nat) (hz : 8 ≤ z) : b.toNat.testBit z = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hz))

theorem callBlock_bit (ws : List UInt64) (fin : Bool) (dom : UInt8) (hfin : fin = true → ws.length ≤ 16)
    (l z : Nat) (hl : l < 17) (hz : z < 64) :
    ((callBlock ws fin dom (8 * l + z / 8)).toNat.testBit (z % 8)) = blockBit ws fin dom l z := by
  unfold callBlock blockBit
  by_cases h1 : l < ws.length
  · have hb : ((wordsBytes ws).getD (8 * l + z / 8) 0).toNat.testBit (z % 8) = (ws.getD l 0).toBitVec.getLsbD z := by
      rw [wordsBytes_getD ws l (z / 8) h1 (by omega), wordBytes_bit _ _ _ (by omega) (Nat.mod_lt _ (by decide)),
        show 8 * (z / 8) + z % 8 = z by omega]
    rw [ite_eq_left h1]
    cases fin
    · exact hb
    · show (padBlockByte (wordsBytes ws) dom 0 (8 * l + z / 8)).toNat.testBit (z % 8) = _
      unfold padBlockByte
      rw [Nat.mul_zero, Nat.zero_add, ite_eq_left (by rw [wordsBytes_length]; omega)]
      exact hb
  · rw [ite_eq_right h1]
    cases fin
    · show ((wordsBytes ws).getD (8 * l + z / 8) 0).toNat.testBit (z % 8) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordsBytes_length]; omega)]
      exact Nat.zero_testBit _
    · have hlen16 := hfin rfl
      show (padBlockByte (wordsBytes ws) dom 0 (8 * l + z / 8)).toNat.testBit (z % 8) = _
      unfold padBlockByte
      rw [Nat.mul_zero, Nat.zero_add, ite_eq_right (by rw [wordsBytes_length]; omega), wordsBytes_length, UInt8.toNat_xor,
        Nat.testBit_xor, Bool.true_and, Bool.true_and]
      have h80 : ∀ t, t < 8 → (0x80 : UInt8).toNat.testBit t = decide (t = 7) := by decide
      congr 1
      · by_cases h2 : 8 * l + z / 8 = 8 * ws.length
        · rw [show (8 * l + z / 8 == 8 * ws.length) = true from beq_iff_eq.mpr h2, ite_eq_left rfl,
            decide_eq_true (show l = ws.length by omega), Bool.true_and, show z % 8 = z by omega]
        · rw [show (8 * l + z / 8 == 8 * ws.length) = false from beq_eq_false_iff_ne.mpr h2, ite_eq_right (by decide)]
          by_cases h3 : l = ws.length
          · rw [decide_eq_true h3, Bool.true_and, uint8_testBit_ge dom z (by omega)]
            exact Nat.zero_testBit _
          · rw [decide_eq_false h3, Bool.false_and]
            exact Nat.zero_testBit _
      · by_cases h3 : 8 * l + z / 8 = 135
        · rw [show (8 * l + z / 8 == 135) = true from beq_iff_eq.mpr h3, ite_eq_left rfl, h80 _ (Nat.mod_lt _ (by decide)),
            decide_eq_true (show l = 16 by omega), Bool.true_and]
          exact decide_eq_decide.mpr (by omega)
        · rw [show (8 * l + z / 8 == 135) = false from beq_eq_false_iff_ne.mpr h3, ite_eq_right (by decide),
            show (decide (l = 16) && decide (z = 63)) = false by simp; omega]
          exact Nat.zero_testBit _

/-- A block xored into the rate is read at its 136 bytes. -/
theorem xorRate_congr (st : KeccakState) {f g : Nat → UInt8} (h : ∀ pos, pos < 136 → f pos = g pos) : xorRate st f = xorRate st g := by
  apply state_ext
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [← show 64 * (n / 64) + n % 64 = n by omega]
  generalize n / 64 = l at hl
  generalize n % 64 = z at hz
  rw [stateBit_xorRate _ _ l z hl hz, stateBit_xorRate _ _ l z hl hz]
  by_cases h17 : l < 17
  · rw [ite_eq_left h17, ite_eq_left h17, h _ (by omega)]
  · rw [ite_eq_right h17, ite_eq_right h17]

/-- A last block with the transcript's domain byte is the duplex's padded block. -/
theorem callBlock_duplex (sigma : List UInt64) (h : sigma.length ≤ 16) (pos : Nat) (hpos : pos < 136) :
    callBlock sigma true Duplex.domain pos = (padBlock sigma).getD pos 0 := by
  rw [padBlock_getD sigma h pos hpos]
  show padBlockByte (wordsBytes sigma) Duplex.domain 0 pos = _
  unfold padBlockByte
  rw [Nat.mul_zero, Nat.zero_add, wordsBytes_length]
  by_cases h1 : pos < 8 * sigma.length
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : pos = 8 * sigma.length
    · rw [ite_eq_left h2, show (pos == 8 * sigma.length) = true from beq_iff_eq.mpr h2, ite_eq_left rfl,
        show (pos == 135) = false from beq_eq_false_iff_ne.mpr (by omega), ite_eq_right (by decide)]
      rfl
    · rw [ite_eq_right h2, show (pos == 8 * sigma.length) = false from beq_eq_false_iff_ne.mpr h2, ite_eq_right (by decide)]
      by_cases h3 : pos = 135
      · rw [ite_eq_left h3, show (pos == 135) = true from beq_iff_eq.mpr h3, ite_eq_left rfl]
        rfl
      · rw [ite_eq_right h3, show (pos == 135) = false from beq_eq_false_iff_ne.mpr h3, ite_eq_right (by decide)]
        rfl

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

/-- What a row is to the hashing. -/
inductive HashKind where
  /-- No hashing row. -/
  | none
  /-- The parities, offsets and carries of the first round: (columns) of the first state one row up, and (theta). -/
  | theta0
  /-- The state after theta of the first round: (sigma) of the first state two rows up. -/
  | sigma0
  /-- The first state of a call after another: the state two rows up with the block of the words of the row above xored into its rate. -/
  | absorb
  /-- The first state of a first call: its first `len` words are the call's, the rest of its rate the pad, its capacity zero. -/
  | first
  /-- The parities, offsets and carries of a later round, with lane 0 of its input: (columns), (theta), (iota). -/
  | theta
  /-- The state after theta of a later round: (sigma). -/
  | sigma
  /-- The state after the twelfth round: (out). -/
  | out
  deriving DecidableEq, Repr, Inhabited

/-- The fixed cell of word 31 that says a row is of the kind. -/
def HashKind.cell : HashKind → Nat
  | .none => 0
  | .theta0 => 3
  | .sigma0 => 4
  | .absorb => 5
  | .first => 6
  | .theta => 26
  | .sigma => 27
  | .out => 28

/-- What a row is to the hashing: fixed for a circuit, as its gate is. -/
structure HashRow where
  kind : HashKind
  /-- The call's block is the last of its message: the domain byte goes into the word after the call's last, and bit 63 into word 16. -/
  fin : Bool
  /-- Words the call takes. -/
  len : Nat
  /-- The row's constant word: the constant of the round before in a `theta` row and the last constant in an `out` row; the call's
  domain byte in a first state. -/
  kappa : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The row is a call's first state. -/
def HashRow.isFirst (h : HashRow) : Bool := decide (h.kind = .absorb) || decide (h.kind = .first)

/-- A call takes at most 17 words, and at most 16 in the last block of its message. -/
def HashRow.ok (h : HashRow) : Bool := decide (h.len ≤ 17) && (!h.fin || decide (h.len ≤ 16))

/-- Word `l` is the one after a call's last, in a last block: the domain byte's. -/
def HashRow.pd (h : HashRow) (l : Nat) : Bool := h.isFirst && h.fin && decide (l = h.len)

/-- Word `l` is one of a call's. -/
def HashRow.ms (h : HashRow) (l : Nat) : Bool := h.isFirst && decide (l < h.len)

/-- The domain byte of the call whose first state the row is: the low byte of its constant word. -/
def HashRow.dom (h : HashRow) : UInt8 := UInt8.ofNat h.kappa

theorem HashRow.dom_bit (h : HashRow) (z : Nat) : h.dom.toNat.testBit z = (decide (z < 8) && h.kappa.testBit z) := by
  unfold HashRow.dom
  rw [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow]

theorem HashRow.ok_len {h : HashRow} (hok : h.ok = true) : h.len ≤ 17 ∧ (h.fin = true → h.len ≤ 16) := by
  simp only [HashRow.ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  refine ⟨hok.1, fun hf => ?_⟩
  rcases hok.2 with h0 | h0
  · rw [hf] at h0
    cases h0
  · exact h0

/-- The fixed cells of `T` are the schedule `Q`: the kind in cells 3 to 6 and 26 to 28 of word 31, the last-block flag in cell 25, the
end of a call's words in cells `8 + l` and `32 + l`, the constant in word 27. -/
structure FixedHash (T : Nat → E) (Q : Nat → HashRow) (k : Nat) : Prop where
  kind : ∀ r κ, r < 2 ^ k → κ ≠ HashKind.none → T (cellAt r 31 κ.cell) = bitE (decide ((Q r).kind = κ))
  fin : ∀ r, r < 2 ^ k → T (cellAt r 31 25) = bitE (Q r).fin
  pd : ∀ r l, r < 2 ^ k → l < 17 → T (cellAt r 31 (8 + l)) = bitE ((Q r).pd l)
  ms : ∀ r l, r < 2 ^ k → l < 17 → T (cellAt r 31 (32 + l)) = bitE ((Q r).ms l)
  /-- On the rows that hash: a row that does not is a gate's, whose constant word is its own. -/
  kappa : ∀ r u, r < 2 ^ k → (Q r).kind ≠ HashKind.none → u < 64 → T (cellAt r 27 u) = bitE ((Q r).kappa.testBit u)

/-- The constant word of the hashing is the gate's: one wiring serves both. -/
theorem FixedHash.kappa_of_gates {T : Nat → E} {G : Nat → Gate} {Q : Nat → HashRow} {k nch : Nat} (hfix : FixedIs T G k nch)
    (hκ : ∀ r, r < 2 ^ k → (Q r).kappa = (G r).kappa) :
    ∀ r u, r < 2 ^ k → (Q r).kind ≠ HashKind.none → u < 64 → T (cellAt r 27 u) = bitE ((Q r).kappa.testBit u) := fun r u hr _ hu => by
  rw [hκ r hr]
  exact hfix.kappa r u hr hu

/-! ## The equation of a cell -/

/-- The pad at place `u` of word `l` of the call whose first state is row `r`: in a last block, the domain byte (cells 0 to 7 of the
row's word 27) in the word after the call's last, and the top bit of word 16. -/
def padE (T : Nat → E) (r l u : Nat) : E :=
  add (if u < 8 then mul (T (cellAt r 31 (8 + l))) (T (cellAt r 27 u)) else zero) (if l = 16 ∧ u = 63 then T (cellAt r 31 25) else zero)

/-- Whether word `l` is one of the words of the call whose first state is row `r`. -/
def msE (T : Nat → E) (r l : Nat) : E := T (cellAt r 31 (32 + l))

/-- Place `u` of word `l` of the block of the call whose first state is row `r`, its words in the row above. -/
def blockE (T : Nat → E) (r l u : Nat) : E := add (mul (msE T r l) (T (cellAt (r - 1) l u))) (padE T r l u)

/-- A word of the rate of a first state: `S + 2 P B = P + B`, its two sides subtracted. -/
def xorDefect (T : Nat → E) (r l u : Nat) : E :=
  sub (add (T (cellAt r l u)) (mul (natToRing 2) (mul (T (cellAt (r - 2) l u)) (blockE T r l u))))
    (add (T (cellAt (r - 2) l u)) (blockE T r l u))

/-- A word of the capacity of a first state: the state before's. -/
def keepDefect (T : Nat → E) (r l u : Nat) : E := sub (T (cellAt r l u)) (T (cellAt (r - 2) l u))

/-- A word of the rate of a first call's first state: past the call's words it is the pad. -/
def padDefect (T : Nat → E) (r l u : Nat) : E := mul (sub one (msE T r l)) (sub (T (cellAt r l u)) (padE T r l u))

/-- The equation of cell `u` of word `b` of a row of a kind. -/
def kindDefect (T : Nat → E) : HashKind → Nat → Nat → Nat → E
  | .none, _, _, _ => zero
  | .theta0, r, b, u => if b < 5 then col0Defect T r b u else if b < 10 then thetaDefect T r b u else zero
  | .sigma0, r, b, u => if b < 25 then sigma0Defect T r b u else zero
  | .absorb, r, b, u => if b < 17 then xorDefect T r b u else if b < 25 then keepDefect T r b u else zero
  | .first, r, b, u => if b < 17 then padDefect T r b u else if b < 25 then T (cellAt r b u) else zero
  | .theta, r, b, u => if b < 5 then colDefect T r b u else if b < 10 then thetaDefect T r b u else if b = 25 then iotaDefect T r u else zero
  | .sigma, r, b, u => if b < 25 then sigmaDefect T r b u else zero
  | .out, r, b, u => if b < 25 then outDefect T r b u else zero

/-- The second equation of cell `u` of word `b` of a row of a kind: a column's parity and a first state's cell are bits. -/
def kindBit (T : Nat → E) : HashKind → Nat → Nat → Nat → E
  | .theta0, r, b, u => if b < 5 then bitDefect (T (cellAt r b u)) else zero
  | .theta, r, b, u => if b < 5 then bitDefect (T (cellAt r b u)) else zero
  | .absorb, r, b, u => if b < 25 then bitDefect (T (cellAt r b u)) else zero
  | .first, r, b, u => if b < 25 then bitDefect (T (cellAt r b u)) else zero
  | _, _, _, _ => zero

/-- The fixed cell of row `r` that says it is of a kind. -/
def selE (T : Nat → E) (r : Nat) (κ : HashKind) : E := T (cellAt r 31 κ.cell)

/-- The equation of cell `u` of word `b` of row `r`, by the row's kind. -/
def rowDefectH (T : Nat → E) (r b u : Nat) : E :=
  add (add (add (add (add (add
    (mul (selE T r .theta0) (kindDefect T .theta0 r b u))
    (mul (selE T r .sigma0) (kindDefect T .sigma0 r b u)))
    (mul (selE T r .absorb) (kindDefect T .absorb r b u)))
    (mul (selE T r .first) (kindDefect T .first r b u)))
    (mul (selE T r .theta) (kindDefect T .theta r b u)))
    (mul (selE T r .sigma) (kindDefect T .sigma r b u)))
    (mul (selE T r .out) (kindDefect T .out r b u))

/-- The second equation of cell `u` of word `b` of row `r`: the cell is a bit, where its row's kind says so. -/
def rowBitH (T : Nat → E) (r b u : Nat) : E :=
  add (mul (add (selE T r .theta0) (selE T r .theta)) (if b < 5 then bitDefect (T (cellAt r b u)) else zero))
    (mul (add (selE T r .absorb) (selE T r .first)) (if b < 25 then bitDefect (T (cellAt r b u)) else zero))

/-- **The hashing's equation of a cell**, as a function of the cell. -/
def hashDefect (T : Nat → E) (x : Nat) : E := rowDefectH T (x / 2048) (x % 32) (x / 32 % 64)

/-- **The hashing's second equation of a cell**: zero where the cell has one equation. -/
def hashBit (T : Nat → E) (x : Nat) : E := rowBitH T (x / 2048) (x % 32) (x / 32 % 64)

/-- The two equations of a cell as one, by a coin: what the hashing's check sums against `eq(τ, ·)`. -/
def hashDefectL (T : Nat → E) (lam : E) (x : Nat) : E := add (hashDefect T x) (mul lam (hashBit T x))

theorem hashDefect_cell (T : Nat → E) (r b u : Nat) (hb : b < 32) (hu : u < 64) : hashDefect T (cellAt r b u) = rowDefectH T r b u := by
  unfold hashDefect cellAt
  rw [show (b + 32 * u + 2048 * r) / 2048 = r by omega, show (b + 32 * u + 2048 * r) % 32 = b by omega,
    show (b + 32 * u + 2048 * r) / 32 % 64 = u by omega]

theorem hashBit_cell (T : Nat → E) (r b u : Nat) (hb : b < 32) (hu : u < 64) : hashBit T (cellAt r b u) = rowBitH T r b u := by
  unfold hashBit cellAt
  rw [show (b + 32 * u + 2048 * r) / 2048 = r by omega, show (b + 32 * u + 2048 * r) % 32 = b by omega,
    show (b + 32 * u + 2048 * r) / 32 % 64 = u by omega]

/-- **The coin `lam`.** A cell with a false equation satisfies the combination of its two for at most one `lam`. -/
theorem lambda_points (S : List E) (hS : S.Nodup) (T : Nat → E) (x : Nat) (hbad : hashDefect T x ≠ zero ∨ hashBit T x ≠ zero) :
    (S.filter fun lam => decide (hashDefectL T lam x = zero)).length ≤ 1 := by
  have h := combination_points S hS [hashDefect T x, hashBit T x] [zero, zero] rfl (fun h => by
    simp only [List.cons.injEq, and_true] at h
    rcases hbad with h1 | h1
    · exact h1 h.1
    · exact h1 h.2)
  refine Nat.le_trans (length_filter_mono S _ _ fun lam _ hl => ?_) h
  have h0 := of_decide_eq_true hl
  apply decide_eq_true
  show add (hashDefect T x) (mul lam (add (hashBit T x) (mul lam zero))) = add zero (mul lam (add zero (mul lam zero)))
  unfold hashDefectL at h0
  rw [show add (hashDefect T x) (mul lam (add (hashBit T x) (mul lam zero))) = add (hashDefect T x) (mul lam (hashBit T x)) by field_alg, h0]
  field_alg

/-- A table of digits with the schedule's fixed cells, whose every cell satisfies its equations. -/
structure HashOk (k : Nat) (Q : Nat → HashRow) (T : Nat → E) : Prop where
  cells : Cells T (11 + k)
  fixed : FixedHash T Q k
  ok : ∀ r, r < 2 ^ k → (Q r).ok = true
  holds : ∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero
  bits : ∀ x, x < 2 ^ (11 + k) → hashBit T x = zero

variable {k : Nat} {Q : Nat → HashRow} {T : Nat → E}

/-- With the fixed cells the schedule's, a row's equation is its kind's. -/
theorem rowDefectH_kind (hfix : FixedHash T Q k) {r : Nat} (hr : r < 2 ^ k) (b u : Nat) :
    rowDefectH T r b u = kindDefect T (Q r).kind r b u := by
  unfold rowDefectH selE
  rw [hfix.kind r .theta0 hr (by decide), hfix.kind r .sigma0 hr (by decide), hfix.kind r .absorb hr (by decide),
    hfix.kind r .first hr (by decide), hfix.kind r .theta hr (by decide), hfix.kind r .sigma hr (by decide),
    hfix.kind r .out hr (by decide)]
  cases (Q r).kind <;>
    simp only [reduceCtorEq, decide_false, decide_true, bitE_true, bitE_false, one_mul, zero_mul, add_zero, zero_add, kindDefect]

theorem rowBitH_kind (hfix : FixedHash T Q k) {r : Nat} (hr : r < 2 ^ k) (b u : Nat) :
    rowBitH T r b u = kindBit T (Q r).kind r b u := by
  unfold rowBitH selE
  rw [hfix.kind r .theta0 hr (by decide), hfix.kind r .absorb hr (by decide), hfix.kind r .first hr (by decide),
    hfix.kind r .theta hr (by decide)]
  cases (Q r).kind <;>
    simp only [reduceCtorEq, decide_false, decide_true, bitE_true, bitE_false, one_mul, zero_mul, add_zero, zero_add, kindBit]

theorem HashOk.row (h : HashOk k Q T) {r b u : Nat} (hr : r < 2 ^ k) (hb : b < 32) (hu : u < 64) :
    kindDefect T (Q r).kind r b u = zero := by
  rw [← rowDefectH_kind h.fixed hr, ← hashDefect_cell T r b u hb hu]
  exact h.holds _ (cellAt_lt hr hb hu)

theorem HashOk.rowBit (h : HashOk k Q T) {r b u : Nat} (hr : r < 2 ^ k) (hb : b < 32) (hu : u < 64) :
    kindBit T (Q r).kind r b u = zero := by
  rw [← rowBitH_kind h.fixed hr, ← hashBit_cell T r b u hb hu]
  exact h.bits _ (cellAt_lt hr hb hu)

theorem HashOk.absorb (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (ha : (Q r).kind = .absorb) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    (if l < 17 then xorDefect T r l z else keepDefect T r l z) = zero := by
  have h0 := h.row hr (show l < 32 by omega) hz
  rw [ha] at h0
  simp only [kindDefect] at h0
  rwa [ite_eq_left hl] at h0

theorem HashOk.first (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (hf : (Q r).kind = .first) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    (if l < 17 then padDefect T r l z else T (cellAt r l z)) = zero := by
  have h0 := h.row hr (show l < 32 by omega) hz
  rw [hf] at h0
  simp only [kindDefect] at h0
  rwa [ite_eq_left hl] at h0

/-- The cells of a first state are bits. -/
theorem HashOk.first_bits (h : HashOk k Q T) {r : Nat} (hr : r < 2 ^ k) (hk : (Q r).isFirst = true) (l z : Nat) (hl : l < 25)
    (hz : z < 64) : bitDefect (T (cellAt r l z)) = zero := by
  have h0 := h.rowBit hr (show l < 32 by omega) hz
  unfold HashRow.isFirst at hk
  rcases Bool.or_eq_true _ _ ▸ hk with h1 | h1
  · rw [of_decide_eq_true h1] at h0
    simp only [kindBit] at h0
    rwa [ite_eq_left hl] at h0
  · rw [of_decide_eq_true h1] at h0
    simp only [kindBit] at h0
    rwa [ite_eq_left hl] at h0

/-! ## A first state over the integers -/

/-- The pad as a number: `pd` says the word is the one after the last of a last block, `d` is the domain byte's bit, `f` the last-block
flag. -/
def padN (pd d f l u : Nat) : Nat := (if u < 8 then pd * d else 0) + (if l = 16 ∧ u = 63 then f else 0)

/-- A place of a call's block as a number. -/
def blockN (ms m pd d f l u : Nat) : Nat := ms * m + padN pd d f l u

theorem natToRing_ite (c : Prop) [Decidable c] (a b : Nat) : (natToRing (if c then a else b) : E) = if c then natToRing a else natToRing b := by
  split <;> rfl

theorem padE_nat (r l u pd d f : Nat) (hpd : T (cellAt r 31 (8 + l)) = natToRing pd) (hd : T (cellAt r 27 u) = natToRing d)
    (hf : T (cellAt r 31 25) = natToRing f) : padE T r l u = natToRing (padN pd d f l u) := by
  unfold padE padN
  rw [natToRing_add, natToRing_ite, natToRing_ite, natToRing_mul, hpd, hd, hf]
  rfl

theorem blockE_nat (r l u ms m pd d f : Nat) (hms : msE T r l = natToRing ms) (hm : T (cellAt (r - 1) l u) = natToRing m)
    (hpd : T (cellAt r 31 (8 + l)) = natToRing pd) (hd : T (cellAt r 27 u) = natToRing d) (hf : T (cellAt r 31 25) = natToRing f) :
    blockE T r l u = natToRing (blockN ms m pd d f l u) := by
  unfold blockE blockN
  rw [natToRing_add, natToRing_mul, hms, hm, padE_nat r l u pd d f hpd hd hf]

theorem padN_le (pd d f l u : Nat) (h1 : pd ≤ 1) (h2 : d ≤ 1) (h3 : f ≤ 1) : padN pd d f l u ≤ 2 := by
  unfold padN
  have := Nat.mul_le_mul h1 h2
  split <;> split <;> omega

/-- The pad's bit, from the table's digits. -/
theorem odd_padN (len l z : Nat) (fin κ : Bool) :
    odd (padN (fin && decide (l = len)).toNat κ.toNat fin.toNat l z) =
      ((fin && decide (l = len) && (decide (z < 8) && κ)) ^^ (fin && decide (l = 16) && decide (z = 63))) := by
  unfold padN
  rw [odd_add]
  congr 1
  · by_cases h1 : z < 8
    · rw [ite_eq_left h1, odd_mul, odd_toNat, odd_toNat, decide_eq_true h1, Bool.true_and]
    · rw [ite_eq_right h1, decide_eq_false h1, Bool.false_and, Bool.and_false]
      rfl
  · by_cases h2 : l = 16 ∧ z = 63
    · rw [ite_eq_left h2, odd_toNat, decide_eq_true h2.1, decide_eq_true h2.2, Bool.and_true, Bool.and_true]
    · rw [ite_eq_right h2, Bool.and_assoc, show (decide (l = 16) && decide (z = 63)) = false by simpa using h2, Bool.and_false]
      rfl

/-- A block's bit, from the table's digits. -/
theorem odd_blockN (len l z m : Nat) (fin κ : Bool) (hfin : fin = true → len ≤ 16) :
    odd (blockN (decide (l < len)).toNat m (fin && decide (l = len)).toNat κ.toNat fin.toNat l z) =
      if l < len then odd m
      else ((fin && decide (l = len) && (decide (z < 8) && κ)) ^^ (fin && decide (l = 16) && decide (z = 63))) := by
  unfold blockN
  rw [odd_add, odd_mul, odd_toNat, odd_padN]
  by_cases h1 : l < len
  · rw [ite_eq_left h1, decide_eq_true h1, Bool.true_and, show decide (l = len) = false by simp; omega]
    cases fin
    · simp
    · have := hfin rfl
      rw [show decide (l = 16) = false by simp; omega]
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

/-- The first `len` words of row `m`, as the machine's. -/
def callWords (T : Nat → E) (m len : Nat) : List UInt64 := (List.range len).map fun l => wordU T (32 * m + l)

theorem callWords_length (m len : Nat) : (callWords T m len).length = len := by simp [callWords]

theorem callWords_bit (m len l z : Nat) (hl : l < len) (hz : z < 64) :
    ((callWords T m len).getD l 0).toBitVec.getLsbD z = odd (wordDig T (32 * m + l) z) := by
  unfold callWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
  exact bit_wordU T _ z hz

theorem stateBit_rowW (r l z : Nat) (hl : l < 25) (hz : z < 64) :
    stateBit (rowState T r) (64 * l + z) = odd (wordDig T (32 * r + l) z) := by
  rw [stateBit_rowState T r l z hl hz, wordDig_row T r l z (by omega)]

theorem HashOk.cell (h : HashOk k Q T) {r l z : Nat} (hr : r < 2 ^ k) (hl : l < 32) (hz : z < 64) :
    T (cellAt r l z) = natToRing (wordDig T (32 * r + l) z) := by
  rw [← wordCell_row r l z hl]
  exact cell_dig h.cells (by omega) hz

/-- The four fixed cells a place of a first state's block reads, as numbers. -/
theorem HashOk.block_cells (h : HashOk k Q T) {s len : Nat} (hs : s < 2 ^ k) (hk : (Q s).isFirst = true)
    (hlen : (Q s).len = len) (l z : Nat) (hl : l < 17) (hz : z < 64) :
    msE T s l = natToRing (decide (l < len)).toNat ∧
    T (cellAt s 31 (8 + l)) = natToRing ((Q s).fin && decide (l = len)).toNat ∧
    T (cellAt s 27 z) = natToRing ((Q s).kappa.testBit z).toNat ∧
    T (cellAt s 31 25) = natToRing (Q s).fin.toNat := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold msE
    rw [h.fixed.ms s l hs hl, bitE_nat]
    unfold HashRow.ms
    rw [hk, hlen, Bool.true_and]
  · rw [h.fixed.pd s l hs hl, bitE_nat]
    unfold HashRow.pd
    rw [hk, hlen, Bool.true_and]
  · rw [h.fixed.kappa s z hs (fun e => by simp [HashRow.isFirst, e] at hk) hz, bitE_nat]
  · rw [h.fixed.fin s hs, bitE_nat]

/-- The pad's bit of the table is the block's. -/
theorem blockBit_pad (ws : List UInt64) (h : HashRow) (l z : Nat) (h1 : ¬ l < ws.length) :
    ((h.fin && decide (l = ws.length) && (decide (z < 8) && h.kappa.testBit z)) ^^ (h.fin && decide (l = 16) && decide (z = 63))) =
      blockBit ws h.fin h.dom l z := by
  unfold blockBit
  rw [ite_eq_right h1, HashRow.dom_bit]

/-- **The first state of a call after another**: the state two rows up with the block of the words one row up xored into its rate. -/
theorem absorb_state (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) {s len : Nat} (hs : s < 2 ^ k) (h2 : 2 ≤ s) (ha : (Q s).kind = HashKind.absorb) (hlen : (Q s).len = len) :
    rowState T s = xorRate (rowState T (s - 2)) (callBlock (callWords T (s - 1) len) (Q s).fin (Q s).dom) := by
  have hlen16 := (HashRow.ok_len (h.ok s hs)).2
  rw [hlen] at hlen16
  apply state_ext
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [← show 64 * (n / 64) + n % 64 = n by omega]
  generalize n / 64 = l at hl
  generalize n % 64 = z at hz
  rw [stateBit_rowW s l z hl hz, stateBit_xorRate _ _ l z hl hz, stateBit_rowW (s - 2) l z hl hz]
  have h0 := h.absorb hs ha l z hl hz
  by_cases h17 : l < 17
  · rw [ite_eq_left h17, callBlock_bit _ _ _ (by rw [callWords_length]; exact hlen16) l z h17 hz]
    rw [ite_eq_left h17] at h0
    obtain ⟨hms, hpd, hκ, hf⟩ := h.block_cells hs (by unfold HashRow.isFirst; rw [ha]; rfl) hlen l z h17 hz
    rw [xorDefect_nat s l z _ _ _ (h.cell hs (by omega) hz) (h.cell (by omega) (by omega) hz)
      (blockE_nat s l z _ _ _ _ _ hms (h.cell (by omega) (by omega) hz) hpd hκ hf)] at h0
    have b1 := wordDig_le T (32 * s + l) z
    have b2 := wordDig_le T (32 * (s - 2) + l) z
    have b3 := wordDig_le T (32 * (s - 1) + l) z
    have b4 := padN_le ((Q s).fin && decide (l = len)).toNat ((Q s).kappa.testBit z).toNat (Q s).fin.toNat l z (Bool.toNat_le _)
      (Bool.toNat_le _) (Bool.toNat_le _)
    have b5 : blockN (decide (l < len)).toNat (wordDig T (32 * (s - 1) + l) z) ((Q s).fin && decide (l = len)).toNat
        ((Q s).kappa.testBit z).toNat (Q s).fin.toNat l z ≤ 6 := by
      unfold blockN
      have := Bool.toNat_le (decide (l < len))
      have := Nat.mul_le_mul this b3
      omega
    have b6 := Nat.mul_le_mul b2 b5
    have hnat := hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h0)
    rw [odd_of_xor hnat, odd_blockN len l z _ _ _ hlen16]
    by_cases h1 : l < len
    · unfold blockBit
      rw [callWords_length, ite_eq_left h1, ite_eq_left h1, callWords_bit (s - 1) len l z h1 hz]
    · rw [ite_eq_right h1, ← blockBit_pad (callWords T (s - 1) len) (Q s) l z (by rw [callWords_length]; exact h1), callWords_length]
  · rw [ite_eq_right h17]
    rw [ite_eq_right h17] at h0
    rw [wordDig_row T s l z (by omega), wordDig_row T (s - 2) l z (by omega), LawfulCommRing.eq_of_sub_eq_zero h0]

/-- **The first state of a first call**: the block of its own first `len` words, from the zero state. -/
theorem first_state (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) {s len : Nat} (hs : s < 2 ^ k) (hf : (Q s).kind = HashKind.first) (hlen : (Q s).len = len) :
    rowState T s = xorRate {} (callBlock (callWords T s len) (Q s).fin (Q s).dom) := by
  have hlen16 := (HashRow.ok_len (h.ok s hs)).2
  rw [hlen] at hlen16
  apply state_ext
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [← show 64 * (n / 64) + n % 64 = n by omega]
  generalize n / 64 = l at hl
  generalize n % 64 = z at hz
  rw [stateBit_rowW s l z hl hz, stateBit_xorRate _ _ l z hl hz, stateBit_empty]
  have h0 := h.first hs hf l z hl hz
  by_cases h17 : l < 17
  · rw [ite_eq_left h17, Bool.false_xor,
      callBlock_bit _ _ _ (by rw [callWords_length]; exact hlen16) l z h17 hz]
    rw [ite_eq_left h17] at h0
    by_cases h1 : l < len
    · unfold blockBit
      rw [callWords_length, ite_eq_left h1, callWords_bit s len l z h1 hz]
    · obtain ⟨hms, hpd, hκ, hfin⟩ := h.block_cells hs (by unfold HashRow.isFirst; rw [hf]; rfl) hlen l z h17 hz
      rw [show decide (l < len) = false by simpa using h1] at hms
      unfold padDefect at h0
      rw [hms, show (natToRing false.toNat : E) = zero from rfl, sub_one_zero, one_mul, padE_nat s l z _ _ _ hpd hκ hfin,
        h.cell hs (by omega) hz] at h0
      have b1 := wordDig_le T (32 * s + l) z
      have b4 := padN_le ((Q s).fin && decide (l = len)).toNat ((Q s).kappa.testBit z).toNat (Q s).fin.toNat l z (Bool.toNat_le _)
        (Bool.toNat_le _) (Bool.toNat_le _)
      rw [hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h0), odd_padN,
        ← blockBit_pad (callWords T s len) (Q s) l z (by rw [callWords_length]; exact h1), callWords_length]
  · rw [ite_eq_right h17]
    rw [ite_eq_right h17] at h0
    rw [wordDig_row T s l z (by omega), h0]
    show odd (dig (zero : E)) = false
    unfold dig
    rw [ite_eq_left rfl]
    rfl

/-! ## A call -/

/-- Rows `s .. s + 25` are a call of `len` words whose first state is row `s`: a first call, or one after the call whose last state is
row `s - 2`, its words in row `s - 1`. The constant of round `j` is in the row that reads it: the offsets' row of round `j + 1`, and the
last row for the twelfth. -/
structure IsCall (Q : Nat → HashRow) (s len : Nat) (fc : Bool) : Prop where
  first : (Q s).kind = if fc then HashKind.first else HashKind.absorb
  len : (Q s).len = len
  theta0 : (Q (s + 1)).kind = HashKind.theta0
  sigma0 : (Q (s + 2)).kind = HashKind.sigma0
  theta : ∀ j, j < 11 → (Q (s + 2 * j + 3)).kind = HashKind.theta
  sigma : ∀ j, j < 11 → (Q (s + 2 * j + 4)).kind = HashKind.sigma
  out : (Q (s + 25)).kind = HashKind.out
  kappa : ∀ j, j < 12 → (Q (s + 2 * j + 3)).kappa = (rc12.getD j 0).toNat
  room : fc = false → 2 ≤ s

theorem IsCall.isFirst {s len : Nat} {fc : Bool} (hc : IsCall Q s len fc) : (Q s).isFirst = true := by
  unfold HashRow.isFirst
  rw [hc.first]
  cases fc <;> rfl

/-- The equations of a call's rows are those of a permutation. -/
theorem permHolds_of_call (h : HashOk k Q T) {s len : Nat} {fc : Bool} (hc : IsCall Q s len fc) (hs : s + 25 < 2 ^ k) :
    PermHolds T s where
  col0 := fun x z hx hz => by
    have h0 := h.row (r := s + 1) (by omega) (show x < 32 by omega) hz
    rw [hc.theta0] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_left hx] at h0
  bit0 := fun x z hx hz => by
    have h0 := h.rowBit (r := s + 1) (by omega) (show x < 32 by omega) hz
    rw [hc.theta0] at h0
    simp only [kindBit] at h0
    rwa [ite_eq_left hx] at h0
  theta0 := fun x z hx hz => by
    have h0 := h.row (r := s + 1) (by omega) (show 5 + x < 32 by omega) hz
    rw [hc.theta0] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_right (show ¬ 5 + x < 5 by omega), ite_eq_left (show 5 + x < 10 by omega)] at h0
  sigma0 := fun l z hl hz => by
    have h0 := h.row (r := s + 2) (by omega) (show l < 32 by omega) hz
    rw [hc.sigma0] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_left hl] at h0
  rc := fun j z hj hz => by
    have hk : (Q (s + 2 * j + 3)).kind ≠ HashKind.none := by
      rcases Nat.lt_or_ge j 11 with h11 | h11
      · rw [hc.theta j h11]; decide
      · rw [show s + 2 * j + 3 = s + 25 by omega, hc.out]; decide
    rw [h.fixed.kappa _ z (by omega) hk hz, hc.kappa j hj]
  col := fun j x z hj hx hz => by
    have h0 := h.row (r := s + 2 * j + 3) (by omega) (show x < 32 by omega) hz
    rw [hc.theta j hj] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_left hx] at h0
  bit := fun j x z hj hx hz => by
    have h0 := h.rowBit (r := s + 2 * j + 3) (by omega) (show x < 32 by omega) hz
    rw [hc.theta j hj] at h0
    simp only [kindBit] at h0
    rwa [ite_eq_left hx] at h0
  theta := fun j x z hj hx hz => by
    have h0 := h.row (r := s + 2 * j + 3) (by omega) (show 5 + x < 32 by omega) hz
    rw [hc.theta j hj] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_right (show ¬ 5 + x < 5 by omega), ite_eq_left (show 5 + x < 10 by omega)] at h0
  iota := fun j z hj hz => by
    have h0 := h.row (r := s + 2 * j + 3) (by omega) (show 25 < 32 by omega) hz
    rw [hc.theta j hj] at h0
    simpa [kindDefect] using h0
  sigma := fun j l z hj hl hz => by
    have h0 := h.row (r := s + 2 * j + 4) (by omega) (show l < 32 by omega) hz
    rw [hc.sigma j hj] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_left hl] at h0
  out := fun l z hl hz => by
    have h0 := h.row (r := s + 25) hs (show l < 32 by omega) hz
    rw [hc.out] at h0
    simp only [kindDefect] at h0
    rwa [ite_eq_left hl] at h0

/-- The twelve rounds of a call's rows: its last state is `keccakP12` of its first. -/
theorem perm_rows (p : Nat) (hp : 9 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) {s len : Nat} {fc : Bool} (hc : IsCall Q s len fc) (hs : s + 25 < 2 ^ k) :
    rowState T (s + 25) = keccakP12 (rowState T s) :=
  perm_words p hp hinj h.cells hs (permHolds_of_call h hc hs) (h.first_bits (by omega) hc.isFirst)

/-- **What the hashing's rows say.** For every call of the schedule, the 25 words of its last row are `keccakP12` of the state before with
the call's block xored into its rate: the zero state for a first call, and the state two rows above its first state otherwise. The block
(`callBlock`) is the bytes of the words the table holds and, in a last block, the call's domain byte, zeros and `0x80` at byte 135. -/
def Hashed (k : Nat) (Q : Nat → HashRow) (T : Nat → E) : Prop :=
  (∀ s len, IsCall Q s len true → s + 25 < 2 ^ k →
    rowState T (s + 25) = keccakP12 (xorRate {} (callBlock (callWords T s len) (Q s).fin (Q s).dom))) ∧
  ∀ s len, IsCall Q s len false → s + 25 < 2 ^ k →
    rowState T (s + 25) = keccakP12 (xorRate (rowState T (s - 2)) (callBlock (callWords T (s - 1) len) (Q s).fin (Q s).dom))

/-- **A table that satisfies the hashing's equations is hashed.** -/
theorem hashed_of_defects (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (h : HashOk k Q T) : Hashed k Q T := by
  refine ⟨fun s len hc hs => ?_, fun s len hc hs => ?_⟩
  · rw [perm_rows p (by omega) hinj h hc hs, first_state p hp hinj h (by omega) hc.first hc.len]
  · rw [perm_rows p (by omega) hinj h hc hs, absorb_state p hp hinj h (by omega) (hc.room rfl) hc.first hc.len]

/-! ## A transcript -/

/-- A call of the word duplex: a last block of at most 16 words with the transcript's domain byte. -/
structure IsDuplexCall (Q : Nat → HashRow) (s len : Nat) (fc : Bool) : Prop where
  call : IsCall Q s len fc
  fin : (Q s).fin = true
  dom : (Q s).dom = Duplex.domain
  len : len ≤ 16

/-- **A call of the transcript.** The last row of a call of the word duplex is `Dsig.Emit.Duplex.call` on the words the table holds: of
the zero state for a first call, and of the state two rows above its first state otherwise. -/
theorem call_of_hashed (hH : Hashed k Q T) :
    (∀ s len, IsDuplexCall Q s len true → s + 25 < 2 ^ k → rowState T (s + 25) = Duplex.call {} (callWords T s len)) ∧
    ∀ s len, IsDuplexCall Q s len false → s + 25 < 2 ^ k →
      rowState T (s + 25) = Duplex.call (rowState T (s - 2)) (callWords T (s - 1) len) := by
  refine ⟨fun s len hc hs => ?_, fun s len hc hs => ?_⟩
  · rw [hH.1 s len hc.call hs, hc.fin, hc.dom, call_eq_xorRate _ _ (by rw [callWords_length]; exact hc.len),
      xorRate_congr _ (fun pos hpos => callBlock_duplex _ (by rw [callWords_length]; exact hc.len) pos hpos)]
    rfl
  · rw [hH.2 s len hc.call hs, hc.fin, hc.dom, call_eq_xorRate _ _ (by rw [callWords_length]; exact hc.len),
      xorRate_congr _ (fun pos hpos => callBlock_duplex _ (by rw [callWords_length]; exact hc.len) pos hpos)]
    rfl

/-- The words of call `i` of the calls laid from row `s0`: in that row for the first call, and in the row before its first state, row
`s0 + 27 i`, for a later one. -/
def chainCall (T : Nat → E) (s0 : Nat) (lens : List Nat) (i : Nat) : List UInt64 :=
  callWords T (if i = 0 then s0 else s0 + 27 * i - 1) (lens.getD i 0)

/-- The first `n` calls of the transcript, by the words the table holds. -/
def chainWords (T : Nat → E) (s0 : Nat) (lens : List Nat) (n : Nat) : List (List UInt64) := (List.range n).map (chainCall T s0 lens)

/-- The schedule has the transcript's calls one after another: a first call of 26 rows, then 27 rows a call. -/
def IsChain (Q : Nat → HashRow) (s0 : Nat) (lens : List Nat) : Prop :=
  ∀ i, i < lens.length → IsDuplexCall Q (s0 + 27 * i) (lens.getD i 0) (decide (i = 0))

/-- **A transcript in the table.** After its first `n + 1` calls the state in the last row of call `n` is `Duplex.chain` of the words the
table holds, from the zero state: the state of `Dsig.Emit.Duplex` after those calls. -/
theorem chain_of_hashed (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (hc : IsChain Q s0 lens) :
    ∀ n, n < lens.length → s0 + 27 * n + 25 < 2 ^ k →
      rowState T (s0 + 27 * n + 25) = Duplex.chain (chainWords T s0 lens (n + 1)) {}
  | 0, hn, hfit => by
    have h0 := hc 0 hn
    rw [show s0 + 27 * 0 = s0 from rfl] at h0 hfit ⊢
    rw [(call_of_hashed hH).1 s0 _ h0 hfit]
    rfl
  | n + 1, hn, hfit => by
    have h1 := hc (n + 1) hn
    rw [show decide (n + 1 = 0) = false by simp] at h1
    have ih := chain_of_hashed hH s0 lens hc n (by omega) (by omega)
    rw [(call_of_hashed hH).2 _ _ h1 hfit, show s0 + 27 * (n + 1) - 2 = s0 + 27 * n + 25 by omega, ih]
    show _ = Duplex.chain ((List.range (n + 1 + 1)).map (chainCall T s0 lens)) {}
    rw [List.range_succ (n := n + 1), List.map_append, List.map_cons, List.map_nil, Duplex.chain_append]
    rfl

/-- **What is drawn is in the table.** A transcript of `Dsig.Emit.Duplex` reached by a schedule of absorbs and draws, whose calls up to
the one its next draw reads are the first `n + 1` of the table's: the word it draws is the word of the last row of call `n` at the place
the transcript reads, one of that row's first 17. -/
theorem draw_of_hashed (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (hc : IsChain Q s0 lens) (n : Nat) (hn : n < lens.length)
    (hfit : s0 + 27 * n + 25 < 2 ^ k) {d : Duplex.Duplex} (hd : Duplex.Reachable d)
    (hcalls : (Duplex.drawCall d).calls = chainWords T s0 lens (n + 1)) :
    (Duplex.draw d).1 = wordU T (32 * (s0 + 27 * n + 25) + (Duplex.drawCall d).pos) ∧ (Duplex.drawCall d).pos < 17 := by
  obtain ⟨hinv, _, hpos⟩ := Duplex.inv_drawCall (Duplex.reachable_inv hd).1 (Duplex.reachable_inv hd).2
  have hpos' : (Duplex.drawCall d).pos < 17 := hpos
  refine ⟨?_, hpos'⟩
  have hst : (Duplex.drawCall d).st = rowState T (s0 + 27 * n + 25) := by
    rw [hinv.st_eq, hcalls]
    exact (chain_of_hashed hH s0 lens hc n hn hfit).symm
  have hw : (Duplex.draw d).1 = Duplex.wordAt (Duplex.output (Duplex.drawCall d).st) (Duplex.drawCall d).pos := rfl
  rw [hw, hst, wordAt_output _ _ hpos']
  exact getLaneKs_stateOfLanes (fun l => wordU T (32 * (s0 + 27 * n + 25) + l)) _ (by omega)

/-! ## A sponge -/

/-- The schedule has a sponge's calls one after another from row `s0`: a first call of 26 rows, then 27 rows a call, each of 17 words and
none the last block but the last, which is one of at most 16 words with the domain byte `dom`. -/
structure IsSponge (Q : Nat → HashRow) (s0 : Nat) (lens : List Nat) (dom : UInt8) : Prop where
  pos : 0 < lens.length
  call : ∀ i, i < lens.length → IsCall Q (s0 + 27 * i) (lens.getD i 0) (decide (i = 0))
  full : ∀ i, i + 1 < lens.length → (Q (s0 + 27 * i)).fin = false ∧ lens.getD i 0 = 17
  last : (Q (s0 + 27 * (lens.length - 1))).fin = true ∧ lens.getD (lens.length - 1) 0 ≤ 16 ∧
    (Q (s0 + 27 * (lens.length - 1))).dom = dom

/-- The words of the sponge's calls, in order. -/
def spongeWords (T : Nat → E) (s0 : Nat) (lens : List Nat) : List UInt64 := ((List.range lens.length).map (chainCall T s0 lens)).flatten

/-- The sponge's message: the bytes of its calls' words, word `i` being bytes `8 i .. 8 i + 7`, little-endian. -/
def spongeBytes (T : Nat → E) (s0 : Nat) (lens : List Nat) : List UInt8 := wordsBytes (spongeWords T s0 lens)

/-- Lists of one length, laid end to end: the length, and the place of each element. -/
theorem flatten_range_getD {α : Type} (d : α) (c : Nat) (f : Nat → List α) : ∀ n, (∀ i, i < n → (f i).length = c) →
    ((List.range n).map f).flatten.length = c * n ∧
    ∀ (rest : List α) (j l : Nat), j < n → l < c → (((List.range n).map f).flatten ++ rest).getD (c * j + l) d = (f j).getD l d
  | 0, _ => ⟨rfl, fun _ j _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨ih1, ih2⟩ := flatten_range_getD d c f n (fun i hi => h i (by omega))
    have e : ((List.range (n + 1)).map f).flatten = ((List.range n).map f).flatten ++ f n := by
      rw [List.range_succ, List.map_append, List.flatten_append]
      simp
    rw [e]
    refine ⟨by rw [List.length_append, ih1, h n (by omega), Nat.mul_succ], fun rest j l hj hl => ?_⟩
    rw [List.append_assoc]
    by_cases hjn : j < n
    · exact ih2 _ j l hjn hl
    · have hj' : j = n := by omega
      subst hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih1]; omega), ih1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [h j (by omega)]; exact hl), ← List.getD_eq_getElem?_getD]

theorem chainCall_length (s0 : Nat) (lens : List Nat) (i : Nat) : (chainCall T s0 lens i).length = lens.getD i 0 := callWords_length _ _

/-- The sponge's words: `17 (n - 1)` and the last call's, and word `l` of call `j` at place `17 j + l`. -/
theorem spongeWords_getD {Q : Nat → HashRow} {s0 : Nat} {lens : List Nat} {dom : UInt8} (hs : IsSponge Q s0 lens dom) :
    (spongeWords T s0 lens).length = 17 * (lens.length - 1) + lens.getD (lens.length - 1) 0 ∧
    ∀ j l, j < lens.length → l < lens.getD j 0 →
      (spongeWords T s0 lens).getD (17 * j + l) 0 = (chainCall T s0 lens j).getD l 0 := by
  obtain ⟨m, hm⟩ : ∃ m, lens.length = m + 1 := ⟨lens.length - 1, by have := hs.pos; omega⟩
  obtain ⟨h1, h2⟩ := flatten_range_getD (0 : UInt64) 17 (chainCall T s0 lens) m (fun i hi => by
    rw [chainCall_length, (hs.full i (by omega)).2])
  have e : spongeWords T s0 lens = ((List.range m).map (chainCall T s0 lens)).flatten ++ chainCall T s0 lens m := by
    unfold spongeWords
    rw [hm, List.range_succ, List.map_append, List.flatten_append]
    simp
  rw [e, hm, Nat.add_sub_cancel]
  refine ⟨by rw [List.length_append, h1, chainCall_length], fun j l hj hl => ?_⟩
  by_cases hjm : j < m
  · exact h2 _ j l hjm (by rw [(hs.full j (by omega)).2] at hl; exact hl)
  · have hj' : j = m := by omega
    subst hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]

/-- A byte of the sponge's message is a byte of its call's words. -/
theorem spongeBytes_getD {Q : Nat → HashRow} {s0 : Nat} {lens : List Nat} {dom : UInt8} (hs : IsSponge Q s0 lens dom) (j pos : Nat)
    (hj : j < lens.length) (hpos : pos < 8 * lens.getD j 0) :
    (spongeBytes T s0 lens).getD (136 * j + pos) 0 = (wordsBytes (chainCall T s0 lens j)).getD pos 0 := by
  obtain ⟨hlen, hget⟩ := spongeWords_getD (T := T) hs
  have hlj : lens.getD j 0 ≤ 17 := by
    by_cases h : j + 1 < lens.length
    · rw [(hs.full j h).2]
      omega
    · have := hs.last.2.1
      rw [show lens.length - 1 = j by omega] at this
      omega
  have hin : 17 * j + pos / 8 < (spongeWords T s0 lens).length := by
    rw [hlen]
    by_cases h : j + 1 < lens.length
    · omega
    · rw [show lens.length - 1 = j by omega]
      omega
  unfold spongeBytes
  rw [show 136 * j + pos = 8 * (17 * j + pos / 8) + pos % 8 by omega, wordsBytes_getD _ _ _ hin (Nat.mod_lt _ (by decide)),
    hget j (pos / 8) hj (by omega),
    show (wordsBytes (chainCall T s0 lens j)).getD pos 0 = (wordsBytes (chainCall T s0 lens j)).getD (8 * (pos / 8) + pos % 8) 0 by
      rw [show 8 * (pos / 8) + pos % 8 = pos by omega],
    wordsBytes_getD _ _ _ (by rw [chainCall_length]; omega) (Nat.mod_lt _ (by decide))]

/-- The block of call `j` of a sponge is block `j` of its padded message. -/
theorem sponge_block {Q : Nat → HashRow} {s0 : Nat} {lens : List Nat} {dom : UInt8} (hs : IsSponge Q s0 lens dom) (j pos : Nat)
    (hj : j < lens.length) (hpos : pos < 136) :
    callBlock (chainCall T s0 lens j) (Q (s0 + 27 * j)).fin (Q (s0 + 27 * j)).dom pos = padBlockByte (spongeBytes T s0 lens) dom j pos := by
  have hlen : (spongeBytes T s0 lens).length = 136 * (lens.length - 1) + 8 * lens.getD (lens.length - 1) 0 := by
    unfold spongeBytes
    rw [wordsBytes_length, (spongeWords_getD (T := T) hs).1]
    omega
  have hlast := hs.last
  unfold callBlock padBlockByte
  by_cases h : j + 1 < lens.length
  · rw [(hs.full j h).1, ite_eq_right (by decide), ite_eq_left (by rw [hlen]; omega),
      spongeBytes_getD hs j pos hj (by rw [(hs.full j h).2]; omega)]
  · have hjl : lens.length - 1 = j := by omega
    rw [hjl] at hlast hlen
    rw [hlast.1, hlast.2.2, ite_eq_left rfl, Nat.mul_zero, Nat.zero_add, wordsBytes_length, chainCall_length, hlen]
    by_cases h1 : pos < 8 * lens.getD j 0
    · rw [ite_eq_left h1, ite_eq_left (show 136 * j + pos < 136 * j + 8 * lens.getD j 0 by omega), spongeBytes_getD hs j pos hj h1]
    · rw [ite_eq_right h1, ite_eq_right (show ¬ 136 * j + pos < 136 * j + 8 * lens.getD j 0 by omega)]
      have e : (136 * j + pos == 136 * j + 8 * lens.getD j 0) = (pos == 8 * lens.getD j 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        omega
      rw [e]

/-- After call `j` of a sponge the state in its last row is the state after `j + 1` blocks of the padded message. -/
theorem sponge_blocks (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (dom : UInt8) (hs : IsSponge Q s0 lens dom) :
    ∀ j, j < lens.length → s0 + 27 * j + 25 < 2 ^ k →
      rowState T (s0 + 27 * j + 25) = blockStates keccakP12 (spongeBytes T s0 lens) dom (j + 1)
  | 0, hj, hfit => by
    have h0 := hs.call 0 hj
    have hb := fun pos hpos => sponge_block (T := T) hs 0 pos hj hpos
    rw [show s0 + 27 * 0 = s0 from rfl] at h0 hfit hb ⊢
    rw [hH.1 s0 _ h0 hfit, blockStates_succ, blockStates_zero]
    exact congrArg keccakP12 (xorRate_congr _ hb)
  | j + 1, hj, hfit => by
    have h1 := hs.call (j + 1) hj
    rw [show decide (j + 1 = 0) = false by simp] at h1
    have ih := sponge_blocks hH s0 lens dom hs j (by omega) (by omega)
    have hb := fun pos hpos => sponge_block (T := T) hs (j + 1) pos hj hpos
    rw [hH.2 _ _ h1 hfit, show s0 + 27 * (j + 1) - 2 = s0 + 27 * j + 25 by omega, ih, blockStates_succ _ _ _ (j + 1)]
    exact congrArg keccakP12 (xorRate_congr _ hb)

/-- **A sponge in the table**, as a state: the last row of its last call holds the state `TurboSHAKE256` squeezes from. -/
theorem sponge_state (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (dom : UInt8) (hs : IsSponge Q s0 lens dom)
    (hfit : s0 + 27 * (lens.length - 1) + 25 < 2 ^ k) :
    rowState T (s0 + 27 * (lens.length - 1) + 25) = blockSponge keccakP12 (spongeBytes T s0 lens) dom := by
  have hlen : (spongeBytes T s0 lens).length / 136 + 1 = lens.length - 1 + 1 := by
    unfold spongeBytes
    rw [wordsBytes_length, (spongeWords_getD (T := T) hs).1]
    have := hs.last.2.1
    omega
  unfold blockSponge
  rw [hlen]
  exact sponge_blocks hH s0 lens dom hs _ (by have := hs.pos; omega) hfit

/-- Word `i` of the first `8 m` bytes of a state is its lane `i`. -/
theorem wordAt_stateBytes (st : KeccakState) (m i : Nat) (hi : i < m) :
    Duplex.wordAt ((List.range (8 * m)).map (stateByte st)) i = getLaneKs st i := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  show (Duplex.wordAt _ i).toNat.testBit z = (getLaneKs st i).toBitVec.getLsbD z
  unfold Duplex.wordAt
  rw [foldr_bytes_bit _ z hz, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_map,
    List.getElem?_range (by omega)]
  show (stateByte st (8 * i + z / 8)).toNat.testBit (z % 8) = _
  rw [stateByte_testBit st _ _ (Nat.mod_lt _ (by decide))]
  unfold stateBit
  rw [show (8 * (8 * i + z / 8) + z % 8) / 64 = i by omega, show (8 * (8 * i + z / 8) + z % 8) % 64 = z by omega]

/-- **A sponge in the table.** Calls laid one after another, each of 17 words but the last: the first `m ≤ 17` words of the last call's
last row are the first `8 m` bytes of `TurboSHAKE256` of the bytes of all the calls' words (`spongeBytes`) with the last call's domain
byte, word `i` being bytes `8 i .. 8 i + 7`, little-endian. At `m = 17` these are the 136 bytes of the rate; at `m = 6` a 48-byte digest. -/
theorem sponge_of_hashed (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (dom : UInt8) (hs : IsSponge Q s0 lens dom)
    (hfit : s0 + 27 * (lens.length - 1) + 25 < 2 ^ k) (m i : Nat) (hm : m ≤ 17) (hi : i < m) :
    wordU T (32 * (s0 + 27 * (lens.length - 1) + 25) + i) =
      Duplex.wordAt (turboShake256List (spongeBytes T s0 lens) dom (8 * m)) i := by
  rw [← spongeWith_keccakP12, spongeWith_bytes keccakP12 _ dom (8 * m) (by omega), wordAt_stateBytes _ m i hi,
    ← sponge_state hH s0 lens dom hs hfit]
  exact (getLaneKs_stateOfLanes (fun l => wordU T (32 * (s0 + 27 * (lens.length - 1) + 25) + l)) _ (by omega)).symm

/-- The six words of a sponge's 48-byte digest. -/
theorem sponge_digest (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (dom : UInt8) (hs : IsSponge Q s0 lens dom)
    (hfit : s0 + 27 * (lens.length - 1) + 25 < 2 ^ k) (i : Nat) (hi : i < 6) :
    wordU T (32 * (s0 + 27 * (lens.length - 1) + 25) + i) = Duplex.wordAt (turboShake256List (spongeBytes T s0 lens) dom 48) i :=
  sponge_of_hashed hH s0 lens dom hs hfit 6 i (by omega) hi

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


/-- Check the call header, alternating round rows, constants and output
row. A later call must have space for its predecessor state. -/
def checkDuplexCall (rows : Nat → HashRow) (s len : Nat) (first : Bool) : Bool :=
  decide ((rows s).kind = if first then HashKind.first else HashKind.absorb) &&
  decide ((rows s).len = len) && decide ((rows (s + 1)).kind = HashKind.theta0) &&
  decide ((rows (s + 2)).kind = HashKind.sigma0) &&
  ((List.range 11).all fun j => decide ((rows (s + 2 * j + 3)).kind = HashKind.theta)) &&
  ((List.range 11).all fun j => decide ((rows (s + 2 * j + 4)).kind = HashKind.sigma)) &&
  decide ((rows (s + 25)).kind = HashKind.out) &&
  ((List.range 12).all fun j => decide ((rows (s + 2 * j + 3)).kappa = (rc12.getD j 0).toNat)) &&
  decide (first = false → 2 ≤ s) && (rows s).fin &&
  decide ((rows s).dom = Duplex.domain) && decide (len ≤ 16)

theorem duplexCall_of_check {s len : Nat} {first : Bool} (h : checkDuplexCall Q s len first = true) :
    IsDuplexCall Q s len first := by
  simp only [checkDuplexCall, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, and_assoc] at h
  obtain ⟨a,b,c,d,e,f,g,j,i,fin,dom,hl⟩ := h
  exact ⟨⟨a,b,c,d,e,f,g,j,i⟩,fin,dom,hl⟩

def checkChain (rows : Nat → HashRow) (s0 : Nat) (lens : List Nat) : Bool :=
  (List.range lens.length).all fun i =>
    checkDuplexCall rows (s0 + 27 * i) (lens.getD i 0) (decide (i = 0))

theorem chain_of_check {s0 : Nat} {lens : List Nat} (h : checkChain Q s0 lens = true) :
    IsChain Q s0 lens :=
  fun i hi => duplexCall_of_check (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem draw_of_checked_chain (hH : Hashed k Q T) (s0 : Nat) (lens : List Nat) (hc : checkChain Q s0 lens = true) (n : Nat) (hn : n < lens.length)
    (hfit : s0 + 27 * n + 25 < 2 ^ k) {d : Duplex.Duplex} (hd : Duplex.Reachable d)
    (hcalls : (Duplex.drawCall d).calls = chainWords T s0 lens (n + 1)) :
    (Duplex.draw d).1 = wordU T (32 * (s0 + 27 * n + 25) + (Duplex.drawCall d).pos) ∧ (Duplex.drawCall d).pos < 17 :=
  draw_of_hashed hH s0 lens (chain_of_check hc) n hn hfit hd hcalls

end Sponge

#assert_std_axioms call_eq_xorRate callBlock_bit wordAt_output lambda_points absorb_state first_state perm_rows hashed_of_defects call_of_hashed
  chain_of_hashed draw_of_hashed sponge_state sponge_of_hashed sponge_digest xorDefect_honest keepDefect_honest padDefect_honest
  rowDefectR_off row_points_on

end Dsig.LastProof
