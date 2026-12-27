-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ToprfRequestCircuit

/-!
# `Dreggference.ToprfShare`: the share circuit of the directory function (v4)

A seat of the committee answers a request `B` with `y = ⟨B, K⟩ + E` over `Z_{2^64}`, where `K` is the
sum of the subset keys it answers for in the quorum, and the committee has published
`vk = Aᵀ K + e` for it. The seat proves that it knows `K`, `e` with coefficients in `[-128, 127]`
and `E` with coefficients in `[-2^30, 2^30]` for which both hold. The proof is this circuit.

There are `d` key coordinates and `d + e` rows (`d` of the key, `e` of the share). The seat commits
to a salt, to one byte `KC j = K_j + 128` per key coordinate, to one remainder code `XC i` per row
(a byte `e_i + 128` for `i < d`, the word `E_{i - d} + 2^30 ≤ 2^31` after) and to one carry word
`TC i < 2^19` per row (the carry of the row plus `2^18`). A challenge `λ ∈ [0, 2^128)^{d + e}` is
drawn from the commitment, and both sides compute `μ = Mᵀ λ` and `ρ` from the statement. The
circuit checks

* the codes and carries are in range,
* the commitment `C` is `TurboSHAKE256` of the tag, the salt and the packed codes and carries
  (`shareCommitN`),
* `Σ_i λ_i (XC_i + 2^64 TC_i) + Σ_j μ_j KC_j ≡ ρ (mod 2^192)`.

This module is the circuit, for every `d` and `e` (`toprfShareCircuit` is `d = 3072`, `e = 256`),
and the order of its run; a small instance is run here. What a satisfying witness holds is
`Dreggference.ToprfShareSound` (`circuit_sound_s`, `toprfShareCircuit_sound`). That the rows then
hold modulo `2^64` for all but a fraction `2^-128` of the `(2^128)^(d + e)` challenges, and what
the rows say of the share, is `Dreggference.ToprfShareOpens`
(`toprfShare_opens_or_challenge_is_rare`) over `PanZk.Zkvm.ObliviousDirectoryShareOpens` and
`PanZk.Zkvm.ObliviousDirectoryShareProjection`.

## Shape

The blocks and lemmas are the request circuit's (`Dreggference.ToprfRequest`), imported:

* the bank (`SlabHashBank.bankBlock`) holds the rounds of the commitment sponge, and `spongeBlock`
  writes each slot's first state: the state the slot before it left, with a message word in each of
  the first 17 limbs. Slot 0 reads 25 zero words placed before the bank. The message words are the
  tag, the salt, the packed codes and the padding, one flat row each (`msgRows`);
* `rowBlock`, one instance per row, adds the seven words of `λ_i (XC_i + 2^64 TC_i)` into the
  carry-save sum of three 64-bit limbs (`chainRows`), and `keyBlock`, one instance per key
  coordinate, the five words of `μ_j KC_j`. The products are multiplication rows on bare words:
  four per row, three per key coordinate;
* `ecBlock` and `ncBlock` check the remainder codes;
* the final addition against `ρ` is the request's (`finRows 0`) on this circuit's words
  (`SlabCall.renRow`).

`shareOrder` lists a definition for every word that is not an input, in an order in which each reads
only the inputs and earlier words (`Circuit.runOkFast` checks it when the circuit is emitted).
-/

namespace Dreggference.ToprfShare

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabHashBank Dsig.Compiler.SlabGf64
open Dsig.Compiler.SlabCall
open Dreggference.ToprfRequest (lamAt muAt lamOf muOfN rhoOf valAt CsaStep chainRows chainSum chainLast
  chainIn chainOut chain_sound mulRow mulRow_sound tbRow tbRow_sound bit_zero bit_sr63 view_of_map sponge
  sponge_succ keccakP12_congr finRows fin_sound win lcBase toNat_lt_of_bits op_bit mul_expand
  foldl_range_congr)

set_option autoImplicit false

/-! ## Addresses -/

/-- The carry words: one per row, and up to two zero words that fill the last packed word. -/
def nCar (d e : Nat) : Nat := 3 * ((d + e + 2) / 3)
/-- The public words: `C[4]`, `RHO[3]`, `LAM[2 (d + e)]`, `MU[3 d]`. -/
def pubW (d e : Nat) : Nat := 7 + 2 * (d + e) + 3 * d
def saltAt (d e k : Nat) : Nat := pubW d e + k
def kcAt (d e j : Nat) : Nat := pubW d e + 4 + j
/-- The remainder code of row `i`: the key error of coordinate `i` for `i < d`, the noise of share
coefficient `i - d` after. -/
def xcAt (d e i : Nat) : Nat := pubW d e + 4 + d + i
def tcAt (d e i : Nat) : Nat := pubW d e + 4 + 2 * d + e + i
/-- Limb `L` of the commitment's padded message. -/
def msgAt (d e L : Nat) : Nat := pubW d e + 4 + 2 * d + e + nCar d e + L
/-- Limbs of the message: two of tag, four of salt, the packed key codes, remainder codes and carries. -/
def mLen (d e : Nat) : Nat := 6 + d / 8 + d / 8 + e / 2 + nCar d e / 3
/-- Blocks of the commitment sponge. -/
def nBlk (d e : Nat) : Nat := mLen d e / 17 + 1
/-- The 25 zero words that the first slot of the sponge reads as the state before it. -/
def ivAt (d e l : Nat) : Nat := msgAt d e (17 * nBlk d e) + l
/-- The first word of the bank. -/
def bank (d e : Nat) : Nat := ivAt d e 25
/-- Word `q` of the window of row `i`: `q < 6` the carry-save state it starts from (three carry
words, three sums), `6 .. 13` the products, `14 .. 17` inner carry words, `18 .. 23` the state it
leaves, which the next row starts from. -/
def rwAt (d e i q : Nat) : Nat := bank d e + 325 * nBlk d e + 18 * i + q
/-- Word `q` of the window of key coordinate `j`: `q < 6` the state it starts from, `6 .. 11` the
products, `12`, `13` inner carry words, `14 .. 19` the state it leaves. The first starts from the
state the last row leaves. -/
def kwAt (d e j q : Nat) : Nat := rwAt d e (d + e) 0 + 14 * j + q
/-- The state after the last key coordinate; the three carry words of the final addition follow it. -/
def finAt (d e : Nat) : Nat := kwAt d e d 0
def wordsN (d e : Nat) : Nat := finAt d e + 9

/-! ## Range rows -/

/-- The carry word is below `2^19`. -/
def tcRow (t : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.shift t (.srl (UInt8.ofNat 19))) SlabLin.zero

/-- Bits `0 .. 30`, and bits `32 .. 63`. -/
def lo31 : SlabShiftOp := .rsm 0 0 ⟨6, 0, 30⟩
def hi32 : SlabShiftOp := .rsm 0 0 ⟨6, 32, 31⟩

/-- The noise code is at most `2^31`: no bit from 32 on, and with bit 31 no bit below it. -/
def ncRow (x : Nat) : SlabAndRow :=
  ⟨SlabLin.shift x (spreadOp 31), SlabLin.shift x lo31, SlabLin.shift x hi32⟩

/-! ## The template of a row

Codes: `0` the carry word, `1 + q` word `q` of the row's window (`rwAt`). -/

/-- Limb 0 takes the low word of `λ₀ x`. -/
def rLimb0 : List CsaStep := [(7, SlabLin.zero, 19)]
/-- Limb 1 takes three words; the top bit of limb 0 comes in with the first. -/
def rLimb1 : List CsaStep := [(8, sr63 1, 15), (9, SlabLin.zero, 16), (11, SlabLin.zero, 20)]
/-- Limb 2 takes three words and the three top bits of limb 1; its own top bits are dropped. -/
def rLimb2 : List CsaStep := [(10, sr63 2, 17), (12, sr63 15, 18), (13, sr63 16, 21)]

def rowRows : List SlabAndRow :=
  [tcRow 0] ++
    (chainRows (SlabLin.word 4) 1 rLimb0 ++ (chainRows (SlabLin.word 5) 2 rLimb1 ++
      (chainRows (SlabLin.word 6) 3 rLimb2 ++
        [SlabAndRow.eqLin (SlabLin.word 22) (chainSum (SlabLin.word 4) 1 rLimb0),
         SlabAndRow.eqLin (SlabLin.word 23) (chainSum (SlabLin.word 5) 2 rLimb1),
         SlabAndRow.eqLin (SlabLin.word 24) (chainSum (SlabLin.word 6) 3 rLimb2)])))

/-! ## The template of a key coordinate

Codes: `0` the key code, `1 + q` word `q` of the coordinate's window (`kwAt`). -/

/-- Limb 0 takes the low word of `μ₀ a`. -/
def kLimb0 : List CsaStep := [(7, SlabLin.zero, 15)]
/-- Limb 1 takes two words; the top bit of limb 0 comes in with the first. -/
def kLimb1 : List CsaStep := [(8, sr63 1, 13), (9, SlabLin.zero, 16)]
/-- Limb 2 takes two words and the two top bits of limb 1; its own top bits are dropped. -/
def kLimb2 : List CsaStep := [(10, sr63 2, 14), (11, sr63 13, 17)]

def keyRows : List SlabAndRow :=
  [tbRow 0] ++
    (chainRows (SlabLin.word 4) 1 kLimb0 ++ (chainRows (SlabLin.word 5) 2 kLimb1 ++
      (chainRows (SlabLin.word 6) 3 kLimb2 ++
        [SlabAndRow.eqLin (SlabLin.word 18) (chainSum (SlabLin.word 4) 1 kLimb0),
         SlabAndRow.eqLin (SlabLin.word 19) (chainSum (SlabLin.word 5) 2 kLimb1),
         SlabAndRow.eqLin (SlabLin.word 20) (chainSum (SlabLin.word 6) 3 kLimb2)])))

/-! ## The blocks of the sum -/

def rowRef (d e c : Nat) : BlockRef :=
  if c = 0 then .affine (tcAt d e 0) 1 else .affine (rwAt d e 0 (c - 1)) 18

/-- One instance per row. -/
def rowBlock (d e : Nat) : UniformRowBlock where
  count := d + e
  idxBase := 0
  refs := (List.range 25).map (rowRef d e)
  templateAndRows := rowRows

/-- The four products of row `i`. -/
def rowMuls (d e i : Nat) : List SlabMul64Row :=
  [mulRow (lamAt i 0) (xcAt d e i) (rwAt d e i 6) (rwAt d e i 7),
   mulRow (lamAt i 1) (xcAt d e i) (rwAt d e i 8) (rwAt d e i 9),
   mulRow (lamAt i 0) (tcAt d e i) (rwAt d e i 10) (rwAt d e i 11),
   mulRow (lamAt i 1) (tcAt d e i) (rwAt d e i 12) (rwAt d e i 13)]

def keyRef (d e c : Nat) : BlockRef :=
  if c = 0 then .affine (kcAt d e 0) 1 else .affine (kwAt d e 0 (c - 1)) 14

/-- One instance per key coordinate. -/
def keyBlock (d e : Nat) : UniformRowBlock where
  count := d
  idxBase := 0
  refs := (List.range 21).map (keyRef d e)
  templateAndRows := keyRows

/-- The three products of key coordinate `j`. -/
def keyMuls (d e j : Nat) : List SlabMul64Row :=
  [mulRow (muAt (d + e) j 0) (kcAt d e j) (kwAt d e j 6) (kwAt d e j 7),
   mulRow (muAt (d + e) j 1) (kcAt d e j) (kwAt d e j 8) (kwAt d e j 9),
   mulRow (muAt (d + e) j 2) (kcAt d e j) (kwAt d e j 10) (kwAt d e j 11)]

/-- The key errors are bytes. -/
def ecBlock (d e : Nat) : UniformRowBlock where
  count := d
  idxBase := 0
  refs := [.affine (xcAt d e 0) 1]
  templateAndRows := [tbRow 0]

/-- The noise codes are at most `2^31`. -/
def ncBlock (d e : Nat) : UniformRowBlock where
  count := e
  idxBase := 0
  refs := [.affine (xcAt d e d) 1]
  templateAndRows := [ncRow 0]

/-! ## The commitment -/

/-- `"DRGTOPRF"` and `"/SHR/v4\0"` as little-endian words: the 16 bytes before the data. -/
def tag0 : BitVec 64 := 0x4652504F54475244#64
def tag1 : BitVec 64 := 0x0034762F5248532F#64

/-- `count` fields of `width` bits to a word: word `k` holds fields `count * k ..` of `f`. -/
def packWord (f : Nat → BitVec 64) (width count k : Nat) : BitVec 64 :=
  (List.range count).foldl (fun acc t => acc ^^^ (f (count * k + t) <<< (width * t))) 0#64

def packLin (base width count k : Nat) : SlabLin :=
  ⟨0#64, (List.range count).map fun t => (base + (count * k + t), shlOp (width * t))⟩

/-- The padding of `TurboSHAKE256`: the domain byte `0x1F` after the message, `0x80` in the last
byte of the last block. -/
def padLimb (d e L : Nat) : BitVec 64 :=
  (if L = mLen d e then 0x1F#64 else 0#64) ^^^
    (if L = 17 * nBlk d e - 1 then 0x8000000000000000#64 else 0#64)

/-- Limb `L` of the padded message: the tag, the salt, the key codes eight to a word, the key
errors eight to a word, the noise codes two to a word, the carries three to a word, the padding. -/
def shareMsg (d e : Nat) (salt : List (BitVec 64)) (kc xc tc : Nat → BitVec 64) (L : Nat) : BitVec 64 :=
  if L = 0 then tag0 else if L = 1 then tag1
  else if L < 6 then salt.getD (L - 2) 0#64
  else if L < 6 + d / 8 then packWord kc 8 8 (L - 6)
  else if L < 6 + d / 8 + d / 8 then packWord xc 8 8 (L - 6 - d / 8)
  else if L < 6 + d / 8 + d / 8 + e / 2 then packWord (fun i => xc (d + i)) 32 2 (L - 6 - d / 8 - d / 8)
  else if L < mLen d e then packWord tc 21 3 (L - 6 - d / 8 - d / 8 - e / 2)
  else padLimb d e L

/-- The same limb as a linear form over the circuit's words. -/
def msgLin (d e L : Nat) : SlabLin :=
  if L = 0 then SlabLin.const tag0 else if L = 1 then SlabLin.const tag1
  else if L < 6 then SlabLin.word (saltAt d e (L - 2))
  else if L < 6 + d / 8 then packLin (kcAt d e 0) 8 8 (L - 6)
  else if L < 6 + d / 8 + d / 8 then packLin (xcAt d e 0) 8 8 (L - 6 - d / 8)
  else if L < 6 + d / 8 + d / 8 + e / 2 then packLin (xcAt d e d) 32 2 (L - 6 - d / 8 - d / 8)
  else if L < mLen d e then packLin (tcAt d e 0) 21 3 (L - 6 - d / 8 - d / 8 - e / 2)
  else SlabLin.const (padLimb d e L)

/-- The salt, the key codes, the remainder codes and the carries a witness holds. -/
def saltOf (d e : Nat) (w : Nat → BitVec 64) : List (BitVec 64) :=
  [w (saltAt d e 0), w (saltAt d e 1), w (saltAt d e 2), w (saltAt d e 3)]
def kcOf (d e : Nat) (w : Nat → BitVec 64) (j : Nat) : BitVec 64 := w (kcAt d e j)
def xcOf (d e : Nat) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 := w (xcAt d e i)
def tcOf (d e : Nat) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 := w (tcAt d e i)

/-- The padded message of a witness. -/
def msgOf (d e : Nat) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  shareMsg d e (saltOf d e w) (kcOf d e w) (xcOf d e w) (tcOf d e w)

/-- Every limb of the padded message is a word. -/
def msgRows (d e : Nat) : List SlabAndRow :=
  (List.range (17 * nBlk d e)).map fun L => SlabAndRow.eqLin (SlabLin.word (msgAt d e L)) (msgLin d e L)

/-- The state before the first block is zero. -/
def ivRows (d e : Nat) : List SlabAndRow :=
  (List.range 25).map fun l => SlabAndRow.eqLin (SlabLin.word (ivAt d e l)) SlabLin.zero

def spongeRef (d e c : Nat) : BlockRef :=
  if c < 25 then .affine (bank d e + c) 325
  else if c < 50 then .affine (ivAt d e (c - 25)) 325
  else .affine (msgAt d e (c - 50)) 17

/-- Word `l` of a slot's first state: the state before the slot, and for `l < 17` the message limb. -/
def spongeRow (l : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word l)
    ((SlabLin.word (25 + l)).xor (if l < 17 then SlabLin.word (50 + l) else SlabLin.zero))

/-- One instance per block of the sponge. Codes: `l < 25` the slot's first state, `25 + l` the last
state of the slot before it (the zero words for the first), `50 + l` the block's message limbs. -/
def spongeBlock (d e : Nat) : UniformRowBlock where
  count := nBlk d e
  idxBase := 0
  refs := (List.range 67).map (spongeRef d e)
  templateAndRows := (List.range 25).map spongeRow

/-- What the bank gives: the last state of every slot is the permutation of its first. -/
def SlotsOk (d e : Nat) (w : Nat → BitVec 64) : Prop :=
  ∀ s, s < nBlk d e → ∀ m, m < 25 →
    w (slot (bank d e) s + 300 + m) = keccakP12 (fun l => w (slot (bank d e) s + l)) m

/-- The commitment: the first four limbs of `TurboSHAKE256` of the tag, the salt, the packed codes
and the packed carries. -/
def shareCommitN (d e : Nat) (salt : List (BitVec 64)) (kc xc tc : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 4).map (sponge (shareMsg d e salt kc xc tc) (nBlk d e))

/-- The sponge's output is the public commitment. -/
def cEqRowsS (d e : Nat) : List SlabAndRow :=
  (List.range 4).map fun k =>
    SlabAndRow.eqLin (SlabLin.word k) (SlabLin.word (ivAt d e k + 325 * nBlk d e))

/-! ## The flat rows and the circuit -/

/-- The carry words past the last row are zero. -/
def padRows (d e : Nat) : List SlabAndRow :=
  (List.range (nCar d e - (d + e))).map fun t =>
    SlabAndRow.eqLin (SlabLin.word (tcAt d e (d + e + t))) SlabLin.zero

/-- The carry-save state before row 0 is zero. -/
def zeroRowsS (d e : Nat) : List SlabAndRow :=
  (List.range 6).map fun q => SlabAndRow.eqLin (SlabLin.word (rwAt d e 0 q)) SlabLin.zero

/-- The words of the request's final addition (`finRows 0`: `ρ` at `4 .. 6`, the state and the
three carry words from `lcBase 0 = 336`) on a circuit whose final state is at `F`. -/
def finMap (F i : Nat) : Nat := if i < 7 then i else F + (i - 336)

/-- The final state's number is `RHO` modulo `2^192`. -/
def finRowsS (d e : Nat) : List SlabAndRow := (finRows 0).map (renRow (finMap (finAt d e)))

def shareFlat (d e : Nat) : List SlabAndRow :=
  padRows d e ++ (msgRows d e ++ (ivRows d e ++ (cEqRowsS d e ++ (zeroRowsS d e ++ finRowsS d e))))

def shareMulRows (d e : Nat) : List SlabMul64Row :=
  (List.range (d + e)).flatMap (rowMuls d e) ++ (List.range d).flatMap (keyMuls d e)

def shareBlocks (d e : Nat) : List UniformRowBlock :=
  [bankBlock (bank d e) (nBlk d e), spongeBlock d e, rowBlock d e, keyBlock d e, ecBlock d e, ncBlock d e]

/-- The share circuit for `d` key coordinates and `e` share coefficients. -/
def shareCircuit (d e : Nat) : SlabCircuit where
  numWords := wordsN d e
  pubIoWords := List.range (pubW d e)
  andRows := shareFlat d e
  mulRows := shareMulRows d e
  blocks := shareBlocks d e

/-! ## The two sums of the statement -/

/-- The sum of the first `m` rows' terms `λ_i (XC_i + 2^64 TC_i)`. -/
def rowSum (pub : List (BitVec 64)) (xc tc : Nat → BitVec 64) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc i => acc + lamOf pub i * ((xc i).toNat + 2 ^ 64 * (tc i).toNat)) 0

/-- The sum of the first `m` key coordinates' terms `μ_j KC_j`, for `n` rows. -/
def keySum (n : Nat) (pub : List (BitVec 64)) (kc : Nat → BitVec 64) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc j => acc + muOfN n pub j * (kc j).toNat) 0

/-! ## The instance -/

/-- The share circuit of the directory function: 3072 key coordinates, 256 share coefficients. -/
def toprfShareCircuit : SlabCircuit := shareCircuit 3072 256

/-- The commitment of the instance. -/
def shareCommit (salt : List (BitVec 64)) (kc xc tc : Nat → BitVec 64) : List (BitVec 64) :=
  shareCommitN 3072 256 salt kc xc tc

/-- The projection of the instance: `Σ_i λ_i (XC_i + 2^64 TC_i) + Σ_j μ_j KC_j`. -/
def shareTermSum (pub : List (BitVec 64)) (kc xc tc : Nat → BitVec 64) : Nat :=
  rowSum pub xc tc 3328 + keySum 3328 pub kc 3072

#guard toprfShareCircuit.pubIoWords == List.range 15879
#guard toprfShareCircuit.numWords == 169257
#guard (toprfShareCircuit.andRows.length, toprfShareCircuit.mulRows.length) == (2066, 22528)
#guard toprfShareCircuit.blocks.map (fun b => (b.count, b.templateAndRows.length)) ==
  [(119, 300), (119, 25), (3328, 11), (3072, 9), (3072, 1), (256, 1)]

/-! ## The order of definitions -/

/-- The carry words past the last row. -/
def padN (d e : Nat) : Nat := nCar d e - (d + e)

/-- The rounds of bank slot `s`: template row `r` defines word `25 + r` of the slot. -/
def bankDefsS (d e s : Nat) : List Def :=
  (List.range 300).map fun r => Def.brow (slot (bank d e) s + 25 + r) 0 s r

/-- The window words that template rows `1 .. 10` of a row define, in row order. -/
def rowDsts : List Nat := [18, 14, 15, 19, 16, 17, 20, 21, 22, 23]

/-- The window words that template rows `1 .. 8` of a key coordinate define, in row order. -/
def keyDsts : List Nat := [14, 12, 15, 13, 16, 17, 18, 19]

def rowDefs (d e i : Nat) : List Def :=
  [Def.mul (4 * i), Def.mul (4 * i + 1), Def.mul (4 * i + 2), Def.mul (4 * i + 3)] ++
    rowDsts.zipIdx.map fun p => Def.brow (rwAt d e i p.1) 2 i (1 + p.2)

def keyDefs (d e j : Nat) : List Def :=
  [Def.mul (4 * (d + e) + 3 * j), Def.mul (4 * (d + e) + 3 * j + 1), Def.mul (4 * (d + e) + 3 * j + 2)] ++
    keyDsts.zipIdx.map fun p => Def.brow (kwAt d e j p.1) 3 j (1 + p.2)

/-- A definition for every word that is not an input: the zero carry words, the message, the zero
state before the sponge, the sponge's slots in turn, the zero state of the sum, the rows, the key
coordinates, the final carries. -/
def shareOrder (d e : Nat) : List Def :=
  ((List.range (padN d e)).map fun t => Def.row (tcAt d e (d + e + t)) t) ++
  ((List.range (17 * nBlk d e)).map fun L => Def.row (msgAt d e L) (padN d e + L)) ++
  ((List.range 25).map fun l => Def.row (ivAt d e l) (padN d e + 17 * nBlk d e + l)) ++
  ((List.range (nBlk d e)).flatMap fun m =>
    ((List.range 25).map fun l => Def.brow (slot (bank d e) m + l) 1 m l) ++ bankDefsS d e m) ++
  ((List.range 6).map fun q => Def.row (rwAt d e 0 q) (padN d e + 17 * nBlk d e + 29 + q)) ++
  ((List.range (d + e)).flatMap (rowDefs d e)) ++
  ((List.range d).flatMap (keyDefs d e)) ++
  ((List.range 3).map fun k => Def.carry (finAt d e + 6 + k) (padN d e + 17 * nBlk d e + 35 + k))

/-- The inputs of a run: the public words, then `SALT[4]`, `KC[d]`, `XC[d + e]`, `TC[d + e]`. -/
def shareInputs (d e : Nat) : List Nat := List.range (tcAt d e (d + e))

/-! ## A small instance, run -/

namespace Example

def d : Nat := 16
def e : Nat := 4
def c : Circuit := ⟨shareCircuit d e, []⟩

def saltW : List (BitVec 64) :=
  [0x0123456789ABCDEF#64, 0x0F1E2D3C4B5A6978#64, 0xDEADBEEFCAFEF00D#64, 0x1122334455667788#64]
/-- Key codes over the whole byte range, both ends included. -/
def kcs : List (BitVec 64) :=
  (List.range d).map fun j => BitVec.ofNat 64 ([0, 255, 128, 1].getD (j % 4) 0)
/-- Key errors, then the noise codes `0`, `2^31`, `2^30` and one between. -/
def xcs : List (BitVec 64) :=
  ((List.range d).map fun j => BitVec.ofNat 64 ((91 * j + 7) % 256)) ++
    [0#64, BitVec.ofNat 64 (2 ^ 31), BitVec.ofNat 64 (2 ^ 30), 123456789#64]
def tcs : List (BitVec 64) :=
  (List.range (d + e)).map fun i => BitVec.ofNat 64 ((7919 * i + 262144 + 524287 * (i % 2)) % 2 ^ 19)
def lam : List (BitVec 64) :=
  (List.range (2 * (d + e))).map fun k => BitVec.ofNat 64 (0x9E3779B97F4A7C15 * (k + 1) + k * k)
def mu : List (BitVec 64) :=
  (List.range (3 * d)).map fun k => BitVec.ofNat 64 (0xC2B2AE3D27D4EB4F * (k + 3) + 7 * k)

/-- The words of a run on the given commitment, `ρ`, codes and carries. -/
def runA (cw rho ks xs ts : List (BitVec 64)) : Array (BitVec 64) :=
  c.runArray (fun _ => none) (shareOrder d e) (cw ++ rho ++ lam ++ mu ++ saltW ++ ks ++ xs ++ ts)

/-- Every row of the circuit holds on the words `a`. -/
def satOk (a : Array (BitVec 64)) : Bool :=
  let w := fun j => a.getD j 0#64
  (shareCircuit d e).allAndRows.all (ToprfRequest.Example.rowOk w) &&
    (shareCircuit d e).mulRows.all (ToprfRequest.Example.mulOk w)

def totalOf (a : Array (BitVec 64)) : Nat :=
  valAt (fun j => a.getD j 0#64) (kwAt d e d 0) (kwAt d e d 1) (kwAt d e d 2) (kwAt d e d 3)
    (kwAt d e d 4) (kwAt d e d 5) % 2 ^ 192
/-- The commitment and `ρ` that a run computed: the sponge's output and the final state's number. -/
def cwOf (a : Array (BitVec 64)) : List (BitVec 64) :=
  (List.range 4).map fun k => a.getD (ivAt d e k + 325 * nBlk d e) 0#64
def rhoWords (a : Array (BitVec 64)) : List (BitVec 64) :=
  [BitVec.ofNat 64 (totalOf a), BitVec.ofNat 64 (totalOf a / 2 ^ 64), BitVec.ofNat 64 (totalOf a / 2 ^ 128)]
/-- A first run with no commitment and no `ρ`. -/
def blank (ks xs ts : List (BitVec 64)) : Array (BitVec 64) :=
  runA (List.replicate 4 0#64) (List.replicate 3 0#64) ks xs ts
/-- The run on codes and carries under their own commitment and their own `ρ`: whatever fails in it
is a check on the codes and carries themselves. -/
def own (ks xs ts : List (BitVec 64)) : Array (BitVec 64) :=
  let f := blank ks xs ts
  runA (cwOf f) (rhoWords f) ks xs ts
def first : Array (BitVec 64) := blank kcs xcs tcs
def cw : List (BitVec 64) := cwOf first
def rho : List (BitVec 64) := rhoWords first
/-- The sum of the terms, from the inputs alone. -/
def specTotal : Nat :=
  (((List.range (d + e)).foldl (fun acc i =>
      acc + ((lam.getD (2 * i) 0).toNat + 2 ^ 64 * (lam.getD (2 * i + 1) 0).toNat) *
        ((xcs.getD i 0).toNat + 2 ^ 64 * (tcs.getD i 0).toNat)) 0) +
    ((List.range d).foldl (fun acc j =>
      acc + ((mu.getD (3 * j) 0).toNat + 2 ^ 64 * (mu.getD (3 * j + 1) 0).toNat +
        2 ^ 128 * (mu.getD (3 * j + 2) 0).toNat) * (kcs.getD j 0).toNat) 0)) % 2 ^ 192

#guard c.runOkFast (fun _ => none) (shareInputs d e) (shareOrder d e)
#guard satOk (own kcs xcs tcs)
#guard totalOf first == specTotal
-- a changed `ρ`, a changed commitment
#guard !satOk (runA cw (rho.set 1 (rho.getD 1 0 + 1)) kcs xcs tcs)
#guard !satOk (runA (cw.set 3 (cw.getD 3 0 ^^^ 1)) rho kcs xcs tcs)
-- a key code, a key error, a noise code and a carry changed, each under its own commitment and the old `ρ`
#guard !satOk (runA (cwOf (blank (kcs.set 0 5) xcs tcs)) rho (kcs.set 0 5) xcs tcs)
#guard !satOk (runA (cwOf (blank kcs (xcs.set 3 9) tcs)) rho kcs (xcs.set 3 9) tcs)
#guard !satOk (runA (cwOf (blank kcs (xcs.set (d + 3) 5) tcs)) rho kcs (xcs.set (d + 3) 5) tcs)
#guard !satOk (runA (cwOf (blank kcs xcs (tcs.set 7 1))) rho kcs xcs (tcs.set 7 1))
-- under their own commitment and `ρ`: a key code and a key error of nine bits, a noise code of
-- `2^31 + 1` and one of `2^32`, a carry of twenty bits
#guard !satOk (own (kcs.set 3 256) xcs tcs)
#guard !satOk (own kcs (xcs.set 5 256) tcs)
#guard !satOk (own kcs (xcs.set (d + 1) (BitVec.ofNat 64 (2 ^ 31 + 1))) tcs)
#guard !satOk (own kcs (xcs.set (d + 2) (BitVec.ofNat 64 (2 ^ 32))) tcs)
#guard !satOk (own kcs xcs (tcs.set 2 (BitVec.ofNat 64 (2 ^ 19))))

end Example

end Dreggference.ToprfShare
