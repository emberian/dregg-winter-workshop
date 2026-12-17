-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3HidingMaps
import Dreggference.Evm.P3GatePrivacy
import Dreggference.Evm.P3RankLifts
import Dreggference.Evm.P3Hiding

/-!
# The opening measurement and the S03 and ExitP maps of the hiding theorem

`P3Hiding.s03_tape` needs three XOR-linear maps at a fixed tape: `embed`
(the spare coins into the committed bits), `H` (what the opening reads) and
`W` (the free wiring fields, `P3HidingMaps.s03Wire` / `exitWire`). This
module defines all three for any `Layout` of the committed table and proves
their laws, so that a column certificate accepted by
`P3Privacy.RankColumns.check` is all an instance of `s03_tape` still needs:
`s03_hiding` at `s03`, `exit_hiding` at `exitP`.

**The committed bits.** The table is two XOR shares of 64-bit words, in the
order `NativePaymentSound.logical` reads them, the share in the lowest index
bit: bit `j` is bit `j / 2 % 64` of word `j / 128` of share `j % 2`. A
`Layout` has `low` word variables per block and `high` high variables (the
word variables above the block, then the share). The opening arranges the
words as `2^high` high positions (`highOf`: the word's block, plus `half` for
the second share) times `2^low` lanes (`laneOf`), and reads a word as the
element of `K = GF(2^64)` whose coefficient `b` is its bit `b` (`kOf`).
* `s03`: `2^16`-word shares, `2^23` bits, 512 positions of 256 lanes.
* `exitP`: `2^15`-word shares, `2^22` bits, 1,024 positions of 64 lanes.
  The wiring reads the first `2^14` words of each share (bits below `2^21`);
  the upper half is read by no gate and enters only the opening, whose claim
  coordinate for that word variable is zero.

**What the opening reads** (`docs/notes/p3-native-hiding.md`, section 2, and
`p3_native_hiding::high`): the measurement the screen preserves, which
contains the opening's algebraic transcript at the tape, is
* the folded polynomial after the low folds: for every high position
  `p`, `Σ_l eq(low)[l] · word(p, l)` (`foldCoef`);
* every high row times the whole array: for every row `r` and low lane `l`,
  `Σ_p r[p] · word(p, l)` (`rowCoef`). The rows are the three groups
  `high` builds: the 192 binary coordinates of the high equality vector at
  the wiring point (`switchRows`), the three `K` coordinates of each
  out-of-domain equality vector (`oodRows`), and the novel-basis evaluation
  of each opened high position (`selectRow`, from the Cantor vectors
  `cantor`, which `cantor_step` checks).
Each reading is an `F`-linear combination of the committed bits (`reading`),
so the packed family `measure` is XOR-linear (`measure_xor`); `openingH`
is that family at a tape.

**`embed`.** The coins are one bit per committed bit. The odd coins are the
share `S` and land on both shares (`Z = (X + S, S)`); the even coins land on
the first share only at words `free` marks: the spare words (`s03Free`,
`exitFree`), which no gate reads and which are not gate masks (`sat_spare`,
`exit_sat_spare`: the gates do not see them). Every other coin is unused.

**The certificate** `s03_hiding` still assumes is stated in the screen's
tensor form in P3HidingCert.lean: generators `D ⊗ E · X^q`, a high vector per
high position and a lane vector per block for the repairs, and solve bits
for the wire. `check_of_accepts` proves that its checker's acceptance gives
`RankColumns.check` for these maps, and `s03_hiding_accepted` is the hiding
theorem under that acceptance alone. Its module doc lists what running the
checker per packet still needs.
-/
namespace Dreggference.Evm.P3HidingOpening
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.P3GateField Dreggference.Evm.P3GatePrivacy Dreggference.Evm.P3Privacy
open Dreggference.Evm.P3HidingMaps Dreggference.Evm.NativePaymentSound
open Dreggference.Evm.P3OrdinaryTape (tab)

/-! ## Readings of the committed bits -/

/-- A bit as a field element. -/
def bitF (x : Bool) : F := if x then one else zero

theorem bitF_xor (a b : Bool) : bitF (a ^^ b) = add (bitF a) (bitF b) := by
  cases a <;> cases b <;> simp [bitF, add_zero, zero_add, P3GateField.two]

/-- The `F`-linear reading `Σ_j c j · x_j` of `N` bits. -/
def reading {N : Nat} (c : Nat → F) (x : BitVec N) : F :=
  sumTo (fun j => mul (c j) (bitF (x.getLsbD j))) N

theorem reading_xor {N : Nat} (c : Nat → F) (x y : BitVec N) :
    reading c (x ^^^ y) = add (reading c x) (reading c y) := by
  unfold reading
  rw [← sumTo_add]
  apply sumTo_congr
  intro j _
  rw [BitVec.getLsbD_xor, bitF_xor, left_distrib]

/-- A family of readings, packed as the bits the observer sees. -/
def measure {N n : Nat} (cs : Fin n → Nat → F) (x : BitVec N) : BitVec (192 * n) :=
  pack fun k => reading (cs k) x

theorem measure_xor {N n : Nat} (cs : Fin n → Nat → F) (x y : BitVec N) :
    measure cs (x ^^^ y) = measure cs x ^^^ measure cs y := by
  unfold measure
  rw [← pack_add]
  congr 1
  funext k
  exact reading_xor _ x y

/-! ## The committed table as the opening sees it -/

/-- How the opening arranges a committed table of two XOR shares: `low`
word variables per block, below `high` high variables (the table's word
variables above the block, then the share). A share has
`2^(low + high - 1)` words. -/
structure Layout where
  low : Nat
  high : Nat

namespace Layout
/-- Lanes of one low block. -/
abbrev lanes (L : Layout) : Nat := 2 ^ L.low
/-- High positions of one share; block `g` of the second share is `g + half`. -/
abbrev half (L : Layout) : Nat := 2 ^ (L.high - 1)
abbrev positions (L : Layout) : Nat := 2 ^ L.high
/-- Committed bits: two shares of 64-bit words. -/
abbrev bits (L : Layout) : Nat := 2 ^ (L.low + L.high + 6)
end Layout

/-- S03: two shares of `2^16` words, blocks of 256 below 512 high positions. -/
def s03 : Layout := ⟨8, 9⟩
/-- ExitP: two shares of `2^15` words (the first `2^14` are the logical words
the wiring reads), blocks of 64 below 1,024 high positions. -/
def exitP : Layout := ⟨6, 10⟩

theorem s03_bits : s03.bits = 2 ^ 23 := rfl
theorem exitP_bits : exitP.bits = 2 ^ 22 := rfl

def shareOf (j : Nat) : Nat := j % 2
def wordOf (j : Nat) : Nat := j / 128
def bitOf (j : Nat) : Nat := j / 2 % 64
/-- Low lane: the word's position in its block. -/
def laneOf (L : Layout) (j : Nat) : Nat := wordOf j % L.lanes
/-- High position: the word's block, plus `half` for the second share. -/
def highOf (L : Layout) (j : Nat) : Nat := wordOf j / L.lanes + L.half * shareOf j

theorem laneOf_s03 (j : Nat) : laneOf s03 j = wordOf j % 256 := rfl
theorem highOf_s03 (j : Nat) : highOf s03 j = wordOf j / 256 + 256 * shareOf j := rfl

/-- An element of `K = GF(2^64)` inside `F`. -/
def kEmb (a : GF2_64) : F := limbs a zero zero

/-- The weight of bit `b` of a word read as an element of `K`. -/
def kOf (b : Nat) : F := kEmb (GF2_64.ofNat (2 ^ b))

/-- The fold reading at high position `p`: the word at `(p, l)` times the
low equality weight of `l`. -/
def foldCoef (L : Layout) (eqLow : Nat → F) (p j : Nat) : F :=
  if highOf L j = p then mul (kOf (bitOf j)) (eqLow (laneOf L j)) else zero

/-- The reading of row `r` at low lane `l`: `Σ_p r[p] · word(p, l)`. -/
def rowCoef (L : Layout) (r : Nat → F) (l j : Nat) : F :=
  if laneOf L j = l then mul (r (highOf L j)) (kOf (bitOf j)) else zero

/-! ## The row groups of `p3_native_hiding::high` -/

/-- The 192 binary coordinates of the high equality vector `eq(vHigh)`
(the high word variables, then the share). -/
def switchRows (vHigh : List F) : List (Nat → F) :=
  (List.range 192).map fun j p => bitF ((coeff (tab vHigh p).val (j / 64)).val.testBit (j % 64))

/-- `a^(2^n)`. -/
def sqPow : F → Nat → F
  | a, 0 => a
  | a, n + 1 => sqPow (mul a a) n

/-- The three `K` coordinates of each out-of-domain equality vector: the
point squared `depth` times, then one squaring per high variable. -/
def oodRows (L : Layout) (ood : List (F × Nat)) : List (Nat → F) :=
  ood.flatMap fun x =>
    let z := sqPow x.1 x.2
    let q := (List.range L.high).map fun k => sqPow z k
    (List.range 3).map fun j p => kEmb (coeff (tab q p).val j)

/-- The first 21 Cantor vectors of `K` in the polynomial basis (Plonky3
0d80373, the vectors `P3NativeFold` also uses); `cantor_step` checks
`β_{i+1}² + β_{i+1} = β_i`. -/
def cantorTable : List Nat :=
  [1, 0x19c9369f278adc03, 0xb848d14948d52b97, 0xe5f0921e86ad769e,
   0x454a70e754ee7a57, 0xaf1869279f21569f, 0x501d2518e3ce5a54,
   0x189be8f8f84c1b84, 0x12f4ab0a52ba0969, 0x07732d7d6990c817,
   0x06ec364d0a087b2c, 0x0671f0101819757d, 0x1e3cc5732db6a35f,
   0xa30ac69959393f9a, 0x5f1d9ba5c49d877f, 0xa221e6bddc52370b,
   0x5a8a2150f1199d10, 0xa646c4ced5ebfb52, 0xed78145bce5f13b5,
   0x535abdf47e23045b, 0x1f495b2fc7c16f0c]

def cantor (i : Nat) : GF2_64 := GF2_64.ofNat (cantorTable.getD i 0)

theorem cantor_step : ∀ i, i < 20 →
    add (mul (cantor (i + 1)) (cantor (i + 1))) (cantor (i + 1)) = cantor i := by
  decide +kernel

/-- The domain point of index `i`: the Cantor vectors its bits select. -/
def domainPoint (i : Nat) : GF2_64 :=
  ((List.range 21).filter fun j => i.testBit j).foldl (fun x j => add x (cantor j)) zero

/-- `y_k`: the domain point under `k` applications of `y ↦ y² + y`. -/
def subspace : GF2_64 → Nat → GF2_64
  | y, 0 => y
  | y, k + 1 => subspace (add (mul y y) y) k

/-- The novel-basis evaluation at an opened high position `i` (indices below
`2^21`): the product of `y_k` over the bits `k` of the high position. -/
def selectRow (L : Layout) (i : Nat) (p : Nat) : F :=
  kEmb (((List.range L.high).filter fun k => p.testBit k).foldl
    (fun m k => mul m (subspace (domainPoint i) k)) one)

/-- All rows the opening reads on the high positions, in `high`'s order. -/
def highRows (L : Layout) (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) :
    List (Nat → F) :=
  switchRows vHigh ++ oodRows L ood ++ selected.map (selectRow L)

/-- The opening's readings at a tape: a fold reading per high position, then
each row at each lane. -/
def openingCoefs (L : Layout) (eqLow : Nat → F) (rows : List (Nat → F)) :
    Fin (L.positions + rows.length * L.lanes) → Nat → F :=
  fun k => if k.val < L.positions then foldCoef L eqLow k.val
    else rowCoef L (rows.getD ((k.val - L.positions) / L.lanes) fun _ => zero)
      ((k.val - L.positions) % L.lanes)

theorem openingCoefs_s03 (eqLow : Nat → F) (rows : List (Nat → F))
    (k : Fin (s03.positions + rows.length * s03.lanes)) :
    openingCoefs s03 eqLow rows k = if k.val < 512 then foldCoef s03 eqLow k.val
      else rowCoef s03 (rows.getD ((k.val - 512) / 256) fun _ => zero) ((k.val - 512) % 256) :=
  rfl

/-- **The opening measurement at a tape**: the high coordinates of the wiring
point, the out-of-domain points with their squarings, the opened high
positions and the low fold coins. -/
def openingH (L : Layout) (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat)
    (low : List F) (x : BitVec L.bits) :
    BitVec (192 * (L.positions + (highRows L vHigh ood selected).length * L.lanes)) :=
  measure (openingCoefs L (tab low) (highRows L vHigh ood selected)) x

theorem openingH_xor (L : Layout) (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat)
    (low : List F) (x y : BitVec L.bits) :
    openingH L vHigh ood selected low (x ^^^ y) =
      openingH L vHigh ood selected low x ^^^ openingH L vHigh ood selected low y :=
  measure_xor _ x y

/-! ## The wiring measurement, packed -/

/-- The committed bits as the field table the wiring prover reads. -/
def tableOf {N : Nat} (x : BitVec N) (i : Nat) : F := bitF (x.getLsbD i)

private theorem fields_length (f g : List F → Packet F) (len : ∀ p, (f p).hi.length = (g p).hi.length) :
    ∀ (ts pref : List F), (fields f pref ts).length = (fields g pref ts).length
  | [], _ => rfl
  | _ :: ts, pref => by
    simp only [fields, List.length_append, List.length_cons, len pref, fields_length f g len ts]

theorem s03Wire_length (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F)
    (v : List F) (z z' : Nat → F) :
    (s03Wire basis pub u g e v z).length = (s03Wire basis pub u g e v z').length := by
  simp only [s03Wire, List.length_take]
  rw [fields_length _ _ (wirePacket_hi_length _ z z' 22) v []]

theorem exitWire_length (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F)
    (v : List F) (z z' : Nat → F) :
    (exitWire basis pub u g e v z).length = (exitWire basis pub u g e v z').length := by
  simp only [exitWire, List.length_take]
  rw [fields_length _ _ (wirePacket_hi_length _ z z' 20) v []]

/-- **`W` at an S03 tape**: the 43 free wiring fields the prover sends on the
committed bits, packed. -/
def s03W (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F)
    (x : BitVec s03.bits) : BitVec (192 * 43) :=
  pack fun k : Fin 43 => (s03Wire basis pub u g e v (tableOf x)).getD k.val zero

/-- **`W` at an ExitP tape**: the 39 free wiring fields. The wiring reads
committed bits below `2^21`, the logical `2^14` words of both shares; the
upper half of each share is read by no gate and enters only the opening. -/
def exitW (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F)
    (x : BitVec exitP.bits) : BitVec (192 * 39) :=
  pack fun k : Fin 39 => (exitWire basis pub u g e v (tableOf x)).getD k.val zero

theorem tableOf_xor {N : Nat} (x y : BitVec N) :
    tableOf (x ^^^ y) = fun i => add (tableOf x i) (tableOf y i) := by
  funext i
  rw [tableOf, BitVec.getLsbD_xor, bitF_xor]
  rfl

private theorem getD_zipWith (l l' : List F) (h : l.length = l'.length) (k : Nat) :
    (List.zipWith add l l').getD k zero = add (l.getD k zero) (l'.getD k zero) := by
  induction l generalizing l' k with
  | nil =>
    cases l' with
    | nil => simp [add_zero]
    | cons _ _ => simp at h
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons b l' =>
      cases k with
      | zero => rfl
      | succ k => exact ih l' (by simpa using h) k

theorem s03W_xor (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F)
    (x y : BitVec s03.bits) :
    s03W basis pub u g e v (x ^^^ y) = s03W basis pub u g e v x ^^^ s03W basis pub u g e v y := by
  unfold s03W
  rw [← pack_add, tableOf_xor, s03Wire_add]
  congr 1
  funext k
  exact getD_zipWith _ _ (s03Wire_length _ _ _ _ _ _ _ _) _

theorem exitW_xor (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F)
    (x y : BitVec exitP.bits) :
    exitW basis pub u g e v (x ^^^ y) = exitW basis pub u g e v x ^^^ exitW basis pub u g e v y := by
  unfold exitW
  rw [← pack_add, tableOf_xor, exitWire_add]
  congr 1
  funext k
  exact getD_zipWith _ _ (exitWire_length _ _ _ _ _ _ _ _) _

/-! ## The spare coins -/

/-- A bit vector given bit by bit. -/
def ofPred (N : Nat) (f : Nat → Bool) : BitVec N :=
  (BitVec.ofBoolListLE ((List.range N).map f)).cast (by simp)

theorem ofPred_bit (N : Nat) (f : Nat → Bool) (i : Nat) :
    (ofPred N f).getLsbD i = (decide (i < N) && f i) := by
  unfold ofPred
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < N
  · simp [h]
  · simp [h]

/-- **`embed`**: odd coins are the share and land on both shares of their
bit; even coins land on the first share at the words `free` marks. -/
def embed (L : Layout) (free : Nat → Bool) (c : BitVec L.bits) : BitVec L.bits :=
  ((c >>> 1) &&& ofPred L.bits (fun j => j % 2 = 0)) ^^^
    (c &&& ofPred L.bits (fun j => j % 2 = 1 || free (wordOf j)))

private theorem and_xor {n : Nat} (a b m : BitVec n) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem xor4 {n : Nat} (a b c d : BitVec n) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b, BitVec.xor_comm b c, BitVec.xor_assoc c,
    ← BitVec.xor_assoc a]

theorem embed_xor (L : Layout) (free : Nat → Bool) (x y : BitVec L.bits) :
    embed L free (x ^^^ y) = embed L free x ^^^ embed L free y := by
  unfold embed
  rw [BitVec.ushiftRight_xor_distrib, and_xor, and_xor]
  exact xor4 _ _ _ _

/-- What `embed` puts on committed bit `j`. -/
theorem embed_bit (L : Layout) (free : Nat → Bool) (c : BitVec L.bits) (j : Nat) (hj : j < L.bits) :
    (embed L free c).getLsbD j =
      if j % 2 = 0 then (c.getLsbD (j + 1) ^^ (free (wordOf j) && c.getLsbD j)) else c.getLsbD j := by
  unfold embed
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ofPred_bit,
    decide_eq_true hj, Bool.true_and]
  by_cases h : j % 2 = 0
  · simp [h, Nat.add_comm 1 j, Bool.and_comm]
  · have h1 : j % 2 = 1 := by omega
    simp [h1]

/-! ## Spare words

`embed` lands the even coins on the words its `free` argument marks. For a
relation these are its spare words (`spare`): words of a share outside the
mask fields that no side of any of its gates reads. `rows_spare` is what makes
them spare: a table satisfies the gates exactly when it does after any change
of those words, so the prover may fill them with its coins. S03's are
`s03Free` (`sat_spare`); ExitP's are `exitFree` (`exit_sat_spare`), which
include the upper half of each `2^15`-word share. -/

open Dsig.Compiler.SlabCircuit in
/-- The words the three sides of a row read. -/
def rowReads (r : SlabAndRow) : List Nat := (r.a.terms ++ r.b.terms ++ r.c.terms).map Prod.fst

open Dsig.Compiler.SlabCircuit in
/-- Every word some gate of `gs` reads. -/
def readWords (gs : List (Nat × SlabAndRow)) : List Nat :=
  gs.flatMap fun g => rowReads g.2

/-- The words of `count` mask fields: three of every four words from `at'`
(`P3S03Program.maskField`, `P3ExitProgram.maskField`). -/
def maskWord (at' count w : Nat) : Bool :=
  decide (at' ≤ w ∧ w < at' + 4 * count ∧ (w - at') % 4 < 3)

open Dsig.Compiler.SlabCircuit in
/-- **Spare words**: words below `words` outside the mask fields that no gate
of `gs` reads. -/
def spare (words : Nat) (mask : Nat → Bool) (gs : List (Nat × SlabAndRow)) (w : Nat) : Bool :=
  decide (w < words) && !mask w && !((Std.HashSet.ofList (readWords gs)).contains w)

open Dsig.Compiler.SlabCircuit in
theorem spare_iff (words : Nat) (mask : Nat → Bool) (gs : List (Nat × SlabAndRow)) (w : Nat) :
    spare words mask gs w = true ↔ w < words ∧ mask w = false ∧ w ∉ readWords gs := by
  simp [spare, Std.HashSet.contains_ofList, and_assoc]

open Dsig.Compiler.SlabCircuit in
private theorem eval_congr (l : SlabLin) {t t' : Nat → BitVec 64}
    (h : ∀ x ∈ l.terms, t x.1 = t' x.1) : l.eval t = l.eval t' := by
  unfold SlabLin.eval
  generalize l.constWord = acc
  generalize l.terms = ts at h
  induction ts generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

open Dsig.Compiler.SlabCircuit in
/-- **Spare words are unconstrained**: two tables that agree on every word
`spare` does not mark satisfy the gates `gs` together. -/
theorem rows_spare (words : Nat) (mask : Nat → Bool) (gs : List (Nat × SlabAndRow))
    {t t' : Nat → BitVec 64} (agree : ∀ w, spare words mask gs w = false → t w = t' w) :
    (∀ g ∈ gs, g.2.Sat t) ↔ (∀ g ∈ gs, g.2.Sat t') := by
  have side : ∀ g ∈ gs, ∀ w ∈ rowReads g.2, t w = t' w := by
    intro g hg w hw
    apply agree
    rw [Bool.eq_false_iff]
    intro hf
    exact ((spare_iff words mask gs w).1 hf).2.2 (List.mem_flatMap.2 ⟨g, hg, hw⟩)
  apply forall₂_congr
  intro g hg
  have r := side g hg
  simp only [rowReads, List.map_append, List.mem_append, List.mem_map] at r
  unfold Dsig.Compiler.SlabCircuit.SlabAndRow.Sat
  rw [eval_congr _ fun x hx => r x.1 (.inl (.inl ⟨x, hx, rfl⟩)),
    eval_congr _ fun x hx => r x.1 (.inl (.inr ⟨x, hx, rfl⟩)),
    eval_congr _ fun x hx => r x.1 (.inr ⟨x, hx, rfl⟩)]

/-- **The spare words of S03**: logical words outside the 71 mask fields that
no gate of `P3S03Graph.gates pub` reads. -/
def s03Free (pub : List (BitVec 64)) : Nat → Bool :=
  spare (2 ^ 16) (maskWord P3S03Program.maskAt 71) (P3S03Graph.gates pub)

/-- A spare word is no word of any mask field. -/
theorem s03Free_not_mask {pub : List (BitVec 64)} {w : Nat} (h : s03Free pub w = true)
    {j k : Nat} (hj : j < 71) (hk : k < 3) : w ≠ P3S03Program.maskAt + 4 * j + k := by
  intro e
  have m := of_decide_eq_false ((spare_iff _ _ _ w).1 h).2.1
  apply m
  simp only [P3S03Program.maskAt] at e ⊢
  omega

/-- **The spare words are unconstrained**: two tables that agree on every word
`s03Free` does not mark satisfy the S03 gates together. -/
theorem sat_spare (pub : List (BitVec 64)) {t t' : Nat → BitVec 64}
    (agree : ∀ w, s03Free pub w = false → t w = t' w) :
    P3S03Graph.Sat pub t ↔ P3S03Graph.Sat pub t' := by
  unfold P3S03Graph.Sat
  exact and_congr_right fun _ => rows_spare _ _ _ agree

/-- **The spare words of ExitP**: words of a `2^15`-word share outside the 65
mask fields that no gate of `P3ExitGraph.gates` reads, the upper half of the
share among them. -/
def exitFree (pub : List (BitVec 64)) : Nat → Bool :=
  spare (2 ^ 15) (maskWord P3ExitGraph.maskAt 65) (P3ExitGraph.gates (P3ExitGraph.projections pub))

theorem exitFree_not_mask {pub : List (BitVec 64)} {w : Nat} (h : exitFree pub w = true)
    {j k : Nat} (hj : j < 65) (hk : k < 3) : w ≠ P3ExitGraph.maskAt + 4 * j + k := by
  intro e
  have m := of_decide_eq_false ((spare_iff _ _ _ w).1 h).2.1
  apply m
  simp only [P3ExitGraph.maskAt] at e ⊢
  omega

/-- Two tables that agree on every word `exitFree` does not mark satisfy the
ExitP gates together. -/
theorem exit_sat_spare (pub : List (BitVec 64)) {t t' : Nat → BitVec 64}
    (agree : ∀ w, exitFree pub w = false → t w = t' w) :
    P3ExitGraph.Sat pub t ↔ P3ExitGraph.Sat pub t' := by
  unfold P3ExitGraph.Sat
  exact and_congr_right fun _ => rows_spare _ _ _ agree

/-! ## The maps and the hiding theorem at a tape -/

section Tape
variable (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F)
  (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)

/-- The opening at an S03 tape, with the high coordinates of the wiring point
`v` (share first, then six bit and sixteen word coordinates) in the order the
opening uses: the eight high word variables, then the share. -/
def s03H (x : BitVec s03.bits) :=
  openingH s03 ((v.drop 15) ++ [v.headD zero]) ood selected low x

/-- **The S03 `Maps` at a tape**, from any column certificate the check
accepts for these three maps. -/
def s03Maps {k : Nat}
    (cert : RankColumns s03.bits s03.bits (192 * 43) k)
    (ok : cert.check (embed s03 free) (s03H v ood selected low) (s03W basis pub u g e v) = true) :
    Maps s03.bits s03.bits
      (192 * (s03.positions + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length *
        s03.lanes)) (192 * 43) :=
  cert.toMaps (embed s03 free) (s03H v ood selected low) (s03W basis pub u g e v)
    (embed_xor s03 free) (fun x y => openingH_xor _ _ _ _ _ x y) (s03W_xor basis pub u g e v) ok

/-- **Hiding at one S03 tape, for the prover's own measurements.** With `W`
the wiring prover's 43 free fields and `H` the opening's readings at the
tape, and a column certificate the check accepts, the real view and the
witness-free sampler's view have the same multiplicities. -/
theorem s03_hiding {k : Nat} {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one)
    (cert : RankColumns s03.bits s03.bits (192 * 43) k)
    (ok : cert.check (embed s03 free) (s03H v ood selected low) (s03W basis pub u g e v) = true)
    (plain : Vec 3) (messages : Vec 3 → Vec 68)
    (offset : Fields (192*3) (192*68) → BitVec s03.bits)
    {O : Type} (observe : View (192*3) (192*68)
      (192 * (s03.positions + (highRows s03 ((v.drop 15) ++ [v.headD zero]) ood selected).length *
        s03.lanes))
      (192 * 43) → O)
    (coins : List (Coins (192*3) (192*68) s03.bits s03.bits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed s03 free c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) :=
  P3Hiding.s03_tape h₀ h₁ cert (embed s03 free) (s03H v ood selected low) (s03W basis pub u g e v)
    (embed_xor s03 free) (fun x y => openingH_xor _ _ _ _ _ x y) (s03W_xor basis pub u g e v) ok
    plain messages offset observe coins distinct full

/-- The opening at an ExitP tape. The wiring point `v` is the share, six bit
and fourteen word coordinates; the opening's high variables are the eight
word variables above the 64-word block, the committed word variable the
wiring does not read (its claim coordinate is zero), then the share. -/
def exitH (x : BitVec exitP.bits) :=
  openingH exitP ((v.drop 13) ++ [zero, v.headD zero]) ood selected low x

/-- **The ExitP `Maps` at a tape**, from any column certificate the check
accepts for these three maps. -/
def exitMaps {k : Nat}
    (cert : RankColumns exitP.bits exitP.bits (192 * 39) k)
    (ok : cert.check (embed exitP free) (exitH v ood selected low) (exitW basis pub u g e v) = true) :
    Maps exitP.bits exitP.bits
      (192 * (exitP.positions +
        (highRows exitP ((v.drop 13) ++ [zero, v.headD zero]) ood selected).length * exitP.lanes))
      (192 * 39) :=
  cert.toMaps (embed exitP free) (exitH v ood selected low) (exitW basis pub u g e v)
    (embed_xor exitP free) (fun x y => openingH_xor _ _ _ _ _ x y) (exitW_xor basis pub u g e v) ok

/-- **Hiding at one ExitP tape, for the prover's own measurements.** The 65
gate fields (three endpoints and 62 coefficients over 20 gate variables),
`H` the opening's readings at ExitP's layout (1,024 high positions, 64-lane
blocks, the tape's one out-of-domain point and its opened first-tree rows) and
`W` the wiring prover's 39 free fields: with a column certificate the check
accepts, the real view and the witness-free sampler's view have the same
multiplicities. The certificate is the hypothesis; the screen before release
(`p3_native_hiding::rank` at `EXIT`, three kernel vectors of six binary parts
on the logical pairs each, solved on the upper half) computes the rank conditions it needs, and no checker for ExitP's
certificate exists yet. -/
theorem exit_hiding {k : Nat} {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one)
    (cert : RankColumns exitP.bits exitP.bits (192 * 39) k)
    (ok : cert.check (embed exitP free) (exitH v ood selected low) (exitW basis pub u g e v) = true)
    (plain : Vec 3) (messages : Vec 3 → Vec 62)
    (offset : Fields (192*3) (192*62) → BitVec exitP.bits)
    {O : Type} (observe : View (192*3) (192*62)
      (192 * (exitP.positions +
        (highRows exitP ((v.drop 13) ++ [zero, v.headD zero]) ood selected).length * exitP.lanes))
      (192 * 39) → O)
    (coins : List (Coins (192*3) (192*62) exitP.bits exitP.bits (192 * 39)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed exitP free c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          exitH v ood selected low z, exitW basis pub u g e v z))
      (coins.map fun c => observe (c.1, exitH v ood selected low c.2.2.1, c.2.2.2)) :=
  P3Hiding.s03_tape h₀ h₁ cert (embed exitP free) (exitH v ood selected low)
    (exitW basis pub u g e v) (embed_xor exitP free) (fun x y => openingH_xor _ _ _ _ _ x y)
    (exitW_xor basis pub u g e v) ok plain messages offset observe coins distinct full

end Tape

end Dreggference.Evm.P3HidingOpening

open Dreggference.Evm.P3HidingOpening in
#assert_std_axioms reading_xor measure_xor openingH_xor s03W_xor exitW_xor embed_xor embed_bit
  cantor_step spare_iff rows_spare s03Free_not_mask sat_spare exitFree_not_mask exit_sat_spare
  s03_hiding exit_hiding
