-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3HidingMaps
import Dreggference.Evm.P3GatePrivacy
import Dreggference.Evm.P3RankLifts
import Dreggference.Evm.P3Hiding

/-!
# The opening measurement and the S03 maps of the hiding theorem

`P3Hiding.s03_tape` needs three XOR-linear maps at a fixed tape: `embed`
(the spare coins into the committed bits), `H` (what the opening reads) and
`W` (the free wiring fields, `P3HidingMaps.s03Wire`). This module defines all
three at the S03 shape and proves their laws, so that a column certificate
accepted by `P3Privacy.RankColumns.check` is all an instance of `s03_tape`
still needs (`s03_hiding`).

**The committed bits.** The table is `2^23` bits: two XOR shares of `2^16`
64-bit words, in the order `NativePaymentSound.logical` reads them, the
share in the lowest index bit. Bit `j` is bit `j / 2 % 64` of word
`j / 128` of share `j % 2`. The opening arranges the words as 512 high
positions (`highOf`: the word's block `w / 256`, plus 256 for the second
share) times 256 low lanes (`laneOf`: `w % 256`), and reads a word as the
element of `K = GF(2^64)` whose coefficient `b` is its bit `b` (`kOf`).

**What the opening reads** (`docs/notes/p3-native-hiding.md`, section 2, and
`p3_native_hiding::high`): the measurement the screen preserves, which
contains the opening's algebraic transcript at the tape, is
* the folded polynomial after the eight low folds: for every high position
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
the first share only at words `free` marks: for S03 the spare logical words
`s03Free`, which no gate reads and which are not gate masks (`sat_spare`:
the gates do not see them). Every other coin is unused.

**What remains for an instance at every tape the screen accepts** (the
certificate; the Rust screen `p3_native_hiding::rank` computes it):
1. *Generators* `D ⊗ E ⊗ X^q`: a kernel vector `D` of the high rows on the 512
   positions (equal on both shares of an occupied block, any value on a free
   block), a low vector `E` on one 16-lane group whose first four lanes are
   zero and whose first fold `Σ eq(low[0:4])[l] E[l]` vanishes, and a bit `q`.
   Its table is `quiet` for both readings: the row readings vanish because
   `r · D = 0`, the fold readings because the first fold of `E` does
   (`eq(low)` is `eq(low[0:4]) ⊗ eq(low[4:8])` and `E` lies in one group).
2. *Wire solutions*: binary coefficients over the 9,216 generators whose
   `W` images are the unit vectors of the 8,256 wire bits. `W` of a generator
   is read through `wire_add` from `W` of `D ⊗ unit-lane` columns, which is
   what `p3_native_hiding::make_rows` and `WordResponses` compute.
3. *Repairs* for `covers`: per high position, a combination of the 320
   restricted high directions with the same row readings (the screen's
   high-rank equality), and per block a combination of free lanes with the
   same low fold (the screen's low-rank check); their tensor product repairs
   a unit bit, because the two corrections act on different axes.
4. Feeding the Rust certificate in: the checker is a compiled Lean function
   over `D`, the lane corrections, the solved coefficients and the two right
   inverses; the Rust screen exports those arrays (a few hundred kilobytes)
   and calls the compiled checker, so the release depends on the Lean check,
   not the Rust elimination. The theorem to prove is that the compact
   checker's acceptance gives `RankColumns.check embed (openingH ..) (s03W ..)`.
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

/-! ## The S03 table as the opening sees it -/

/-- Committed bits: two shares of `2^16` words of 64 bits. -/
abbrev tableBits : Nat := 2 ^ 23

def shareOf (j : Nat) : Nat := j % 2
def wordOf (j : Nat) : Nat := j / 128
def bitOf (j : Nat) : Nat := j / 2 % 64
/-- Low lane: the word's position in its block of 256. -/
def laneOf (j : Nat) : Nat := wordOf j % 256
/-- High position: the word's block, plus 256 for the second share. -/
def highOf (j : Nat) : Nat := wordOf j / 256 + 256 * shareOf j

/-- An element of `K = GF(2^64)` inside `F`. -/
def kEmb (a : GF2_64) : F := limbs a zero zero

/-- The weight of bit `b` of a word read as an element of `K`. -/
def kOf (b : Nat) : F := kEmb (GF2_64.ofNat (2 ^ b))

/-- The fold reading at high position `p`: the word at `(p, l)` times the
low equality weight of `l`. -/
def foldCoef (eqLow : Nat → F) (p j : Nat) : F :=
  if highOf j = p then mul (kOf (bitOf j)) (eqLow (laneOf j)) else zero

/-- The reading of row `r` at low lane `l`: `Σ_p r[p] · word(p, l)`. -/
def rowCoef (r : Nat → F) (l j : Nat) : F :=
  if laneOf j = l then mul (r (highOf j)) (kOf (bitOf j)) else zero

/-! ## The row groups of `p3_native_hiding::high` -/

/-- The 192 binary coordinates of the high equality vector `eq(vHigh)`
(nine coordinates: the eight high word variables, then the share). -/
def switchRows (vHigh : List F) : List (Nat → F) :=
  (List.range 192).map fun j p => bitF ((coeff (tab vHigh p).val (j / 64)).val.testBit (j % 64))

/-- `a^(2^n)`. -/
def sqPow : F → Nat → F
  | a, 0 => a
  | a, n + 1 => sqPow (mul a a) n

/-- The three `K` coordinates of each out-of-domain equality vector: the
point squared `depth` times, then nine further squarings. -/
def oodRows (ood : List (F × Nat)) : List (Nat → F) :=
  ood.flatMap fun x =>
    let z := sqPow x.1 x.2
    let q := (List.range 9).map fun k => sqPow z k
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
def selectRow (i : Nat) (p : Nat) : F :=
  kEmb (((List.range 9).filter fun k => p.testBit k).foldl
    (fun m k => mul m (subspace (domainPoint i) k)) one)

/-- All rows the opening reads on the high positions, in `high`'s order. -/
def highRows (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) : List (Nat → F) :=
  switchRows vHigh ++ oodRows ood ++ selected.map selectRow

/-- The opening's readings at a tape: 512 fold readings, then each row at
each of the 256 lanes. -/
def openingCoefs (eqLow : Nat → F) (rows : List (Nat → F)) :
    Fin (512 + rows.length * 256) → Nat → F :=
  fun k => if k.val < 512 then foldCoef eqLow k.val
    else rowCoef (rows.getD ((k.val - 512) / 256) fun _ => zero) ((k.val - 512) % 256)

/-- **The opening measurement at a tape**: the high coordinates of the wiring
point, the out-of-domain points with their squarings, the opened high
positions and the eight low fold coins. -/
def openingH (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (x : BitVec tableBits) : BitVec (192 * (512 + (highRows vHigh ood selected).length * 256)) :=
  measure (openingCoefs (tab low) (highRows vHigh ood selected)) x

theorem openingH_xor (vHigh : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)
    (x y : BitVec tableBits) :
    openingH vHigh ood selected low (x ^^^ y) =
      openingH vHigh ood selected low x ^^^ openingH vHigh ood selected low y :=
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

/-- **`W` at an S03 tape**: the 43 free wiring fields the prover sends on the
committed bits, packed. -/
def s03W (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F) (v : List F)
    (x : BitVec tableBits) : BitVec (192 * 43) :=
  pack fun k : Fin 43 => (s03Wire basis pub u g e v (tableOf x)).getD k.val zero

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
    (x y : BitVec tableBits) :
    s03W basis pub u g e v (x ^^^ y) = s03W basis pub u g e v x ^^^ s03W basis pub u g e v y := by
  unfold s03W
  rw [← pack_add, tableOf_xor, s03Wire_add]
  congr 1
  funext k
  exact getD_zipWith _ _ (s03Wire_length _ _ _ _ _ _ _ _) _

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
def embed (free : Nat → Bool) (c : BitVec tableBits) : BitVec tableBits :=
  ((c >>> 1) &&& ofPred tableBits (fun j => j % 2 = 0)) ^^^
    (c &&& ofPred tableBits (fun j => j % 2 = 1 || free (wordOf j)))

private theorem and_xor (a b m : BitVec tableBits) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem xor4 {n : Nat} (a b c d : BitVec n) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b, BitVec.xor_comm b c, BitVec.xor_assoc c,
    ← BitVec.xor_assoc a]

theorem embed_xor (free : Nat → Bool) (x y : BitVec tableBits) :
    embed free (x ^^^ y) = embed free x ^^^ embed free y := by
  unfold embed
  rw [BitVec.ushiftRight_xor_distrib, and_xor, and_xor]
  exact xor4 _ _ _ _

/-- What `embed` puts on committed bit `j`. -/
theorem embed_bit (free : Nat → Bool) (c : BitVec tableBits) (j : Nat) (hj : j < tableBits) :
    (embed free c).getLsbD j =
      if j % 2 = 0 then (c.getLsbD (j + 1) ^^ (free (wordOf j) && c.getLsbD j)) else c.getLsbD j := by
  unfold embed
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ofPred_bit,
    decide_eq_true hj, Bool.true_and]
  by_cases h : j % 2 = 0
  · simp [h, Nat.add_comm 1 j, Bool.and_comm]
  · have h1 : j % 2 = 1 := by omega
    simp [h1]

/-! ## The spare words of S03

`embed` lands the even coins on the words its `free` argument marks. For S03
these are `s03Free pub`: the logical words that no side of any gate of
`P3S03Graph.gates pub` reads and that no mask field occupies. `sat_spare`
is what makes them spare: a table satisfies the S03 gates exactly when it does
after any change of those words, so the prover may fill them with its coins. -/

open Dsig.Compiler.SlabCircuit in
/-- The words the three sides of a row read. -/
def rowReads (r : SlabAndRow) : List Nat := (r.a.terms ++ r.b.terms ++ r.c.terms).map Prod.fst

/-- Every word some gate of the S03 graph reads, for the statement `pub`. -/
def readWords (pub : List (BitVec 64)) : List Nat :=
  (P3S03Graph.gates pub).flatMap fun g => rowReads g.2

/-- The words of the 71 mask fields: three of every four words from `maskAt`
(`P3S03Program.maskField`). -/
def maskWord (w : Nat) : Bool :=
  decide (P3S03Program.maskAt ≤ w ∧ w < P3S03Program.maskAt + 4 * 71 ∧
    (w - P3S03Program.maskAt) % 4 < 3)

/-- **The spare words of S03**: logical words outside the mask fields that no
gate reads. -/
def s03Free (pub : List (BitVec 64)) (w : Nat) : Bool :=
  decide (w < 2 ^ 16) && !maskWord w && !((Std.HashSet.ofList (readWords pub)).contains w)

theorem s03Free_iff (pub : List (BitVec 64)) (w : Nat) :
    s03Free pub w = true ↔ w < 2 ^ 16 ∧ maskWord w = false ∧ w ∉ readWords pub := by
  simp [s03Free, Std.HashSet.contains_ofList, and_assoc]

/-- A spare word is no word of any mask field. -/
theorem s03Free_not_mask {pub : List (BitVec 64)} {w : Nat} (h : s03Free pub w = true)
    {j k : Nat} (hj : j < 71) (hk : k < 3) : w ≠ P3S03Program.maskAt + 4 * j + k := by
  intro e
  have m := of_decide_eq_false ((s03Free_iff pub w).1 h).2.1
  apply m
  simp only [P3S03Program.maskAt] at e ⊢
  omega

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

/-- **The spare words are unconstrained**: two tables that agree on every word
`s03Free` does not mark satisfy the S03 gates together. -/
theorem sat_spare (pub : List (BitVec 64)) {t t' : Nat → BitVec 64}
    (agree : ∀ w, s03Free pub w = false → t w = t' w) :
    P3S03Graph.Sat pub t ↔ P3S03Graph.Sat pub t' := by
  have side : ∀ g ∈ P3S03Graph.gates pub, ∀ w ∈ rowReads g.2, t w = t' w := by
    intro g hg w hw
    apply agree
    rw [Bool.eq_false_iff]
    intro hf
    exact ((s03Free_iff pub w).1 hf).2.2 (List.mem_flatMap.2 ⟨g, hg, hw⟩)
  have row : ∀ g ∈ P3S03Graph.gates pub, g.2.Sat t ↔ g.2.Sat t' := by
    intro g hg
    have r := side g hg
    simp only [rowReads, List.map_append, List.mem_append, List.mem_map] at r
    unfold Dsig.Compiler.SlabCircuit.SlabAndRow.Sat
    rw [eval_congr _ fun x hx => r x.1 (.inl (.inl ⟨x, hx, rfl⟩)),
      eval_congr _ fun x hx => r x.1 (.inl (.inr ⟨x, hx, rfl⟩)),
      eval_congr _ fun x hx => r x.1 (.inr ⟨x, hx, rfl⟩)]
  unfold P3S03Graph.Sat
  exact and_congr_right fun _ => forall₂_congr row

/-! ## The S03 maps and the hiding theorem at a tape -/

section Tape
variable (free : Nat → Bool) (basis : Nat → F) (pub : List (BitVec 64)) (u : List F) (g e : F)
  (v : List F) (ood : List (F × Nat)) (selected : List Nat) (low : List F)

/-- The opening at an S03 tape, with the high coordinates of the wiring point
`v` (share first, then six bit and sixteen word coordinates) in the order the
opening uses: the eight high word variables, then the share. -/
def s03H (x : BitVec tableBits) :=
  openingH ((v.drop 15) ++ [v.headD zero]) ood selected low x

/-- **The S03 `Maps` at a tape**, from any column certificate the check
accepts for these three maps. -/
def s03Maps {k : Nat}
    (cert : RankColumns tableBits tableBits (192 * 43) k)
    (ok : cert.check (embed free) (s03H v ood selected low) (s03W basis pub u g e v) = true) :
    Maps tableBits tableBits (192 * (512 + (highRows ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) :=
  cert.toMaps (embed free) (s03H v ood selected low) (s03W basis pub u g e v)
    (embed_xor free) (fun x y => openingH_xor _ _ _ _ x y) (s03W_xor basis pub u g e v) ok

/-- **Hiding at one S03 tape, for the prover's own measurements.** With `W`
the wiring prover's 43 free fields and `H` the opening's readings at the
tape, and a column certificate the check accepts, the real view and the
witness-free sampler's view have the same multiplicities. -/
theorem s03_hiding {k : Nat} {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one)
    (cert : RankColumns tableBits tableBits (192 * 43) k)
    (ok : cert.check (embed free) (s03H v ood selected low) (s03W basis pub u g e v) = true)
    (plain : Vec 3) (messages : Vec 3 → Vec 68)
    (offset : Fields (192*3) (192*68) → BitVec tableBits)
    {O : Type} (observe : View (192*3) (192*68)
      (192 * (512 + (highRows ((v.drop 15) ++ [v.headD zero]) ood selected).length * 256))
      (192 * 43) → O)
    (coins : List (Coins (192*3) (192*68) tableBits tableBits (192 * 43)))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed free c.2.1
        observe ((P3GatePrivacy.gate h₀ h₁ plain messages).send c.1,
          s03H v ood selected low z, s03W basis pub u g e v z))
      (coins.map fun c => observe (c.1, s03H v ood selected low c.2.2.1, c.2.2.2)) :=
  P3Hiding.s03_tape h₀ h₁ cert (embed free) (s03H v ood selected low) (s03W basis pub u g e v)
    (embed_xor free) (fun x y => openingH_xor _ _ _ _ x y) (s03W_xor basis pub u g e v) ok
    plain messages offset observe coins distinct full

end Tape

end Dreggference.Evm.P3HidingOpening

open Dreggference.Evm.P3HidingOpening in
#assert_std_axioms reading_xor measure_xor openingH_xor s03W_xor embed_xor embed_bit cantor_step
  s03Free_iff s03Free_not_mask sat_spare s03_hiding
