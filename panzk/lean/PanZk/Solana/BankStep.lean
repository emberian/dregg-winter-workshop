import PanZk.Solana.LatticeSlab
import PanZk.Solana.BankSlab

/-!
# One Solana bank as AND rows: the change table's shape, its lattice update and the bank hash

`stepRows` is the circuit of one bank for a static `Shape`: the number of changes, the image
length on each side of each change (absent sides have none), and for a change whose two images
have the same length, a word where they differ. The trace holds every image; the rows

* add the lattice hash of every new image and subtract that of every old image from the parent's
  lattice vector, change by change (`LatticeSlab.termRows`, images of any length, whose BLAKE3
  compressions are the instances `stepInsts` of the circuit's `Blake3Arx.prog` block);
* check what Agave's change table guarantees (`Solana.Bank.shape`): each live image
  has a `0`/`1` executable byte and positive lamports, the two images of a change carry the same
  address, they differ, and addresses increase strictly from change to change
  (`keyOf x < keyOf y` in the byte order of `List UInt8`);
* hash the result into Agave's bank hash (`BankSlab.bankRows`, its compressions the instances
  `BankSlab.bankInsts` of the circuit's `Sha256Arx.prog` block).

* open the parent's lattice vector from the parent's bank hash (`openRows`: SHA-256 of 32 bytes
  and the serialized vector, its compressions the instances `openInsts`), so the vector is a
  witness, not a public input, and the circuit's public words are the two bank hashes, the
  signature count and the last blockhash.

`stepRows_sound` states what every satisfying trace holds, in terms of the images it holds
(`Placed.oldImage`, `Placed.newImage`). `Solana.Step` turns that into
`Solana.Chain.Step`. `stepCircuit_opens` states the opening.

The address order is a borrow chain over the 32 address bytes: the carry out of
`y + ¬x` over digits of base `2^64` (one byte per digit) is `1` exactly when `x < y` as numbers,
which for digits below the base is the byte order (`ltRows_sound`, `lex_of_digits_lt`).
-/

namespace PanZk.Solana.BankStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u wd andRow_eq)
open PanZk.Solana.LatticeSlab
open Dsig.Compiler.SlabArx (SlabArxCircuit)
open PanZk.Solana.Blake3Arx (InstSat)
open PanZk.Passkey.Sha256ArxChain (ShaSat hashRows chainInsts hash_sound msgBytes outVec length_msgBytes
  msgBytes_getD)
open PanZk.Passkey.Sha256Words (vget list_ext_getD getD_take digestBytes_getD length_digestBytes)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## Bytes of an image -/

/-- Byte `p` of the image whose words start at `ib`, as `imageOf` reads it. -/
def imgByte (w : Nat → BitVec 64) (ib p : Nat) : Nat := (u (w (ib + p / 4))).toNat / 256 ^ (p % 4) % 256

theorem imageOf_getElem (w : Nat → BitVec 64) (ib len p : Nat) (hp : p < len) :
    (imageOf w ib len)[p]? = some (UInt8.ofNat (imgByte w ib p)) := by
  simp [imageOf, imgByte, hp]

/-- Byte `p` of the image in the low 8 bits (the higher bits are the rest of its word). -/
def byteLin (ib p : Nat) : SlabLin := SlabLin.shift (ib + p / 4) (.srl (UInt8.ofNat (8 * (p % 4))))

theorem byteLin_eval (w : Nat → BitVec 64) (ib p : Nat) :
    ((byteLin ib p).eval w).toNat % 256 = imgByte w ib p := by
  unfold byteLin imgByte
  rw [eval_shift]
  have r : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  have x := (w (ib + p / 4)).isLt
  rcases r with r | r | r | r <;>
  · rw [r, eval_srl _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, u_toNat]
    simp only [UInt8.toNat_ofNat', Nat.reduceMul, Nat.reduceMod, Nat.reducePow]
    omega

/-- `w t` is byte `p` of the image at `ib`. -/
def byteRow (ib p t : Nat) : SlabAndRow := ⟨byteLin ib p, SlabLin.const 255#64, wd t⟩

theorem byteRow_sound {w : Nat → BitVec 64} {ib p t : Nat} (h : (byteRow ib p t).Sat w) :
    (w t).toNat = imgByte w ib p := by
  have e := andRow_eq h
  rw [eval_word, eval_const] at e
  rw [e, BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    byteLin_eval]

/-! ## Comparing digit strings by a borrow chain -/

/-- `D xs`: the digits `xs`, most significant first, in base `2^64`. -/
def D : List Nat → Nat
  | [] => 0
  | x :: xs => x * 2 ^ (64 * xs.length) + D xs

theorem D_lt (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ 64) : D xs < 2 ^ (64 * xs.length) := by
  induction xs with
  | nil => simp [D]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ihx := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have : 2 ^ (64 * (xs.length + 1)) = 2 ^ (64 * xs.length) * 2 ^ 64 := by
      rw [Nat.mul_succ, Nat.pow_add]
    simp only [D, List.length_cons, this]
    have := Nat.mul_le_mul_left (2 ^ (64 * xs.length)) (show x + 1 ≤ 2 ^ 64 by omega)
    rw [Nat.mul_comm x]
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- Digit strings of equal length below the base compare as numbers the way they compare
lexicographically. -/
theorem lex_of_D_lt (xs ys : List UInt8) (len : xs.length = ys.length)
    (h : D (xs.map UInt8.toNat) < D (ys.map UInt8.toNat)) : xs < ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => simp [D] at h
    | cons _ _ => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [List.map_cons, D, List.length_map] at h
      have bx := D_lt (xs.map UInt8.toNat) (by simp; intro b _; have := b.toNat_lt; omega)
      have by' := D_lt (ys.map UInt8.toNat) (by simp; intro b _; have := b.toNat_lt; omega)
      simp only [List.length_map] at bx by'
      rw [← len] at h by'
      by_cases lt : x.toNat < y.toNat
      · exact List.Lex.rel (show x < y from lt)
      · by_cases eq : x.toNat = y.toNat
        · have xy : x = y := UInt8.toNat_inj.1 eq
          subst xy
          exact List.Lex.cons (ih ys len (by omega))
        · exfalso
          have : (y.toNat + 1) * 2 ^ (64 * xs.length) ≤ x.toNat * 2 ^ (64 * xs.length) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega

/-- Borrow chain over digit pairs `(x, y)`, most significant first, carry words from `c`: digit
`k` is `y + ¬x` plus the carry of digit `k + 1`. The carry out of digit `0` is the top bit of
`w c`. -/
def ltRows : List (SlabLin × SlabLin) → Nat → List SlabAndRow
  | [], _ => []
  | [(x, y)], c => [carryRow y x.not SlabLin.zero c]
  | (x, y) :: d :: ds, c => carryRow y x.not (sr63 (c + 1)) c :: ltRows (d :: ds) (c + 1)

theorem sr63_bits (w : Nat → BitVec 64) (c : Nat) : ∀ i, 0 < i → ((sr63 c).eval w).getLsbD i = false := by
  intro i hi
  rw [eval_sr63, BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem top_lt (x : BitVec 64) : (x >>> 63).toNat < 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem top_bit (x : BitVec 64) : ((x >>> 63).getLsbD 0).toNat = (x >>> 63).toNat := by
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  have := top_lt x
  rcases (by omega : (x >>> 63).toNat = 0 ∨ (x >>> 63).toNat = 1) with h | h <;> simp [h]

theorem num_lt_iff {x y X Y P : Nat} (hX : X < P) (hY : Y < P) :
    x * P + X < y * P + Y ↔ x < y ∨ (x = y ∧ X < Y) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x y with lt | eq | gt
    · exact .inl lt
    · subst eq; exact .inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_right P (show y + 1 ≤ x from gt)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  · rintro (lt | ⟨rfl, lt⟩)
    · have := Nat.mul_le_mul_right P (show x + 1 ≤ y from lt)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · omega

theorem D_cons (x : Nat) (xs : List Nat) : D (x :: xs) = x * 2 ^ (64 * xs.length) + D xs := rfl

theorem D_map_lt (f : SlabLin × SlabLin → SlabLin) (w : Nat → BitVec 64) (ds : List (SlabLin × SlabLin)) :
    D (ds.map fun d => ((f d).eval w).toNat) < 2 ^ (64 * ds.length) := by
  have := D_lt (ds.map fun d => ((f d).eval w).toNat) (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact ((f a).eval w).isLt)
  simpa using this

/-- The carry out of the chain is `1` exactly when the `x` digits are below the `y` digits. -/
theorem ltRows_sound (w : Nat → BitVec 64) :
    ∀ (ds : List (SlabLin × SlabLin)) (c : Nat), ds ≠ [] → (∀ r ∈ ltRows ds c, r.Sat w) →
      ((w c >>> 63).toNat = 1 ↔
        D (ds.map fun d => (d.1.eval w).toNat) < D (ds.map fun d => (d.2.eval w).toNat))
  | [], _, ne, _ => absurd rfl ne
  | [(x, y)], c, _, h => by
    have s := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi)
      (h _ List.mem_cons_self)).1
    rw [eval_zero, eval_not, BitVec.toNat_not] at s
    simp only [BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero] at s
    simp only [List.map_cons, List.map_nil, D, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.mul_one, Nat.add_zero]
    have := (x.eval w).isLt
    have := (y.eval w).isLt
    rw [s]
    split <;> constructor <;> intro <;> omega
  | (x, y) :: d :: ds, c, _, h => by
    have rest := ltRows_sound w (d :: ds) (c + 1) (by simp) (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have s := (carryRow_spec (sr63_bits w (c + 1)) (h _ List.mem_cons_self)).1
    rw [eval_not, BitVec.toNat_not, eval_sr63, top_bit] at s
    have bX := D_map_lt Prod.fst w (d :: ds)
    have bY := D_map_lt Prod.snd w (d :: ds)
    simp only [List.map_cons, List.length_cons, List.length_map] at bX bY rest ⊢
    rw [D_cons (x.eval w).toNat, D_cons (y.eval w).toNat, List.length_cons, List.length_cons,
      List.length_map, List.length_map, num_lt_iff bX bY, ← rest, s]
    have := top_lt (w (c + 1))
    have := (x.eval w).isLt
    have := (y.eval w).isLt
    split <;> omega

/-! ## The table's shape -/

/-- One row of the change table as the circuit sees it: the image length on each side (`none`:
the account is absent), and, for two images of equal length, a message word where they differ. -/
structure Change where
  old : Option Nat
  new : Option Nat
  diff : Nat
  deriving Repr, DecidableEq

/-- The largest live image: Agave's `MAX_PERMITTED_DATA_LENGTH` of data plus 73 bytes. -/
def maxImage : Nat := 73 + 10 * 1024 * 1024

structure Change.WF (c : Change) : Prop where
  present : c.old ≠ none ∨ c.new ≠ none
  old : ∀ l, c.old = some l → 73 ≤ l ∧ l ≤ maxImage
  new : ∀ l, c.new = some l → 73 ≤ l ∧ l ≤ maxImage
  diff : ∀ l, c.old = some l → c.new = some l → 4 * c.diff < l

/-- A change with each image's length and term base, and its check words after its terms: `sb ..
sb + 31` the address bytes, `fo` and `fn` five words for each present side (executable byte,
masked lamport words and their carries), `db` the difference carry (two images of equal length),
`ob ..` the borrow chain to the next change's address (all but the last change), `next` the first
word after the change. No word is left unused. -/
structure Placed where
  old : Option (Nat × Nat)
  new : Option (Nat × Nat)
  diff : Nat
  sb : Nat
  fo : Nat
  fn : Nat
  db : Nat
  ob : Nat
  next : Nat

def sideWords : Option Nat → Nat
  | none => 0
  | some l => termWords l

/-- Both images are present and have the same length. -/
def Change.sameLen (c : Change) : Bool :=
  match c.old, c.new with
  | some l, some l' => l == l'
  | _, _ => false

/-- One change from `b`: its old term, its new term, then its check words; `more` when a change
follows (whose address this one's chain compares). -/
def placeOne (c : Change) (more : Bool) (b : Nat) : Placed :=
  let nb := b + sideWords c.old
  let sb := nb + sideWords c.new
  let fo := sb + 32
  let fn := fo + (if c.old.isSome then 5 else 0)
  let db := fn + (if c.new.isSome then 5 else 0)
  let ob := db + (if c.sameLen then 1 else 0)
  ⟨c.old.map (·, b), c.new.map (·, nb), c.diff, sb, fo, fn, db, ob, ob + (if more then 32 else 0)⟩

/-- Each change from `b`. -/
def place : List Change → Nat → List Placed
  | [], _ => []
  | c :: cs, b => placeOne c (!cs.isEmpty) b :: place cs (placeOne c (!cs.isEmpty) b).next

/-- The first word after the changes placed from `b`. -/
def placeEnd : List Change → Nat → Nat
  | [], b => b
  | c :: cs, b => placeEnd cs (placeOne c (!cs.isEmpty) b).next

/-! ## Rows of one change -/

/-- The image of one side, as the trace holds it. -/
def sideImage (w : Nat → BitVec 64) : Option (Nat × Nat) → Option Bytes
  | none => none
  | some (l, b) => some (imageOf w (imageBase b) l)

/-- The present sides: their check words, image length and term base. -/
def Placed.sides (p : Placed) : List (Nat × Nat × Nat) :=
  (p.old.map fun x => (p.fo, x.1, x.2)).toList ++ (p.new.map fun x => (p.fn, x.1, x.2)).toList

/-- Every image's address bytes are the words `sb + i`. -/
def keyRows (p : Placed) : List SlabAndRow :=
  p.sides.flatMap fun x => (List.range 32).map fun i => byteRow (imageBase x.2.2) (x.2.1 - 32 + i) (p.sb + i)

/-- A side's image (check words `f`, length `l`, term base `b`): its executable byte is `0` or
`1`, and its lamports (the first two image words) are not zero. -/
def liveRows (x : Nat × Nat × Nat) : List SlabAndRow :=
  let f := x.1
  let ib := imageBase x.2.2
  [byteRow ib (x.2.1 - 65) f,
   SlabAndRow.eqLin (SlabLin.shift f (.srl 1)) SlabLin.zero,
   ⟨wd ib, SlabLin.const 0xffffffff#64, wd (f + 1)⟩,
   ⟨wd (ib + 1), SlabLin.const 0xffffffff#64, wd (f + 2)⟩,
   PanZk.Passkey.Sha256Slab.addRow (wd (f + 1)) (wd (f + 2)) (f + 3),
   carryRow (PanZk.Passkey.Sha256Slab.sumLin (wd (f + 1)) (wd (f + 2)) (f + 3))
     (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero (f + 4),
   SlabAndRow.eqLin (sr63 (f + 4)) (SlabLin.const 1#64)]

/-- Two images of equal length differ in the low half of message word `diff`. -/
def diffRows (p : Placed) : List SlabAndRow :=
  match p.old, p.new with
  | some (l, b), some (l', b') =>
    if l = l' then
      [carryRow ((SlabLin.shift (imageBase b + p.diff) (.sll 32)).xor
          (SlabLin.shift (imageBase b' + p.diff) (.sll 32)))
        (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero p.db,
       SlabAndRow.eqLin (sr63 p.db) (SlabLin.const 1#64)]
    else []
  | _, _ => []

/-- The address of `p` is below the address of `q`. -/
def orderRows (p q : Placed) : List SlabAndRow :=
  ltRows ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))) p.ob ++
    [SlabAndRow.eqLin (sr63 p.ob) (SlabLin.const 1#64)]

/-- One side's lattice term from the accumulator `acc`, and the accumulator after it. -/
def termAt (add : Bool) (acc : Nat × Nat) : Option (Nat × Nat) → List SlabAndRow × (Nat × Nat)
  | none => ([], acc)
  | some (l, b) => (termRows l add acc b, sumAcc l b)

/-- One side's BLAKE3 compression instances. -/
def termInstsAt : Option (Nat × Nat) → List (List Nat × List Nat)
  | none => []
  | some (l, b) => termInsts l b

def changeRows (acc : Nat × Nat) (p : Placed) : List SlabAndRow × (Nat × Nat) :=
  let o := termAt false acc p.old
  let n := termAt true o.2 p.new
  (o.1 ++ n.1 ++ keyRows p ++ p.sides.flatMap liveRows ++ diffRows p, n.2)

/-- All changes from the accumulator `acc`: their rows, and the final accumulator. -/
def stepRows : List Placed → Nat × Nat → List SlabAndRow × (Nat × Nat)
  | [], acc => ([], acc)
  | p :: ps, acc =>
    let c := changeRows acc p
    let r := stepRows ps c.2
    (c.1 ++ (match ps with | [] => [] | q :: _ => orderRows p q) ++ r.1, r.2)

/-- The BLAKE3 compression instances of all changes. -/
def stepInsts (ps : List Placed) : List (List Nat × List Nat) :=
  ps.flatMap fun p => termInstsAt p.old ++ termInstsAt p.new

/-! ### The same rows as fixed rows and uniform row blocks -/

def termAtFixed : Option (Nat × Nat) → List SlabAndRow
  | none => []
  | some (l, b) => termFixed l b

def termAtBlocks (add : Bool) (acc : Nat × Nat) : Option (Nat × Nat) → List UniformRowBlock
  | none => []
  | some (l, b) => [termBlock l add acc b]

def changeFixed (p : Placed) : List SlabAndRow :=
  termAtFixed p.old ++ termAtFixed p.new ++ keyRows p ++ p.sides.flatMap liveRows ++ diffRows p

def changeBlocks (acc : Nat × Nat) (p : Placed) : List UniformRowBlock :=
  termAtBlocks false acc p.old ++ termAtBlocks true (termAt false acc p.old).2 p.new

def stepFixed : List Placed → Nat × Nat → List SlabAndRow
  | [], _ => []
  | p :: ps, acc =>
    changeFixed p ++ (match ps with | [] => [] | q :: _ => orderRows p q) ++
      stepFixed ps (changeRows acc p).2

def stepBlocks : List Placed → Nat × Nat → List UniformRowBlock
  | [], _ => []
  | p :: ps, acc => changeBlocks acc p ++ stepBlocks ps (changeRows acc p).2

theorem termAt_cov (add : Bool) (acc : Nat × Nat) (x : Option (Nat × Nat)) :
    ∀ r ∈ (termAt add acc x).1, Cov (termAtFixed x) (termAtBlocks add acc x) r := by
  intro r hr
  match x with
  | none => simp [termAt] at hr
  | some (l, b) => exact termRows_cov l add acc b r hr

theorem changeRows_cov (acc : Nat × Nat) (p : Placed) :
    ∀ r ∈ (changeRows acc p).1, Cov (changeFixed p) (changeBlocks acc p) r := by
  intro r hr
  simp only [changeRows, List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact (termAt_cov _ _ _ r h).mono (fun x hx => by simp [changeFixed, hx])
      (fun b hb => by simp [changeBlocks, hb])
  · exact (termAt_cov _ _ _ r h).mono (fun x hx => by simp [changeFixed, hx])
      (fun b hb => by simp [changeBlocks, hb])
  all_goals exact .inl (by simp [changeFixed, h])

/-- **The rows of all changes are the fixed rows and the blocks.** -/
theorem stepRows_cov : ∀ (ps : List Placed) (acc : Nat × Nat),
    ∀ r ∈ (stepRows ps acc).1, Cov (stepFixed ps acc) (stepBlocks ps acc) r
  | [], _, r, hr => by simp [stepRows] at hr
  | p :: ps, acc, r, hr => by
    simp only [stepRows, List.mem_append] at hr
    rcases hr with (h | h) | h
    · exact (changeRows_cov acc p r h).mono (fun x hx => by simp [stepFixed, hx])
        (fun b hb => by simp [stepBlocks, hb])
    · exact .inl (by simp only [stepFixed, List.mem_append]; exact .inl (.inr h))
    · exact (stepRows_cov ps _ r h).mono (fun x hx => by simp [stepFixed, hx])
        (fun b hb => by simp [stepBlocks, hb])

/-! ## What the rows of one change say -/

/-- The address: the last 32 bytes (`Bank.key`). -/
def keyOf (x : Bytes) : Bytes := x.drop (x.length - 32)

/-- The lamports: the first eight bytes, little-endian. -/
def lamportsOf (x : Bytes) : Nat := (x.take 8).foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A live image as Agave's table holds it: 73 bytes to `maxImage`, a `0`/`1` executable byte,
positive lamports. -/
structure Live (x : Bytes) : Prop where
  len : 73 ≤ x.length ∧ x.length ≤ maxImage
  flag : x[x.length - 65]? = some 0 ∨ x[x.length - 65]? = some 1
  lamports : 0 < lamportsOf x

def Placed.oldImage (w : Nat → BitVec 64) (p : Placed) : Option Bytes := sideImage w p.old
def Placed.newImage (w : Nat → BitVec 64) (p : Placed) : Option Bytes := sideImage w p.new

/-- The address bytes the change's check words hold. -/
def keyWords (w : Nat → BitVec 64) (p : Placed) : Bytes :=
  (List.range 32).map fun i => UInt8.ofNat (w (p.sb + i)).toNat

structure ChangeOk (w : Nat → BitVec 64) (p : Placed) : Prop where
  present : p.oldImage w ≠ none ∨ p.newImage w ≠ none
  old : ∀ x, p.oldImage w = some x → Live x ∧ keyOf x = keyWords w p
  new : ∀ x, p.newImage w = some x → Live x ∧ keyOf x = keyWords w p
  differ : p.oldImage w ≠ p.newImage w
  bytes : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256

/-- Lattice coordinate `i` of an image, `0` for an absent side. -/
def latOpt (x : Option Bytes) (i : Fin 1024) : Int :=
  match x with
  | none => 0
  | some img => (Blake3.lattice img i).val

theorem termRows_consts {l : Nat} {add : Bool} {acc : Nat × Nat} {b : Nat} {w : Nat → BitVec 64}
    (h : ∀ r ∈ termRows l add acc b, r.Sat w) :
    Consts w b ∧ ∀ r ∈ maskRows (imageBase b) l, r.Sat w := by
  simp only [termRows, termFixed, List.mem_append] at h
  exact ⟨consts_of b w (fun r hr => h r (.inl (.inl (.inl hr)))),
    fun r hr => h r (.inl (.inl (.inr hr)))⟩

theorem termAt_sound (w : Nat → BitVec 64) (add : Bool) (acc : Nat × Nat) (x : Option (Nat × Nat))
    (hx : ∀ l b, x = some (l, b) → 73 ≤ l ∧ l ≤ maxImage) (h : ∀ r ∈ (termAt add acc x).1, r.Sat w)
    (hb : ∀ y ∈ termInstsAt x, InstSat w y) :
    ∀ i : Fin 1024, ((w (accAt (termAt add acc x).2 i)).toNat % 65536 : Int) =
      (((w (accAt acc i)).toNat % 65536 : Int) + (if add then 1 else -1) * latOpt (sideImage w x) i) % 65536 := by
  intro i
  match x, hx, h, hb with
  | none, _, _, _ => simp only [termAt, sideImage, latOpt]; omega
  | some (l, b), hx, h, hb =>
    have := hx l b rfl
    have t := termRows_sound l (by omega) (by unfold maxImage at this; omega) add acc b w h hb i
    simpa [termAt, sideImage, latOpt, accAt_sumAcc] using t

theorem keyOf_image (w : Nat → BitVec 64) (ib l : Nat) (hl : 32 ≤ l) :
    keyOf (imageOf w ib l) = (List.range 32).map fun i => UInt8.ofNat (imgByte w ib (l - 32 + i)) := by
  apply List.ext_getElem
  · simp [keyOf, imageOf_length]; omega
  · intro i h1 h2
    simp only [keyOf, imageOf_length, List.getElem_drop, List.getElem_map, List.getElem_range]
    simp [imageOf, imgByte]

theorem lamportsOf_image (w : Nat → BitVec 64) (ib l : Nat) (hl : 8 ≤ l) :
    lamportsOf (imageOf w ib l) = (u (w ib)).toNat + 2 ^ 32 * (u (w (ib + 1))).toNat := by
  have take : (imageOf w ib l).take 8 = (List.range 8).map fun p => UInt8.ofNat (imgByte w ib p) := by
    apply List.ext_getElem
    · simp [imageOf_length]; omega
    · intro i h1 h2
      simp [imageOf, imgByte]
  rw [lamportsOf, take]
  have a := (u (w ib)).toNat_lt
  have b := (u (w (ib + 1))).toNat_lt
  simp [List.range, List.range.loop, imgByte, UInt8.toNat_ofNat']
  omega

theorem live_of (w : Nat → BitVec 64) (f l b : Nat) (hl : 73 ≤ l ∧ l ≤ maxImage)
    (h : ∀ r ∈ liveRows (f, l, b), r.Sat w) : Live (imageOf w (imageBase b) l) := by
  simp only [liveRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨hf, hs, hm0, hm1, hadd, hcar, htop⟩ := h
  refine ⟨by rw [imageOf_length]; exact hl, ?_, ?_⟩
  · have fb := byteRow_sound hf
    have sh := (eqLin_sat_iff w _ _).1 hs
    rw [eval_shift, eval_srl _ _ (by decide), eval_zero] at sh
    have lt2 : (w f).toNat < 2 := by
      have := congrArg BitVec.toNat sh
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      simp at this
      omega
    rw [imageOf_length, imageOf_getElem w _ l _ (by omega), ← fb]
    rcases (by omega : (w f).toNat = 0 ∨ (w f).toNat = 1) with e | e <;>
      simp [e]
  · rw [lamportsOf_image w _ l (by omega)]
    have e0 := andRow_eq hm0
    have e1 := andRow_eq hm1
    rw [eval_word, eval_word, eval_const] at e0 e1
    have s := PanZk.Passkey.Sha256Slab.addRow_sum hadd
    have c := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) hcar).1
    have t := (eqLin_sat_iff w _ _).1 htop
    rw [eval_sr63, eval_const] at t
    rw [t, s, eval_word, eval_word, eval_const, eval_zero, BitVec.toNat_add] at c
    simp only [BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero, BitVec.toNat_allOnes] at c
    rw [e0, e1, BitVec.toNat_and, BitVec.toNat_and] at c
    simp only [show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at c
    rw [u_toNat, u_toNat]
    have : (1#64).toNat = 1 := rfl
    split at c <;> omega

theorem side_ok (w : Nat → BitVec 64) (p : Placed)
    (hk : ∀ r ∈ keyRows p, r.Sat w) (hl : ∀ r ∈ p.sides.flatMap liveRows, r.Sat w)
    (k l b : Nat) (mem : (k, l, b) ∈ p.sides) (hlen : 73 ≤ l ∧ l ≤ maxImage) :
    Live (imageOf w (imageBase b) l) ∧ keyOf (imageOf w (imageBase b) l) = keyWords w p ∧
      ∀ i, i < 32 → (w (p.sb + i)).toNat < 256 := by
  have bytes : ∀ i, i < 32 → (w (p.sb + i)).toNat = imgByte w (imageBase b) (l - 32 + i) := fun i hi =>
    byteRow_sound (hk _ (List.mem_flatMap.2 ⟨(k, l, b), mem, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩))
  refine ⟨live_of w k l b hlen (fun r hr => hl r (List.mem_flatMap.2 ⟨_, mem, hr⟩)), ?_, ?_⟩
  · rw [keyOf_image w _ l (by omega), keyWords]
    apply List.map_congr_left
    intro i hi
    rw [bytes i (List.mem_range.1 hi)]
  · intro i hi
    rw [bytes i hi, imgByte]
    exact Nat.mod_lt _ (by decide)

theorem shl32_eq {x y : BitVec 64} (h : u x = u y) : x <<< 32 = y <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg UInt32.toNat h
  rw [u_toNat, u_toNat] at this
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hx := x.isLt
  have hy := y.isLt
  omega

theorem differ_of (w : Nat → BitVec 64) (l b b' j : Nat) (hj : 4 * j < l)
    (k : Consts w b) (k' : Consts w b') (hm : ∀ r ∈ maskRows (imageBase b) l, r.Sat w)
    (hm' : ∀ r ∈ maskRows (imageBase b') l, r.Sat w) (c : Nat)
    (h : ∀ r ∈ [carryRow ((SlabLin.shift (imageBase b + j) (.sll 32)).xor
          (SlabLin.shift (imageBase b' + j) (.sll 32)))
        (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c,
       SlabAndRow.eqLin (sr63 c) (SlabLin.const 1#64)], r.Sat w) :
    imageOf w (imageBase b) l ≠ imageOf w (imageBase b') l := by
  intro same
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  have cr := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h.1).1
  have t := (eqLin_sat_iff w _ _).1 h.2
  rw [eval_sr63, eval_const] at t
  have u1 := word_sound w b (imageBase b) l k hm j
  have u2 := word_sound w b' (imageBase b') l k' hm' j
  simp only [wordLoc, hj, ↓reduceIte] at u1 u2
  rw [same, ← u2] at u1
  have z := shl32_eq u1
  rw [t, eval_xor, eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide)] at cr
  simp only [show (32 : UInt8).toNat = 32 from rfl] at cr
  rw [z, BitVec.xor_self, eval_const, eval_zero] at cr
  simp at cr

theorem changeRows_sound (w : Nat → BitVec 64) (c : Change) (hc : c.WF) (more : Bool) (b : Nat)
    (acc : Nat × Nat) (h : ∀ r ∈ (changeRows acc (placeOne c more b)).1, r.Sat w)
    (hb : ∀ y ∈ termInstsAt (placeOne c more b).old ++ termInstsAt (placeOne c more b).new, InstSat w y) :
    ChangeOk w (placeOne c more b) ∧
    ∀ i : Fin 1024, ((w (accAt (changeRows acc (placeOne c more b)).2 i)).toNat % 65536 : Int) =
      (((w (accAt acc i)).toNat % 65536 : Int) +
        (latOpt ((placeOne c more b).newImage w) i - latOpt ((placeOne c more b).oldImage w) i)) % 65536 := by
  let p := placeOne c more b
  simp only [changeRows, List.mem_append] at h
  have ho : ∀ r ∈ (termAt false acc p.old).1, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl hr))))
  have hn : ∀ r ∈ (termAt true (termAt false acc p.old).2 p.new).1, r.Sat w :=
    fun r hr => h r (.inl (.inl (.inl (.inr hr))))
  have hk : ∀ r ∈ keyRows p, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have hl : ∀ r ∈ p.sides.flatMap liveRows, r.Sat w := fun r hr => h r (.inl (.inr hr))
  have hd : ∀ r ∈ diffRows p, r.Sat w := fun r hr => h r (.inr hr)
  have lo : ∀ l b', p.old = some (l, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l b' e
    simp only [p, placeOne, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.old _ e'
  have ln : ∀ l b', p.new = some (l, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l b' e
    simp only [p, placeOne, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.new _ e'
  have side : ∀ (k l b' : Nat), (k, l, b') ∈ p.sides → 73 ≤ l ∧ l ≤ maxImage →
      Live (imageOf w (imageBase b') l) ∧ keyOf (imageOf w (imageBase b') l) = keyWords w p ∧
        ∀ i, i < 32 → (w (p.sb + i)).toNat < 256 := side_ok w p hk hl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hc.present with o | n
    · left
      simp only [Placed.oldImage, p, placeOne]
      cases e : c.old with
      | none => exact absurd e o
      | some l => simp [sideImage]
    · right
      simp only [Placed.newImage, p, placeOne]
      cases e : c.new with
      | none => exact absurd e n
      | some l => simp [sideImage]
  · intro x hx
    change sideImage w p.old = some x at hx
    match e : p.old, hx with
    | some (l, b'), hx =>
      simp only [sideImage, Option.some.injEq] at hx
      subst hx
      have s := side p.fo l b' (by simp [Placed.sides, e]) (lo l b' e)
      exact ⟨s.1, s.2.1⟩
  · intro x hx
    change sideImage w p.new = some x at hx
    match e : p.new, hx with
    | some (l, b'), hx =>
      simp only [sideImage, Option.some.injEq] at hx
      subst hx
      have s := side p.fn l b' (by simp [Placed.sides, e]) (ln l b' e)
      exact ⟨s.1, s.2.1⟩
  · change sideImage w p.old ≠ sideImage w p.new
    match eo : p.old, en : p.new, hd with
    | none, none, _ =>
      exfalso
      simp only [p, placeOne, Option.map_eq_none_iff] at eo en
      rcases hc.present with o | n
      · exact o eo
      · exact n en
    | none, some _, _ => simp [sideImage]
    | some _, none, _ => simp [sideImage]
    | some (l, bo), some (l', bn), hd =>
      simp only [sideImage, ne_eq, Option.some.injEq]
      by_cases ll : l = l'
      · subst ll
        have to := termRows_consts (by simpa [termAt, eo] using ho)
        have tn := termRows_consts (by simpa [termAt, en] using hn)
        have dj : 4 * c.diff < l := by
          simp only [p, placeOne, Option.map_eq_some_iff] at eo en
          obtain ⟨_, e1, q1⟩ := eo
          obtain ⟨_, e2, q2⟩ := en
          cases q1; cases q2
          exact hc.diff _ e1 e2
        have rows : ∀ r ∈ diffRows p, r.Sat w := hd
        simp only [diffRows, eo, en, ↓reduceIte] at rows
        exact differ_of w l bo bn c.diff dj to.1 tn.1 to.2 tn.2 _ rows
      · intro same
        have := congrArg List.length same
        rw [imageOf_length, imageOf_length] at this
        exact ll this
  · intro i hi
    rcases hc.present with o | n
    · cases e : c.old with
      | none => exact absurd e o
      | some l =>
        have e' : p.old = some (l, b) := by simp [p, placeOne, e]
        exact (side p.fo l b (by simp [Placed.sides, e']) (hc.old l e)).2.2 i hi
    · cases e : c.new with
      | none => exact absurd e n
      | some l =>
        have e' : p.new = some (l, b + sideWords c.old) := by simp [p, placeOne, e]
        exact (side p.fn l (b + sideWords c.old) (by simp [Placed.sides, e']) (hc.new l e)).2.2 i hi
  · intro i
    have a := termAt_sound w false acc p.old lo ho (fun y hy => hb y (List.mem_append_left _ hy)) i
    have a' := termAt_sound w true _ p.new ln hn (fun y hy => hb y (List.mem_append_right _ hy)) i
    simp only [Bool.false_eq_true, ↓reduceIte] at a a'
    change ((w (accAt (termAt true (termAt false acc p.old).2 p.new).2 i)).toNat % 65536 : Int) =
      (((w (accAt acc i)).toNat % 65536 : Int) + (latOpt (sideImage w p.new) i - latOpt (sideImage w p.old) i)) % 65536
    omega

/-! ## All changes -/

/-- Strictly increasing from each element to the next. -/
def Increasing : List Bytes → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ Increasing (y :: rest)

theorem keyWords_toNat (w : Nat → BitVec 64) (p : Placed) (hp : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256) :
    (keyWords w p).map UInt8.toNat = (List.range 32).map fun i => (w (p.sb + i)).toNat := by
  rw [keyWords, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (hp i (List.mem_range.1 hi))

theorem order_sound (w : Nat → BitVec 64) (p q : Placed) (hp : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256)
    (hq : ∀ i, i < 32 → (w (q.sb + i)).toNat < 256) (h : ∀ r ∈ orderRows p q, r.Sat w) :
    keyWords w p < keyWords w q := by
  simp only [orderRows, List.mem_append, List.mem_singleton] at h
  have chain := ltRows_sound w ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))) p.ob
    (by simp) (fun r hr => h r (.inl hr))
  have top := (eqLin_sat_iff w _ _).1 (h _ (.inr rfl))
  rw [eval_sr63, eval_const] at top
  rw [top] at chain
  have lt := chain.1 rfl
  simp only [List.map_map, Function.comp_def, eval_word] at lt
  apply lex_of_D_lt _ _ (by simp [keyWords])
  rw [keyWords_toNat w p hp, keyWords_toNat w q hq]
  exact lt

theorem stepRows_sound (w : Nat → BitVec 64) : ∀ (s : List Change) (b : Nat) (acc : Nat × Nat),
    (∀ c ∈ s, c.WF) → (∀ r ∈ (stepRows (place s b) acc).1, r.Sat w) →
    (∀ y ∈ stepInsts (place s b), InstSat w y) →
    (∀ p ∈ place s b, ChangeOk w p) ∧ Increasing ((place s b).map (keyWords w)) ∧
    ∀ i : Fin 1024, ((w (accAt (stepRows (place s b) acc).2 i)).toNat % 65536 : Int) =
      (((w (accAt acc i)).toNat % 65536 : Int) +
        ((place s b).map fun p => latOpt (p.newImage w) i - latOpt (p.oldImage w) i).sum) % 65536
  | [], b, acc, _, _, _ => by
    refine ⟨by simp [place], trivial, fun i => ?_⟩
    simp only [place, stepRows, List.map_nil, List.sum_nil]
    omega
  | c :: cs, b, acc, hwf, h, hb => by
    have hc := hwf c List.mem_cons_self
    simp only [place, stepRows, stepInsts, List.flatMap_cons, List.mem_append] at h hb ⊢
    have one := changeRows_sound w c hc _ b acc (fun r hr => h r (.inl (.inl hr)))
      (fun y hy => hb y (.inl (List.mem_append.1 hy)))
    have rest := stepRows_sound w cs (placeOne c (!cs.isEmpty) b).next
      (changeRows acc (placeOne c (!cs.isEmpty) b)).2
      (fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')) (fun r hr => h r (.inr hr))
      (fun y hy => hb y (.inr hy))
    refine ⟨?_, ?_, fun i => ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with e | e
      · subst e; exact one.1
      · exact rest.1 p e
    · cases cs with
      | nil => trivial
      | cons c' cs' =>
        simp only [place, List.map_cons] at rest h ⊢
        refine ⟨order_sound w _ _ one.1.bytes (rest.1 _ List.mem_cons_self).bytes
          (fun r hr => h r (.inl (.inr hr))), ?_⟩
        exact rest.2.1
    · rw [rest.2.2 i, one.2 i]
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ## The circuit of one bank -/

/-- The parent's lattice vector: the words after the bank hash region. -/
def parentAcc (i : Fin 1024) : Nat := BankSlab.bankWords + i.val

/-- The changes start after the parent vector. -/
def changesBase : Nat := BankSlab.bankWords + 1024

/-- The parent's vector as an accumulator: coordinate `i` at `parentAcc i`. -/
def parentAccA : Nat × Nat := (BankSlab.bankWords, 1)

theorem accAt_parentAccA (i : Fin 1024) : accAt parentAccA i = parentAcc i := by
  simp [accAt, parentAccA, parentAcc]

def stepCircuitRows (s : List Change) : List SlabAndRow × (Fin 1024 → Nat) :=
  let r := stepRows (place s changesBase) parentAccA
  (r.1, accAt r.2)

/-! ### The parent's vector, opened from the parent's bank hash

The 800 words after the changes hold a SHA-256 chain of 33 compressions over 2,080 bytes: 32
free bytes (the parent bank's inner hash), then `serialize` of the parent's vector. Its digest
words equal the first eight inner message words, the parent bank hash. This is the opening the
fold's Join performs before it closes a bank (`PanZk.Solana.FoldJoin`); with it a satisfying
trace's parent vector is the one the parent's bank hash commits to. -/

/-- The first word of the opening: the first word after the changes. -/
def openBase (s : List Change) : Nat := placeEnd s changesBase

/-- The opening chain from word `b`: its initial value, message word `j < 528`, and outputs. -/
def openIvAt (b i : Nat) : Nat := b + i
def openMsgAt (b j : Nat) : Nat := b + 8 + j
def openOutAt (b : Nat) : Nat := b + 536

def openRowsAt (b : Nat) : List SlabAndRow :=
  hashRows (openIvAt b) (openMsgAt b) 2080 33 ++ BankSlab.rawLinkRows parentAcc (openMsgAt b) ++
    (List.range 8).map fun j =>
      SlabAndRow.eqLin (wd (openOutAt b + 8 * 32 + j)) (wd (BankSlab.innerMsg 0 j))

/-- The opening's 33 SHA-256 compressions. -/
def openInstsAt (b : Nat) : List (List Nat × List Nat) :=
  chainInsts (openIvAt b) (openMsgAt b) (openOutAt b) 33

def openIv (s : List Change) (i : Nat) : Nat := openIvAt (openBase s) i
def openMsg (s : List Change) (j : Nat) : Nat := openMsgAt (openBase s) j
def openOut (s : List Change) : Nat := openOutAt (openBase s)
def openRows (s : List Change) : List SlabAndRow := openRowsAt (openBase s)
def openInsts (s : List Change) : List (List Nat × List Nat) := openInstsAt (openBase s)

/-! ### The byte links of a lattice vector as one uniform row block

`BankSlab.rawLinkRows acc mw` ties bytes `32 ..` of a SHA-256 message to the serialized vector:
one row per byte, four per message word. When the message words from word `8` advance by `1`
and the accumulator is `accAt A`, they are one template of four rows (`linkTemplate`: byte `e`
of message word `0` against coordinate `e / 2`'s byte `3 - e % 2`) at 512 strided positions. -/

def linkTemplate : List SlabAndRow :=
  (List.range 4).map fun e => PanZk.Passkey.Sha256Chain.linkByteRow 0 e (1 + e / 2) (3 - e % 2)

/-- The 2048 byte links of the vector `A` into message words from `m0`. -/
def linkBlock (A : Nat × Nat) (m0 : Nat) : UniformRowBlock :=
  ⟨512, 0, [.affine m0 1, .affine A.1 (2 * A.2), .affine (A.1 + A.2) (2 * A.2)], linkTemplate, []⟩

theorem linkByteRow_congr {v w : Nat → BitVec 64} {ia ib ia' ib' ka kb : Nat} (h1 : v ia = w ia')
    (h2 : v ib = w ib') (h : (PanZk.Passkey.Sha256Chain.linkByteRow ia ka ib kb).Sat v) :
    (PanZk.Passkey.Sha256Chain.linkByteRow ia' ka ib' kb).Sat w := by
  unfold SlabAndRow.Sat PanZk.Passkey.Sha256Chain.linkByteRow PanZk.Passkey.Sha256Slab.shr at *
  simp only [eval_xor, eval_shift, eval_const, eval_zero] at *
  rw [← h1, ← h2]; exact h

/-- **The block's rows give the byte links.** -/
theorem linkBlock_sound (A : Nat × Nat) (m0 : Nat) (mw : Nat → Nat) (hm : ∀ j, mw (8 + j) = m0 + j)
    (w : Nat → BitVec 64) (h : ∀ r ∈ (linkBlock A m0).unrollAnd, r.Sat w) :
    ∀ r ∈ BankSlab.rawLinkRows (accAt A) mw, r.Sat w := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  have hq := List.mem_range.1 hq
  let ρ := q / 4
  have hρ : ρ < 512 := by omega
  have t : (PanZk.Passkey.Sha256Chain.linkByteRow 0 (q % 4) (1 + q % 4 / 2) (3 - q % 4 % 2)).Sat
      ((linkBlock A m0).view ρ w) :=
    (Dsig.Compiler.SlabGadgets.UniformRowBlock.instAnd_sat _ ρ w _).1
      (h _ (List.mem_flatMap.2 ⟨ρ, List.mem_range.2 hρ, List.mem_map.2 ⟨_,
        List.mem_map.2 ⟨q % 4, List.mem_range.2 (by omega), rfl⟩, rfl⟩⟩))
  rw [show (32 + q) % 4 = q % 4 by omega, show 3 - q % 2 = 3 - q % 4 % 2 by omega]
  refine linkByteRow_congr ?_ ?_ t
  · simp only [UniformRowBlock.view, linkBlock, List.getElem?_cons_zero, BlockRef.value]
    rw [show (32 + q) / 4 = 8 + ρ by omega, hm, Nat.mul_one]
  · have e2 : q % 4 / 2 = 0 ∨ q % 4 / 2 = 1 := by omega
    rcases e2 with e2 | e2
    · simp only [UniformRowBlock.view, linkBlock, e2, Nat.add_zero, List.getElem?_cons_succ,
        List.getElem?_cons_zero, BlockRef.value, accAt]
      congr 1; rw [show q / 2 % 1024 = 2 * ρ by omega]; ac_rfl
    · simp only [UniformRowBlock.view, linkBlock, e2, List.getElem?_cons_succ,
        List.getElem?_cons_zero, BlockRef.value, accAt]
      congr 1; rw [show q / 2 % 1024 = 2 * ρ + 1 by omega, Nat.mul_add, Nat.mul_one]; ac_rfl

/-- The bank hash's rows other than its byte links. -/
def bankFixed : List SlabAndRow :=
  hashRows (BankSlab.ivWord 0) (BankSlab.innerMsg 0) 72 2 ++
    hashRows (BankSlab.ivWord 0) (BankSlab.outerMsg 0) 2080 33

theorem bankRows_sat (A : Nat × Nat) (w : Nat → BitVec 64) (hF : ∀ r ∈ bankFixed, r.Sat w)
    (hB : ∀ r ∈ (linkBlock A 56).unrollAnd, r.Sat w) : ∀ r ∈ BankSlab.bankRows (accAt A) 0, r.Sat w := by
  intro r hr
  simp only [BankSlab.bankRows, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact hF r (List.mem_append_left _ hr)
  · exact hF r (List.mem_append_right _ hr)
  · exact linkBlock_sound A 56 _ (fun j => by simp [BankSlab.outerMsg, BankSlab.innerOut]; omega) w hB r hr

/-- The parent opening's rows other than its byte links. -/
def openFixedAt (b : Nat) : List SlabAndRow :=
  hashRows (openIvAt b) (openMsgAt b) 2080 33 ++
    (List.range 8).map fun j => SlabAndRow.eqLin (wd (openOutAt b + 8 * 32 + j)) (wd (BankSlab.innerMsg 0 j))

theorem openRowsAt_sat (b : Nat) (w : Nat → BitVec 64) (hF : ∀ r ∈ openFixedAt b, r.Sat w)
    (hB : ∀ r ∈ (linkBlock parentAccA (b + 16)).unrollAnd, r.Sat w) : ∀ r ∈ openRowsAt b, r.Sat w := by
  intro r hr
  simp only [openRowsAt, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact hF r (List.mem_append_left _ hr)
  · have e : parentAcc = accAt parentAccA := funext fun i => (accAt_parentAccA i).symm
    rw [e] at hr
    exact linkBlock_sound parentAccA (b + 16) _ (fun j => by simp [openMsgAt]; omega) w hB r hr
  · exact hF r (List.mem_append_right _ hr)

/-- **An opening opens the parent.** On every trace satisfying the opening's rows and compressions
from word `b`, the parent bank hash (the first 32 bytes of the inner message) is SHA-256 of some
32 bytes and `serialize` of the parent's vector. -/
theorem openRowsAt_sound (b : Nat) (w : Nat → BitVec 64) (rows : ∀ r ∈ openRowsAt b, r.Sat w)
    (insts : ∀ x ∈ openInstsAt b, ShaSat w x) :
    ∃ x : Bytes, x.length = 32 ∧ (BankSlab.innerOf w 0).take 32 =
      PanZk.Passkey.sha256 (x ++ BankSlab.serialize (BankSlab.rawOf w parentAcc)) := by
  have hr : ∀ r ∈ hashRows (openIvAt b) (openMsgAt b) 2080 (32 + 1), r.Sat w := fun r hr =>
    rows r (List.mem_append_left _ (List.mem_append_left _ hr))
  have link : ∀ r ∈ BankSlab.rawLinkRows parentAcc (openMsgAt b), r.Sat w := fun r hr =>
    rows r (List.mem_append_left _ (List.mem_append_right _ hr))
  have opening := hash_sound w (openIvAt b) (openMsgAt b) (openOutAt b) 2080 32 (by decide) hr insts
  rw [BankSlab.rawLink_msg parentAcc (openMsgAt b) w link] at opening
  refine ⟨(msgBytes (openMsgAt b) (32 + 1) w).take 32, by rw [List.length_take, length_msgBytes]; decide, ?_⟩
  rw [opening]
  apply list_ext_getD
  · rw [List.length_take, BankSlab.innerOf, List.length_take, length_msgBytes, length_digestBytes]
    decide
  · intro p hp
    rw [List.length_take, BankSlab.innerOf, List.length_take, length_msgBytes] at hp
    have hp : p < 32 := by omega
    have e := (eqLin_sat_iff w _ _).1 (rows _ (List.mem_append_right _
      (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩)))
    rw [eval_word, eval_word] at e
    rw [getD_take _ _ _ hp, BankSlab.innerOf, getD_take _ _ _ (by omega),
      msgBytes_getD _ _ _ _ (by omega), digestBytes_getD _ _ hp]
    simp [outVec, vget, show p / 4 < 8 by omega, e]

/-- The bank of shape `s`: the AND rows, a `Blake3Arx.prog` block running every lattice term's
compressions and a `Sha256Arx.prog` block running the bank hash's and the parent opening's.
Public words: the 18 inner message words (parent bank hash, signature count, last blockhash) and
the 8 words of the bank hash. The two lattice vectors are witness words: the parent's is bound by
the opening, the child's by the bank hash. -/
def stepCircuit (s : List Change) : SlabArxCircuit where
  base :=
    { numWords := openBase s + 800
      pubIoWords := (List.range 18).map (BankSlab.innerMsg 0) ++
        (List.range 8).map (BankSlab.digestBase 0 + ·)
      andRows := stepFixed (place s changesBase) parentAccA ++ bankFixed ++ openFixedAt (openBase s)
      blocks := stepBlocks (place s changesBase) parentAccA ++
        [linkBlock (stepRows (place s changesBase) parentAccA).2 56, linkBlock parentAccA (openBase s + 16)] }
  arx := [⟨32, Blake3Arx.prog, stepInsts (place s changesBase)⟩,
    ⟨32, Dsig.Curves.Sha256Arx.prog, BankSlab.bankInsts 0 ++ openInsts s⟩]

/-- **What the emitted circuit of one bank says.** Every satisfying trace holds, for each change of
the shape, images that are live, share the change's address and differ; addresses increase
strictly; the child's coordinates are the parent's plus the lattice hash of every new image minus
that of every old one, modulo `2^16`; and the output is `SHA-256(SHA-256(inner) ‖ child vector)`. -/
theorem stepCircuit_sound (s : List Change) (hs : ∀ c ∈ s, c.WF) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) :
    (∀ p ∈ place s changesBase, ChangeOk w p) ∧
    Increasing ((place s changesBase).map (keyWords w)) ∧
    (∀ i : Fin 1024, ((w ((stepCircuitRows s).2 i)).toNat % 65536 : Int) =
      (((w (parentAcc i)).toNat % 65536 : Int) +
        ((place s changesBase).map fun p => latOpt (p.newImage w) i - latOpt (p.oldImage w) i).sum)
        % 65536) ∧
    PanZk.Passkey.digestBytes (BankSlab.digestOf 0 w) =
      PanZk.Passkey.sha256 (PanZk.Passkey.sha256 (BankSlab.innerOf w 0) ++
        BankSlab.serialize (BankSlab.rawOf w (stepCircuitRows s).2)) := by
  have rows : ∀ r ∈ (stepCircuit s).base.andRows, r.Sat w := fun r hr =>
    h.1.2.2.1 r (List.mem_append_right _ hr)
  have blks : ∀ b ∈ (stepCircuit s).base.blocks, ∀ r ∈ b.unrollAnd, r.Sat w := fun b hb r hr =>
    h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hr⟩))
  have st := stepRows_sound w s changesBase parentAccA hs
    (fun r hr => (stepRows_cov _ _ r hr).sat
      (fun x hx => rows x (List.mem_append_left _ (List.mem_append_left _ hx)))
      (fun b hb => blks b (List.mem_append_left _ hb)))
    (h.2 _ (List.mem_cons_self ..))
  exact ⟨st.1, st.2.1, fun i => by rw [← accAt_parentAccA]; exact st.2.2 i,
    BankSlab.bankRows_sound _ 0 w
      (bankRows_sat (stepRows (place s changesBase) parentAccA).2 w
        (fun r hr => rows r (List.mem_append_left _ (List.mem_append_right _ hr)))
        (blks _ (List.mem_append_right _ (List.mem_cons_self ..))))
      (fun x hx => (h.2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) x
        (List.mem_append_left _ hx))⟩

/-- **The circuit opens its parent.** On every satisfying trace the parent bank hash (the first 32
bytes of the inner message) is SHA-256 of some 32 bytes and `serialize` of the parent's vector:
the form of a bank hash, so the vector the changes are added to is the one that hash commits to. -/
theorem stepCircuit_opens (s : List Change) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (stepCircuit s).Sat pubIo w) :
    ∃ x : Bytes, x.length = 32 ∧ (BankSlab.innerOf w 0).take 32 =
      PanZk.Passkey.sha256 (x ++ BankSlab.serialize (BankSlab.rawOf w parentAcc)) := by
  exact openRowsAt_sound (openBase s) w
    (openRowsAt_sat _ w (fun r hr => h.1.2.2.1 r (List.mem_append_right _ (List.mem_append_right _ hr)))
      (fun r hr => h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_,
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hr⟩))))
    (fun x hx => (h.2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) x (List.mem_append_right _ hx))

end PanZk.Solana.BankStep
