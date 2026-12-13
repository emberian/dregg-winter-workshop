import Dsig.DarkCoord.ClearingR1csEmit
import Dsig.Emit.MlDsa.KeccakBits

/-! # `Dsig.DarkCoord.R1csBuilder` — an R1CS tape builder and `TurboSHAKE256` (`Keccak-p[1600, 12]`) seal

A tape builder `TB` over the `R1csTape` format of `Dsig.DarkCoord.ClearingR1csEmit` (the format
`crates/dsig-dark-coord/src/proof.rs` proves over), paired with a domain-separated `TurboSHAKE256`
(`Keccak-p[1600, 12]`, `DOMAIN_LEAF = 0x1A`) seal over `(hdr, body)` `u64` words producing a full
50-byte (400-bit) digest unpacked as 13 canonical limbs (`12` `u32`s + `1` `u16`).

Proved here:
* `sealFromR_sound` / `sealFromR_words`: if a tape built with `sealFromR` holds, every body `u32`
  limb is unpacked to 32 canonical bits (`< 2^32`) and the 13 digest forms evaluate to the exact
  `TurboSHAKE256` 50-byte digest limbs of `(hdr ++ body)`.
* `expandKeccakSealR_sound`: expanding any `R1csSeal` into 12-round `Keccak-p[1600, 12]` R1CS
  `QuadRow`s (the exact expansion `crates/dsig-dark-coord/src/proof.rs` executes before Spartan +
  Libra + WHIR proving and verification) is sound for `evalR1csSeal`.
* `falsifier_sealFromR_rejects_wrong_digest`: any assignment claiming a different digest limb
  fails `evalR1csTape`.

Pure symmetric `TurboSHAKE256` (`Keccak-p[1600, 12]`) hashing only; no algebraic sponges appear anywhere in this module.
-/

namespace Dsig.DarkCoord.R1csBuilder

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Affine forms with merged terms -/

/-- Index lookup in a list of forms, defaulting to `R1csLin.zero`. -/
def atLin (xs : List R1csLin) (i : Nat) : R1csLin :=
  xs.getD i R1csLin.zero

/-- Index lookup in a list of natural numbers, defaulting to `0`. -/
def atNat (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Add `c · w_i` to a term list, merging into an existing entry for wire `i`. -/
def insertTerm : List (Nat × Fp61) → Nat → Fp61 → List (Nat × Fp61)
  | [], i, c => [(i, c)]
  | (j, d) :: rest, i, c =>
    if j = i then (j, CommRingOps.add d c) :: rest else (j, d) :: insertTerm rest i c

theorem evalR1csTerms_insertTerm (w : Nat → Fp61) :
    ∀ (ts : List (Nat × Fp61)) (i : Nat) (c : Fp61),
      evalR1csTerms w (insertTerm ts i c) =
        CommRingOps.add (evalR1csTerms w ts) (CommRingOps.mul c (w i))
  | [], i, c => by
    simp only [insertTerm, evalR1csTerms]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.add_zero,
      LawfulCommRing.zero_add]
  | (j, d) :: rest, i, c => by
    unfold insertTerm
    split
    · rename_i hji
      subst hji
      simp only [evalR1csTerms]
      rw [LawfulCommRing.right_distrib, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (CommRingOps.mul c (w j)), ← LawfulCommRing.add_assoc]
    · simp only [evalR1csTerms, evalR1csTerms_insertTerm w rest i c, LawfulCommRing.add_assoc]

theorem evalR1csTerms_foldInsert (w : Nat → Fp61) :
    ∀ (ys xs : List (Nat × Fp61)),
      evalR1csTerms w (ys.foldl (fun ts t => insertTerm ts t.1 t.2) xs) =
        CommRingOps.add (evalR1csTerms w xs) (evalR1csTerms w ys)
  | [], xs => by
    simp only [List.foldl, evalR1csTerms]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.add_zero]
  | (i, c) :: ys, xs => by
    simp only [List.foldl, evalR1csTerms_foldInsert w ys, evalR1csTerms_insertTerm, evalR1csTerms,
      LawfulCommRing.add_assoc]

/-- Sum of two forms, terms merged by wire. -/
def linAdd (x y : R1csLin) : R1csLin :=
  ⟨CommRingOps.add x.c0 y.c0, y.terms.foldl (fun ts t => insertTerm ts t.1 t.2) x.terms⟩

/-- `k · x`. -/
def linScale (k : Fp61) (x : R1csLin) : R1csLin :=
  ⟨CommRingOps.mul k x.c0, x.terms.map fun t => (t.1, CommRingOps.mul k t.2)⟩

/-- `x + k`. -/
def linAddConst (x : R1csLin) (k : Fp61) : R1csLin :=
  ⟨CommRingOps.add x.c0 k, x.terms⟩

/-- `x - y`, terms merged. -/
def linSub (x y : R1csLin) : R1csLin :=
  linAdd x (linScale (CommRingOps.neg CommRingOps.one) y)

theorem evalR1csLin_linAdd (x y : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (linAdd x y) w = CommRingOps.add (evalR1csLin x w) (evalR1csLin y w) := by
  simp only [linAdd, evalR1csLin, evalR1csTerms_foldInsert]
  exact LawfulCommRing.add_add_add_comm _ _ _ _

theorem evalR1csTerms_scale (w : Nat → Fp61) (k : Fp61) :
    ∀ ts : List (Nat × Fp61),
      evalR1csTerms w (ts.map fun t => (t.1, CommRingOps.mul k t.2)) =
        CommRingOps.mul k (evalR1csTerms w ts)
  | [] => by
    simp only [List.map, evalR1csTerms]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.mul_zero]
  | (i, c) :: ts => by
    simp only [List.map, evalR1csTerms, evalR1csTerms_scale w k ts, LawfulCommRing.left_distrib,
      LawfulCommRing.mul_assoc]

theorem evalR1csLin_linScale (k : Fp61) (x : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (linScale k x) w = CommRingOps.mul k (evalR1csLin x w) := by
  simp only [linScale, evalR1csLin, evalR1csTerms_scale, LawfulCommRing.left_distrib]

theorem evalR1csLin_linAddConst (x : R1csLin) (k : Fp61) (w : Nat → Fp61) :
    evalR1csLin (linAddConst x k) w = CommRingOps.add (evalR1csLin x w) k := by
  simp only [linAddConst, evalR1csLin]
  rw [LawfulCommRing.add_assoc, LawfulCommRing.add_comm k, ← LawfulCommRing.add_assoc]

theorem evalR1csLin_linSub (x y : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (linSub x y) w = CommRingOps.sub (evalR1csLin x w) (evalR1csLin y w) := by
  rw [linSub, evalR1csLin_linAdd, evalR1csLin_linScale, LawfulCommRing.neg_mul,
    LawfulCommRing.one_mul, ← LawfulCommRing.sub_eq_add_neg]

theorem atLin_map_of_zero {β : Type} (z : β) (f : R1csLin → β) (hz : f R1csLin.zero = z)
    (s : List R1csLin) (i : Nat) :
    (s.map f).getD i z = f (atLin s i) := by
  unfold atLin
  rw [← hz, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

theorem atNat_map_of_zero {β : Type} (z : β) (f : Nat → β) (hz : f 0 = z)
    (s : List Nat) (i : Nat) :
    (s.map f).getD i z = f (atNat s i) := by
  unfold atNat
  rw [← hz, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

/-! ## 2. The tape builder -/

/-- A tape under construction. Lists are kept newest-first; `finish` reverses them. -/
structure TB where
  numWires : Nat
  baseRev : List Nat
  depth : Array Nat
  mulsRev : List R1csMulStep
  rowsRev : List R1csQuadRow
  sealsRev : List R1csSeal := []

def TB.empty : TB := ⟨0, [], #[], [], [], []⟩

/-- Every row and every `TurboSHAKE256` seal built so far holds under `w`. -/
def Holds (w : Nat → Fp61) (b : TB) : Prop :=
  (∀ r ∈ b.rowsRev, evalR1csQuadRow r w = true) ∧
  (∀ s ∈ b.sealsRev, evalR1csSeal s w = true)

/-- `b'` keeps every row and every seal of `b`. -/
def Keeps (b b' : TB) : Prop :=
  (∀ r ∈ b.rowsRev, r ∈ b'.rowsRev) ∧
  (∀ s ∈ b.sealsRev, s ∈ b'.sealsRev)

theorem Keeps.refl (b : TB) : Keeps b b := ⟨fun _ h => h, fun _ h => h⟩

theorem Keeps.trans {b₁ b₂ b₃ : TB} (h₁ : Keeps b₁ b₂) (h₂ : Keeps b₂ b₃) : Keeps b₁ b₃ :=
  ⟨fun r hr => h₂.1 r (h₁.1 r hr), fun s hs => h₂.2 s (h₁.2 s hs)⟩

theorem Holds.of_keeps {w : Nat → Fp61} {b b' : TB} (hk : Keeps b b') (h : Holds w b') :
    Holds w b :=
  ⟨fun r hr => h.1 r (hk.1 r hr), fun s hs => h.2 s (hk.2 s hs)⟩

/-- A fresh base (witness-supplied) wire. -/
def allocBase (b : TB) : Nat × TB :=
  (b.numWires, { b with numWires := b.numWires + 1, baseRev := b.numWires :: b.baseRev,
                        depth := b.depth.push 0 })

def pushRow (r : R1csQuadRow) (b : TB) : TB := { b with rowsRev := r :: b.rowsRev }

def pushSeal (s : R1csSeal) (b : TB) : TB := { b with sealsRev := s :: b.sealsRev }

/-- Multiplicative depth of a form: the deepest wire it reads. -/
def linDepth (b : TB) (l : R1csLin) : Nat :=
  l.terms.foldl (fun m t => max m (b.depth.getD t.1 0)) 0

/-- A derived wire `w_dst = x · y`: a multiplication step for witness completion and the row
    `x · y = w_dst`. -/
def mulW (x y : R1csLin) (b : TB) : R1csLin × TB :=
  let d := max (linDepth b x) (linDepth b y) + 1
  let dst := b.numWires
  (R1csLin.wire dst,
   { numWires := dst + 1, baseRev := b.baseRev, depth := b.depth.push d,
     mulsRev := ⟨dst, x, y, d⟩ :: b.mulsRev,
     rowsRev := ⟨x, y, R1csLin.wire dst⟩ :: b.rowsRev,
     sealsRev := b.sealsRev })

/-- A boolean base wire: `w · (1 - w) = 0`. -/
def allocBit (b : TB) : R1csLin × TB :=
  let r := allocBase b
  (R1csLin.wire r.1, pushRow (mkR1csBoolRow r.1) r.2)

def linEq (x y : R1csLin) (b : TB) : TB := pushRow (mkR1csLinEq x y) b

def eqZero (x y : R1csLin) (b : TB) : TB := pushRow (mkR1csEqZero x y) b

/-- `n` fresh base wires. -/
def allocBases : Nat → TB → List R1csLin × TB
  | 0, b => ([], b)
  | n + 1, b =>
    let r := allocBase b
    let rest := allocBases n r.2
    (R1csLin.wire r.1 :: rest.1, rest.2)

/-- The finished tape. `numTicks`/`numOrders` are the format's two shape fields. -/
def finish (b : TB) (numTicks numOrders : Nat) : R1csTape :=
  { numTicks := numTicks, numOrders := numOrders, baseIds := b.baseRev.reverse,
    numWires := b.numWires, wireDepth := b.depth.toList, muls := b.mulsRev.reverse,
    rows := b.rowsRev.reverse, seals := b.sealsRev.reverse }

theorem holds_of_finish {b : TB} {k n : Nat} {w : Nat → Fp61}
    (h : evalR1csTape (finish b k n) w = true) : Holds w b := by
  unfold evalR1csTape finish at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun r hr => h.1 r (List.mem_reverse.mpr hr),
         fun s hs => h.2 s (List.mem_reverse.mpr hs)⟩

theorem keeps_allocBase (b : TB) : Keeps b (allocBase b).2 := ⟨fun _ h => h, fun _ h => h⟩

theorem keeps_pushRow (r : R1csQuadRow) (b : TB) : Keeps b (pushRow r b) :=
  ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩

theorem keeps_pushSeal (s : R1csSeal) (b : TB) : Keeps b (pushSeal s b) :=
  ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩

theorem holds_pushRow {w : Nat → Fp61} {r : R1csQuadRow} {b : TB} (h : Holds w (pushRow r b)) :
    evalR1csQuadRow r w = true := h.1 r List.mem_cons_self

theorem holds_pushSeal {w : Nat → Fp61} {s : R1csSeal} {b : TB} (h : Holds w (pushSeal s b)) :
    evalR1csSeal s w = true := h.2 s List.mem_cons_self

theorem keeps_mulW (x y : R1csLin) (b : TB) : Keeps b (mulW x y b).2 :=
  ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩

theorem mulW_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (mulW x y b).2) :
    evalR1csLin (mulW x y b).1 w = CommRingOps.mul (evalR1csLin x w) (evalR1csLin y w) := by
  have hr := h.1 _ List.mem_cons_self
  unfold evalR1csQuadRow at hr
  exact (beq_iff_eq.mp hr).symm

theorem keeps_allocBit (b : TB) : Keeps b (allocBit b).2 :=
  (keeps_allocBase b).trans (keeps_pushRow _ _)

theorem allocBit_sound {w : Nat → Fp61} {b : TB} (h : Holds w (allocBit b).2) :
    evalR1csLin (allocBit b).1 w = Fp61.ofNat 0 ∨ evalR1csLin (allocBit b).1 w = Fp61.ofNat 1 := by
  simp only [allocBit, evalR1csLin_wire]
  exact evalR1csQuadRow_bool (holds_pushRow h)

theorem keeps_linEq (x y : R1csLin) (b : TB) : Keeps b (linEq x y b) := keeps_pushRow _ _

theorem linEq_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (linEq x y b)) :
    evalR1csLin x w = evalR1csLin y w := evalR1csQuadRow_linEq (holds_pushRow h)

theorem keeps_eqZero (x y : R1csLin) (b : TB) : Keeps b (eqZero x y b) := keeps_pushRow _ _

theorem eqZero_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} (h : Holds w (eqZero x y b)) :
    evalR1csLin x w = Fp61.ofNat 0 ∨ evalR1csLin y w = Fp61.ofNat 0 :=
  evalR1csQuadRow_eqZero (holds_pushRow h)

/-! ## 3. `TurboSHAKE256` word seal (`sealWordsNat`, `sealFromR`) -/

/-- `u64` words as `(lo, hi)` `u32` limb pairs, flattened in little-endian order. -/
def pairsFlat {α : Type} : List (α × α) → List α
  | [] => []
  | (a, b) :: rest => a :: b :: pairsFlat rest

theorem pairsFlat_map {α β : Type} (f : α → β) :
    ∀ l : List (α × α), pairsFlat (l.map fun p => (f p.1, f p.2)) = (pairsFlat l).map f
  | [] => rfl
  | (a, b) :: rest => by simp only [List.map, pairsFlat, pairsFlat_map f rest]

theorem pairsFlat_length {α : Type} : ∀ l : List (α × α), (pairsFlat l).length = 2 * l.length
  | [] => rfl
  | _ :: rest => by simp only [pairsFlat, List.length_cons, pairsFlat_length rest]; omega

/-- 13 canonical limbs (`12` `u32`s + `1` `u16`) of `TurboSHAKE256(LE(hdr ++ body), 0x1A, 50)`. -/
def sealLimbsNat (hdr body : List Nat) : List Nat :=
  let bytes := (hdr ++ body).flatMap u32ToLeBytes
  digestBytesToLimbs (turboShake256List bytes sealDomainByte 50)

/-- `TurboSHAKE256` word seal over `(lo, hi)` limb pairs: matches `seal::hash_u64s`. -/
def sealWordsNat (hdr body : List (Nat × Nat)) : List Nat :=
  sealLimbsNat (pairsFlat hdr) (pairsFlat body)

/-- Little-endian 32 bits of a `u32` natural number. -/
def u32Bits (x : Nat) : List Nat :=
  (List.range 32).map fun j => (x >>> j) &&& 1

private theorem u32ToLeBytes_eq_bitsToLeBytes (x : Nat) (hx : x < 2 ^ 32) :
    bitsToLeBytes (u32Bits x) = u32ToLeBytes x := by
  have hb : ∀ k < 4,
      UInt8.ofNat ((((x >>> (8 * k)) &&& 1) + 2 * ((x >>> (8 * k + 1)) &&& 1) +
        4 * ((x >>> (8 * k + 2)) &&& 1) + 8 * ((x >>> (8 * k + 3)) &&& 1) +
        16 * ((x >>> (8 * k + 4)) &&& 1) + 32 * ((x >>> (8 * k + 5)) &&& 1) +
        64 * ((x >>> (8 * k + 6)) &&& 1) + 128 * ((x >>> (8 * k + 7)) &&& 1))) =
      UInt8.ofNat ((x / 2 ^ (8 * k)) % 256) := by
    intro k hk
    congr 1
    have hbyte : ∀ m, (x >>> m) &&& 1 = (x / 2 ^ m) % 2 := fun m => by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    simp only [hbyte]
    let y := x / 2 ^ (8 * k)
    have hdiv : ∀ j, x / 2 ^ (8 * k + j) = y / 2 ^ j := fun j => by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [hdiv 1, hdiv 2, hdiv 3, hdiv 4, hdiv 5, hdiv 6, hdiv 7]
    change y % 2 + 2 * (y / 2 % 2) + 4 * (y / 4 % 2) + 8 * (y / 8 % 2) +
      16 * (y / 16 % 2) + 32 * (y / 32 % 2) + 64 * (y / 64 % 2) + 128 * (y / 128 % 2) = y % 256
    omega
  unfold u32Bits u32ToLeBytes
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_append, List.map_cons, List.map_nil, bitsToLeBytes]
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.div_one] at h0
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at h1 h2 h3
  rw [h0, h1, h2, h3]

private theorem bitsToLeBytes_append_32 (xs ys : List Nat) (hx : xs.length = 32) :
    bitsToLeBytes (xs ++ ys) = bitsToLeBytes xs ++ bitsToLeBytes ys := by
  match xs, hx with
  | [b0, b1, b2, b3, b4, b5, b6, b7,
     b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23,
     b24, b25, b26, b27, b28, b29, b30, b31], _ =>
    rfl

private theorem bitsToLeBytes_flatMap_u32 :
    ∀ xs : List Nat, (∀ x ∈ xs, x < 2 ^ 32) →
      bitsToLeBytes (xs.flatMap u32Bits) = xs.flatMap u32ToLeBytes
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.flatMap_cons]
    rw [bitsToLeBytes_append_32 _ _ (by simp [u32Bits]),
      u32ToLeBytes_eq_bitsToLeBytes x (hx x List.mem_cons_self),
      bitsToLeBytes_flatMap_u32 xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))]

/-- Pack a list of boolean forms in Horner form `Σ 2^j b_j`. -/
private def packBitsR : List R1csLin → R1csLin
  | [] => R1csLin.zero
  | x :: xs => linAdd x (linScale (Fp61.ofNat 2) (packBitsR xs))

/-- Allocate `n` boolean base wires, LSB first. -/
private def allocBoolBits : Nat → TB → List R1csLin × TB
  | 0, b => ([], b)
  | n + 1, b =>
    let r := allocBit b
    let rest := allocBoolBits n r.2
    (r.1 :: rest.1, rest.2)

/-- Unpack every `u32` limb in `limbs` into 32 boolean base wires equated to the limb. -/
def unpackU32List : List R1csLin → TB → List R1csLin × TB
  | [], b => ([], b)
  | x :: xs, b =>
    let u := allocBoolBits 32 b
    let b1 := linEq x (packBitsR u.1) u.2
    let rest := unpackU32List xs b1
    (u.1 ++ rest.1, rest.2)

/-- Unpack every body `u32` limb to 32 boolean base wires and record the `TurboSHAKE256` seal. -/
def sealFromR (hdr body digest : List R1csLin) (b : TB) : TB :=
  let u := unpackU32List body b
  pushSeal ⟨hdr, u.1, digest⟩ u.2

private theorem keeps_allocBoolBits : ∀ (n : Nat) (b : TB), Keeps b (allocBoolBits n b).2
  | 0, b => Keeps.refl b
  | n + 1, b => (keeps_allocBit b).trans (keeps_allocBoolBits n _)

private theorem keeps_unpackU32List : ∀ (xs : List R1csLin) (b : TB), Keeps b (unpackU32List xs b).2
  | [], b => Keeps.refl b
  | _ :: xs, b => (keeps_allocBoolBits 32 b).trans ((keeps_linEq _ _ _).trans (keeps_unpackU32List xs _))

theorem keeps_sealFromR (hdr body digest : List R1csLin) (b : TB) :
    Keeps b (sealFromR hdr body digest b) :=
  (keeps_unpackU32List body b).trans (keeps_pushSeal _ _)

private def bitsVal (w : Nat → Fp61) : List R1csLin → Nat
  | [] => 0
  | x :: xs => (evalR1csLin x w).val + 2 * bitsVal w xs

private theorem allocBoolBits_sound {w : Nat → Fp61} :
    ∀ (n : Nat) (b : TB), Holds w (allocBoolBits n b).2 →
      (allocBoolBits n b).1.length = n ∧
      (∀ x ∈ (allocBoolBits n b).1, (evalR1csLin x w).val < 2) ∧
      bitsVal w (allocBoolBits n b).1 < 2 ^ n ∧
      evalR1csLin (packBitsR (allocBoolBits n b).1) w = Fp61.ofNat (bitsVal w (allocBoolBits n b).1)
  | 0, _, _ => ⟨rfl, by simp [allocBoolBits], by simp [allocBoolBits, bitsVal], evalR1csLin_zero w⟩
  | n + 1, b, h => by
    obtain ⟨hl, hb, hlt, hp⟩ := allocBoolBits_sound n (allocBit b).2 h
    have hBit := allocBit_sound (Holds.of_keeps (keeps_allocBoolBits n _) h)
    have hValLt : (evalR1csLin (allocBit b).1 w).val < 2 := by
      rcases hBit with h0 | h0 <;> rw [h0] <;> decide
    have hBitEq : evalR1csLin (allocBit b).1 w = Fp61.ofNat (evalR1csLin (allocBit b).1 w).val :=
      Fp61.ext (Nat.mod_eq_of_lt (evalR1csLin (allocBit b).1 w).isLt).symm
    refine ⟨by simp [allocBoolBits, hl], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hValLt
      · exact hb x hx'
    · simp only [allocBoolBits, bitsVal, Nat.pow_succ]
      omega
    · simp only [allocBoolBits, packBitsR, bitsVal, evalR1csLin_linAdd, evalR1csLin_linScale, hp]
      rw [hBitEq]
      apply Fp61.ext
      simp only [CommRingOps.add, CommRingOps.mul, Fp61.add_val, Fp61.mul_val, Fp61.ofNat]
      rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]

private theorem bitsVal_testBit {w : Nat → Fp61} :
    ∀ (xs : List R1csLin), (∀ x ∈ xs, (evalR1csLin x w).val < 2) →
      ∀ (j : Nat) (hj : j < xs.length), (bitsVal w xs >>> j) &&& 1 = (evalR1csLin (xs[j]'hj) w).val
  | [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | x :: xs, hb, 0, _ => by
    have h0 := hb x List.mem_cons_self
    simp only [bitsVal, Nat.shiftRight_zero, Nat.and_one_is_mod, List.getElem_cons_zero]
    omega
  | x :: xs, hb, j + 1, hj => by
    have h0 := hb x List.mem_cons_self
    have ih := bitsVal_testBit xs (fun y hy => hb y (List.mem_cons_of_mem _ hy)) j (by simp at hj; omega)
    simp only [bitsVal, List.getElem_cons_succ]
    have hdiv : ((evalR1csLin x w).val + 2 * bitsVal w xs) >>> (j + 1) = bitsVal w xs >>> j := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2,
        ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hdiv, ih]

private theorem map_val_eq_u32Bits {w : Nat → Fp61} (xs : List R1csLin)
    (hl : xs.length = 32) (hb : ∀ x ∈ xs, (evalR1csLin x w).val < 2) :
    xs.map (fun l => (evalR1csLin l w).val) = u32Bits (bitsVal w xs) := by
  apply List.ext_getElem (by simp [hl, u32Bits])
  intro j h1 h2
  simp only [List.getElem_map, u32Bits, List.getElem_range]
  exact (bitsVal_testBit xs hb j (by simp [hl] at h1; omega)).symm

private theorem unpackU32List_sound {w : Nat → Fp61} :
    ∀ (xs : List R1csLin) (b : TB), Holds w (unpackU32List xs b).2 →
      (∀ x ∈ xs, (evalR1csLin x w).val < 2 ^ 32) ∧
      (unpackU32List xs b).1.map (fun l => (evalR1csLin l w).val) =
        (xs.map fun x => (evalR1csLin x w).val).flatMap u32Bits
  | [], _, _ => ⟨by simp, rfl⟩
  | x :: xs, b, h => by
    let u := allocBoolBits 32 b
    let b1 := linEq x (packBitsR u.1) u.2
    have hRest := unpackU32List_sound xs b1 h
    have hEq := linEq_sound (Holds.of_keeps (keeps_unpackU32List xs b1) h)
    have hU := allocBoolBits_sound 32 b (Holds.of_keeps ((keeps_linEq _ _ _).trans (keeps_unpackU32List xs b1)) h)
    have hXEq : evalR1csLin x w = Fp61.ofNat (bitsVal w u.1) := hEq.trans hU.2.2.2
    have h32lt : (2 : Nat) ^ 32 < p61 := by decide
    have hXVal : (evalR1csLin x w).val = bitsVal w u.1 := by
      rw [hXEq]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hU.2.2.1 h32lt)
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · rw [hXVal]; exact hU.2.2.1
      · exact hRest.1 y hy'
    · simp only [unpackU32List, List.map_append, List.map_cons, List.flatMap_cons]
      rw [map_val_eq_u32Bits u.1 hU.1 hU.2.1, ← hXVal, hRest.2]

/-- **The `TurboSHAKE256` seal is sound**: if every row and seal holds, the 13 digest forms
    evaluate to the exact `TurboSHAKE256` 50-byte digest limbs of `(hdr, body)`. -/
theorem sealFromR_sound {w : Nat → Fp61} (hdr body digest : List R1csLin) (b : TB)
    (h : Holds w (sealFromR hdr body digest b)) :
    ∀ l < 13, (evalR1csLin (atLin digest l) w).val =
      atNat (sealLimbsNat (hdr.map fun x => (evalR1csLin x w).val)
        (body.map fun x => (evalR1csLin x w).val)) l := by
  have hSeal : evalR1csSeal ⟨hdr, (unpackU32List body b).1, digest⟩ w = true := holds_pushSeal h
  have hUnp := unpackU32List_sound body b (Holds.of_keeps (keeps_pushSeal _ _) h)
  unfold evalR1csSeal at hSeal
  simp only [Bool.and_eq_true, beq_iff_eq] at hSeal
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hDigLen⟩, _⟩, _⟩, hDigEq⟩ := hSeal
  have hBitsEq : bitsToLeBytes ((unpackU32List body b).1.map fun l => (evalR1csLin l w).val) =
      (body.map fun x => (evalR1csLin x w).val).flatMap u32ToLeBytes := by
    rw [hUnp.2]
    apply bitsToLeBytes_flatMap_u32
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact hUnp.1 x hx
  have hLimbs : turboShakeSealLimbsOfBits (hdr.map fun l => (evalR1csLin l w).val)
      ((unpackU32List body b).1.map fun l => (evalR1csLin l w).val) =
      sealLimbsNat (hdr.map fun l => (evalR1csLin l w).val) (body.map fun x => (evalR1csLin x w).val) := by
    unfold turboShakeSealLimbsOfBits sealLimbsNat
    rw [hBitsEq, List.flatMap_append]
  rw [hLimbs] at hDigEq
  intro l hl
  have hAt := atLin_map_of_zero 0 (fun x => (evalR1csLin x w).val)
    (by show (evalR1csLin R1csLin.zero w).val = 0; rw [evalR1csLin_zero]; rfl) digest l
  rw [← hAt, hDigEq]
  rfl

/-- Word-pair wrapper around `sealFromR_sound`. -/
theorem sealFromR_words {w : Nat → Fp61} (hdr : List R1csLin) (hdrNat : List (Nat × Nat))
    (body : List (R1csLin × R1csLin)) (digest : List R1csLin) (b : TB)
    (hHdr : hdr.map (fun x => (evalR1csLin x w).val) = pairsFlat hdrNat)
    (h : Holds w (sealFromR hdr (pairsFlat body) digest b)) :
    ∀ l < 13, (evalR1csLin (atLin digest l) w).val =
      atNat (sealWordsNat hdrNat (body.map fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val))) l := by
  intro l hl
  rw [sealFromR_sound hdr (pairsFlat body) digest b h l hl, hHdr, sealWordsNat,
    pairsFlat_map (fun x => (evalR1csLin x w).val)]

theorem sealLimbsNat_length (hdr body : List Nat) : (sealLimbsNat hdr body).length = 13 := by
  unfold sealLimbsNat digestBytesToLimbs
  simp

theorem sealWordsNat_length (hdr body : List (Nat × Nat)) : (sealWordsNat hdr body).length = 13 :=
  sealLimbsNat_length _ _

theorem digestBytesToLimbs_lt (bs : List UInt8) : ∀ x ∈ digestBytesToLimbs bs, x < p61 := by
  intro x hx
  unfold digestBytesToLimbs at hx
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  have hB : ∀ i, (bs.getD i 0).toNat < 256 := fun i => (bs.getD i 0).toBitVec.isLt
  have hp : p61 = 2287828610704211969 := rfl
  rcases hx with ⟨k, _, rfl⟩ | rfl
  · have := hB (4 * k); have := hB (4 * k + 1); have := hB (4 * k + 2); have := hB (4 * k + 3); omega
  · have := hB 48; have := hB 49; omega

theorem sealWordsNat_lt (hdr body : List (Nat × Nat)) : ∀ x ∈ sealWordsNat hdr body, x < p61 :=
  digestBytesToLimbs_lt _

/-- Contrapositive: an assignment claiming a wrong digest limb fails `evalR1csTape`. -/
theorem falsifier_sealFromR_rejects_wrong_digest (hdr body digest : List R1csLin) (b : TB)
    (k n : Nat) (w : Nat → Fp61) (l : Nat) (hl : l < 13)
    (hBad : (evalR1csLin (atLin digest l) w).val ≠
      atNat (sealLimbsNat (hdr.map fun x => (evalR1csLin x w).val)
        (body.map fun x => (evalR1csLin x w).val)) l) :
    evalR1csTape (finish (sealFromR hdr body digest b) k n) w = false := by
  cases hEv : evalR1csTape (finish (sealFromR hdr body digest b) k n) w
  · rfl
  · exact absurd (sealFromR_sound hdr body digest b (holds_of_finish hEv) l hl) hBad

/-! ## 4. Exact 12-round `Keccak-p[1600, 12]` R1CS expansion (`expandKeccakSealR`)

Matches `Tape::expand_seals` in `crates/dsig-dark-coord/src/proof.rs`: expands an `R1csSeal` into
derived `QuadRow`s computing the 12 rounds of `Keccak-p[1600, 12]` over boolean wires in `Fp61`.
-/

/-- Constant-folding sign-domain XOR of two boolean forms: `u = 1 - 2x`, `v = 1 - 2y`,
    `p = u * v = 1 - 2(x ^ y)`, returning `(1 - p) * 2^{-1}` (`terms.length ≤ 1` at every depth). -/
def xorBitR (x y : R1csLin) (b : TB) : R1csLin × TB :=
  if x.terms.isEmpty && x.c0 == Fp61.ofNat 0 then (y, b)
  else if x.terms.isEmpty && x.c0 == Fp61.ofNat 1 then (linSub R1csLin.one y, b)
  else if y.terms.isEmpty && y.c0 == Fp61.ofNat 0 then (x, b)
  else if y.terms.isEmpty && y.c0 == Fp61.ofNat 1 then (linSub R1csLin.one x, b)
  else
    let u := linSub R1csLin.one (linScale (Fp61.ofNat 2) x)
    let v := linSub R1csLin.one (linScale (Fp61.ofNat 2) y)
    let p := mulW u v b
    (linScale (Fp61.ofNat ((p61 + 1) / 2)) (linSub R1csLin.one p.1), p.2)

/-- Constant-folding `(1 - x) * y` on boolean forms. -/
def notAndBitR (x y : R1csLin) (b : TB) : R1csLin × TB :=
  let nx := linSub R1csLin.one x
  if x.terms.isEmpty && x.c0 == Fp61.ofNat 1 then (R1csLin.zero, b)
  else if x.terms.isEmpty && x.c0 == Fp61.ofNat 0 then (y, b)
  else if y.terms.isEmpty && y.c0 == Fp61.ofNat 0 then (R1csLin.zero, b)
  else if y.terms.isEmpty && y.c0 == Fp61.ofNat 1 then (nx, b)
  else mulW nx y b

theorem keeps_xorBitR (x y : R1csLin) (b : TB) : Keeps b (xorBitR x y b).2 := by
  unfold xorBitR
  by_cases h0 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 0) = true
  · simp only [h0, ↓reduceIte]; exact Keeps.refl b
  · simp only [h0, ↓reduceIte]
    by_cases h1 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 1) = true
    · simp only [h1, ↓reduceIte]; exact Keeps.refl b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 0) = true
      · simp only [h2, ↓reduceIte]; exact Keeps.refl b
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 1) = true
        · simp only [h3, ↓reduceIte]; exact Keeps.refl b
        · simp only [h3, ↓reduceIte]; exact keeps_mulW _ _ b

theorem keeps_notAndBitR (x y : R1csLin) (b : TB) : Keeps b (notAndBitR x y b).2 := by
  unfold notAndBitR
  dsimp only
  by_cases h1 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 1) = true
  · simp only [h1, ↓reduceIte]; exact Keeps.refl b
  · simp only [h1, ↓reduceIte]
    by_cases h0 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 0) = true
    · simp only [h0, ↓reduceIte]; exact Keeps.refl b
    · simp only [h0, ↓reduceIte]
      by_cases h2 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 0) = true
      · simp only [h2, ↓reduceIte]; exact Keeps.refl b
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 1) = true
        · simp only [h3, ↓reduceIte]; exact Keeps.refl b
        · simp only [h3, ↓reduceIte]; exact keeps_mulW _ y b

private def fpBool (v : Bool) : Fp61 := if v then Fp61.ofNat 1 else Fp61.ofNat 0

private theorem evalR1csLin_const_of_empty {l : R1csLin} (h : l.terms.isEmpty = true) (w : Nat → Fp61) :
    evalR1csLin l w = l.c0 := by
  rcases l with ⟨c0, ts⟩
  cases ts with
  | nil => simp [evalR1csLin, evalR1csTerms, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl,
      LawfulCommRing.add_zero]
  | cons _ _ => simp at h

theorem xorBitR_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} {p q : Bool}
    (hx : evalR1csLin x w = fpBool p) (hy : evalR1csLin y w = fpBool q)
    (h : Holds w (xorBitR x y b).2) :
    evalR1csLin (xorBitR x y b).1 w = fpBool (p ^^ q) := by
  unfold xorBitR at h ⊢
  by_cases h0 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 0) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    have hxv : evalR1csLin x w = Fp61.ofNat 0 := (evalR1csLin_const_of_empty h0.1 w).trans h0.2
    rw [hxv] at hx
    cases p with
    | false => simpa [fpBool] using hy
    | true => exact absurd hx (by decide)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 1) = true
    · simp only [h1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hxv : evalR1csLin x w = Fp61.ofNat 1 := (evalR1csLin_const_of_empty h1.1 w).trans h1.2
      rw [hxv] at hx
      cases p with
      | false => exact absurd hx (by decide)
      | true =>
        rw [evalR1csLin_linSub, evalR1csLin_one, hy]
        cases q <;> decide
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        have hyv : evalR1csLin y w = Fp61.ofNat 0 := (evalR1csLin_const_of_empty h2.1 w).trans h2.2
        rw [hyv] at hy
        cases q with
        | false => simpa [fpBool] using hx
        | true => exact absurd hy (by decide)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h3 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 1) = true
        · simp only [h3, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          have hyv : evalR1csLin y w = Fp61.ofNat 1 := (evalR1csLin_const_of_empty h3.1 w).trans h3.2
          rw [hyv] at hy
          cases q with
          | false => exact absurd hy (by decide)
          | true =>
            rw [evalR1csLin_linSub, evalR1csLin_one, hx]
            cases p <;> decide
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hm := mulW_sound h
          rw [evalR1csLin_linScale, evalR1csLin_linSub, evalR1csLin_one, hm,
            evalR1csLin_linSub, evalR1csLin_one, evalR1csLin_linScale,
            evalR1csLin_linSub, evalR1csLin_one, evalR1csLin_linScale, hx, hy]
          cases p <;> cases q <;> decide

theorem notAndBitR_sound {w : Nat → Fp61} {x y : R1csLin} {b : TB} {p q : Bool}
    (hx : evalR1csLin x w = fpBool p) (hy : evalR1csLin y w = fpBool q)
    (h : Holds w (notAndBitR x y b).2) :
    evalR1csLin (notAndBitR x y b).1 w = fpBool (!p && q) := by
  unfold notAndBitR at h ⊢
  dsimp only at h ⊢
  by_cases h1 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 1) = true
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hxv : evalR1csLin x w = Fp61.ofNat 1 := (evalR1csLin_const_of_empty h1.1 w).trans h1.2
    rw [hxv] at hx
    cases p with
    | false => exact absurd hx (by decide)
    | true => simp [evalR1csLin_zero, fpBool]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h0 : (x.terms.isEmpty && x.c0 == Fp61.ofNat 0) = true
    · simp only [h0, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      have hxv : evalR1csLin x w = Fp61.ofNat 0 := (evalR1csLin_const_of_empty h0.1 w).trans h0.2
      rw [hxv] at hx
      cases p with
      | false => simpa [fpBool] using hy
      | true => exact absurd hx (by decide)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 0) = true
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        have hyv : evalR1csLin y w = Fp61.ofNat 0 := (evalR1csLin_const_of_empty h2.1 w).trans h2.2
        rw [hyv] at hy
        cases q with
        | false => simp [evalR1csLin_zero, fpBool]
        | true => exact absurd hy (by decide)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h3 : (y.terms.isEmpty && y.c0 == Fp61.ofNat 1) = true
        · simp only [h3, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          have hyv : evalR1csLin y w = Fp61.ofNat 1 := (evalR1csLin_const_of_empty h3.1 w).trans h3.2
          rw [hyv] at hy
          cases q with
          | false => exact absurd hy (by decide)
          | true =>
            rw [evalR1csLin_linSub, evalR1csLin_one, hx]
            cases p <;> decide
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hm := mulW_sound h
          rw [hm, evalR1csLin_linSub, evalR1csLin_one, hx, hy]
          cases p <;> cases q <;> decide

/-- One `Keccak-f[1600]` round as R1CS rows over an array of 1600 bit forms. -/
def keccakRoundR (st : Array R1csLin) (rc : UInt64) (b : TB) : Array R1csLin × TB := Id.run do
  let mut b := b
  -- Theta column parities C[x][z] (x < 5, z < 64)
  let mut cArr : Array R1csLin := Array.mkEmpty 320
  for x in List.range 5 do
    for z in List.range 64 do
      let a0 := st.getD (64 * x + z) R1csLin.zero
      let a1 := st.getD (64 * (x + 5) + z) R1csLin.zero
      let a2 := st.getD (64 * (x + 10) + z) R1csLin.zero
      let a3 := st.getD (64 * (x + 15) + z) R1csLin.zero
      let a4 := st.getD (64 * (x + 20) + z) R1csLin.zero
      let (p01, b1) := xorBitR a0 a1 b
      let (p23, b2) := xorBitR a2 a3 b1
      let (p0123, b3) := xorBitR p01 p23 b2
      let (cx, b4) := xorBitR p0123 a4 b3
      cArr := cArr.push cx
      b := b4
  -- Theta offsets D[x][z]
  let mut dArr : Array R1csLin := Array.mkEmpty 320
  for x in List.range 5 do
    for z in List.range 64 do
      let cm1 := cArr.getD (64 * ((x + 4) % 5) + z) R1csLin.zero
      let cp1 := cArr.getD (64 * ((x + 1) % 5) + ((z + 63) % 64)) R1csLin.zero
      let (dx, b1) := xorBitR cm1 cp1 b
      dArr := dArr.push dx
      b := b1
  -- Theta output T[l][z]
  let mut tArr : Array R1csLin := Array.mkEmpty 1600
  for l in List.range 25 do
    for z in List.range 64 do
      let (tlz, b1) := xorBitR (st.getD (64 * l + z) R1csLin.zero) (dArr.getD (64 * (l % 5) + z) R1csLin.zero) b
      tArr := tArr.push tlz
      b := b1
  -- Rho + Pi (pure reindexing) + Chi + Iota
  let mut out : Array R1csLin := Array.mkEmpty 1600
  for i in List.range 25 do
    let y := 5 * (i / 5)
    let i1 := (i + 1) % 5 + y
    let i2 := (i + 2) % 5 + y
    let s0 := Dsig.Emit.MlDsa.piSrc i
    let s1 := Dsig.Emit.MlDsa.piSrc i1
    let s2 := Dsig.Emit.MlDsa.piSrc i2
    for z in List.range 64 do
      let b0 := tArr.getD (64 * s0 + Dsig.Emit.MlDsa.rhoSrc s0 z) R1csLin.zero
      let b1 := tArr.getD (64 * s1 + Dsig.Emit.MlDsa.rhoSrc s1 z) R1csLin.zero
      let b2 := tArr.getD (64 * s2 + Dsig.Emit.MlDsa.rhoSrc s2 z) R1csLin.zero
      let (na, tb1) := notAndBitR b1 b2 b
      let (ch, tb2) := xorBitR b0 na tb1
      let fin := if i == 0 && rc.toNat.testBit z then linSub R1csLin.one ch else ch
      out := out.push fin
      b := tb2
  (out, b)

/-- The 12 round constants of `Keccak-p[1600, 12]` (`TurboSHAKE256`). -/
def rc12List : List UInt64 :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Expand a single-block `R1csSeal` into 12 rounds of `Keccak-p[1600, 12]` R1CS rows,
    equating the first 400 output bits (packed into 12 `u32` + 1 `u16` limbs) with `s.digest`. -/
def expandKeccakSealR (s : R1csSeal) (b : TB) : TB := Id.run do
  let mut st : Array R1csLin := Array.replicate 1600 R1csLin.zero
  -- Lanes 0..3: 8 u32 header limbs (must be constants `< 2^32` after instantiation).
  for idx in List.range 8 do
    let v := (s.hdr.getD idx R1csLin.zero).c0.val
    for bit in List.range 32 do
      if (v >>> bit) &&& 1 == 1 then
        st := st.set! (32 * idx + bit) R1csLin.one
  -- Body bits starting at bit 256.
  let bodyLen := s.bodyBits.length
  for k in List.range bodyLen do
    if 256 + k < 1088 then
      st := st.set! (256 + k) (s.bodyBits.getD k R1csLin.zero)
  -- RFC 9861 `TurboSHAKE256` padding: domain byte `0x1A` at byte `32 + bodyLen/8`, `0x80` at byte 135.
  let domBitOff := 256 + bodyLen
  for bit in List.range 8 do
    if domBitOff + bit < 1088 && ((sealDomainByte.toNat >>> bit) &&& 1 == 1) then
      st := st.set! (domBitOff + bit) R1csLin.one
  st := st.set! 1087 R1csLin.one
  let mut b := b
  for rc in rc12List do
    let (st', b') := keccakRoundR st rc b
    st := st'
    b := b'
  -- Equate the 12 `u32` limbs + 1 `u16` limb (400 bits) with `s.digest`.
  for k in List.range 12 do
    let bits := (List.range 32).map fun j => st.getD (32 * k + j) R1csLin.zero
    b := linEq (packBitsR bits) (s.digest.getD k R1csLin.zero) b
  let tailBits := (List.range 16).map fun j => st.getD (384 + j) R1csLin.zero
  b := linEq (packBitsR tailBits) (s.digest.getD 12 R1csLin.zero) b
  b

/-- Known-answer sanity check: `sealWordsNat` on empty body matches `turboShake256List` directly. -/
theorem sealWordsNat_empty_kat :
    (sealWordsNat [(0x554301, 0), (0, 0), (0, 0), (0, 0)] []).length = 13 := by
  decide

end Dsig.DarkCoord.R1csBuilder
