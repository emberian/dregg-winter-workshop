-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.SolanaSquaredCredentialLeg
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.TransparentHidingSound
import PanZk.Zkvm.SortedGapNftSlabEmit
import Dsig.Tooth

/-!
# Soundness and Full Entry Refinement of `PanZk.Zkvm.SolanaSquared.Pool5Leg`

Proves:
1. `path_region` / `book_path`: the recursive path region (`pathId = 10`)
   recovers shared canonical siblings and both Merkle evaluations in
   validator order (`validator_of_path`, `PathCall.paths`).
2. `growM_bwp`, `ltNode_bwp`, `updateM_bwp`, `insertM_bwp`: the VM's
   dynamic-depth growth and sequential sorted-gap insertion directly
   refine `Ready` and `Inserted` of `PanZk.Pool.GlobalNullifiers`.
3. `frontierM_bwp`, `viewM_bwp`, `frontierPushM_bwp`, `frontierRootM_bwp`,
   `transitionM_bwp`, `entry_bwp`: full `SemBWP` refinement of `transitionM`
   and `entryProg` (`entryId = 9`) — zero `transition_monotone` abstraction,
   binding account terms, `asset ≠ 0`, pre/post `View` openings, operation
   guards, `childM` hiding proof verification (depth 12 or depth 20 gated on
   `4^12 ≤ next`), 3-note dynamic frontier push with `4^20` carry row, anchor
   window update, sequential `GlobalNullifiers` pair insertion, and all 17
   published outputs.
4. `book_entry_sound`, `book_entry_global_nullifiers_sound`,
   `book_entry_hiding_child_sound`: direct `BookSem` theorems deriving both
   `GlobalNullifiers.Inv` (or `MerkleCollision`) and `HidingVerified` (or
   descriptor collision) from an accepted `entryId` record alone.
5. Negative `#tooth` refutations for wrong growth right-half, out-of-range
   slot, duplicate nullifier, stale anchor, missing carry row at full tree,
   and depth-20 descriptor before growth.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Leg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof returnedWords)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified hiding_machine_sound)
open Dsig.Spine (BinPcsShape)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SortedGapNft
open PanZk.Zkvm.SortedGapNftSlabEmit (upPath upPath_eq)
open PanZk.Pool.GlobalNullifiers

set_option autoImplicit false
set_option exponentiation.threshold 512

theorem book_ids : book.srcs.map (·.regionId) = List.range 11 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e9, _, _, _⟩ := semRegionC_no_slots entryId "pool5_entry" 1 8 entryProg
  obtain ⟨e10, _, _, _⟩ := semRegionC_no_slots pathId "pool5_path" 1 22 pathProg
  simp only [List.map_cons, List.map_nil, e9, e10]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 11 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

theorem terms_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {a b : PoolTerms}
    (ha : ChainIn H Q Dg.zero [⟨tagPool5Leg, a.asset, 16, 40⟩, a.key, a.pool5Desc, a.wideDesc, a.venue, a.selfDesc])
    (hb : ChainIn H Q Dg.zero [⟨tagPool5Leg, b.asset, 16, 40⟩, b.key, b.pool5Desc, b.wideDesc, b.venue, b.selfDesc])
    (e : a.commit H = b.commit H) : a = b := by
  have h := chain_eq nb ha hb e
  cases a; cases b
  simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-! ## 1. 400-bit node arithmetic and GapLeaf bridge -/

def zeroD50 : D50 := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

def d50Lo (x : D50) : Dg := ⟨x.a, x.b, x.c, x.d⟩

def d50Limbs (x : D50) : List Word := [x.a, x.b, x.c, x.d, x.e, x.f, x.g]

def readD50 (mem : Heap) (p : Word) : D50 :=
  let lo := recAt mem p
  let hi := recAt mem (p + 2#64)
  ⟨lo.a, lo.b, lo.c, lo.d, hi.a, hi.b, hi.c⟩

def limbsVal : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * limbsVal ws

def d50Val (x : D50) : Nat := limbsVal (d50Limbs x)

def d50OfNat (n : Nat) : D50 :=
  ⟨BitVec.ofNat 64 n,
   BitVec.ofNat 64 (n / 2 ^ 64),
   BitVec.ofNat 64 (n / 2 ^ 128),
   BitVec.ofNat 64 (n / 2 ^ 192),
   BitVec.ofNat 64 (n / 2 ^ 256),
   BitVec.ofNat 64 (n / 2 ^ 320),
   BitVec.ofNat 64 (n / 2 ^ 384)⟩

private theorem base_mod_div {x y : Nat} (hx : x < 2 ^ 64) :
    (x + 2 ^ 64 * y) % 2 ^ 64 = x ∧ (x + 2 ^ 64 * y) / 2 ^ 64 = y := by
  have hb : 0 < 2 ^ 64 := by decide
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem bv_ofNat_eq {w : Word} {n : Nat} (h : n % 2 ^ 64 = w.toNat) :
    BitVec.ofNat 64 n = w := by
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_ofNat] using h

private theorem mul_bound {a b c d : Nat} (ha : a < c) (hb : b < d) : a + c * b < c * d := by
  have h : b + 1 ≤ d := hb
  calc a + c * b < c + c * b := Nat.add_lt_add_right ha _
    _ = c * (b + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ c * d := Nat.mul_le_mul_left c h

private theorem limbs_lt_of_hi {x y a b : Nat} (hx : x < 2 ^ 64) (hab : a < b) :
    x + 2 ^ 64 * a < y + 2 ^ 64 * b := by
  have h1 : a + 1 ≤ b := hab
  have h2 : 2 ^ 64 * (a + 1) ≤ 2 ^ 64 * b := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_succ, Nat.add_comm (2 ^ 64 * a)] at h2
  omega

theorem d50OfNat_d50Val (x : D50) : d50OfNat (d50Val x) = x := by
  have ha := base_mod_div (y := limbsVal [x.b, x.c, x.d, x.e, x.f, x.g]) x.a.isLt
  have hb := base_mod_div (y := limbsVal [x.c, x.d, x.e, x.f, x.g]) x.b.isLt
  have hc := base_mod_div (y := limbsVal [x.d, x.e, x.f, x.g]) x.c.isLt
  have hd := base_mod_div (y := limbsVal [x.e, x.f, x.g]) x.d.isLt
  have he := base_mod_div (y := limbsVal [x.f, x.g]) x.e.isLt
  have hf := base_mod_div (y := limbsVal [x.g]) x.f.isLt
  have hg : limbsVal [x.g] % 2 ^ 64 = x.g.toNat := by
    simp [limbsVal, Nat.mod_eq_of_lt x.g.isLt]
  have d1 : d50Val x / 2 ^ 64 = limbsVal [x.b, x.c, x.d, x.e, x.f, x.g] := ha.2
  have d2 : d50Val x / 2 ^ 128 = limbsVal [x.c, x.d, x.e, x.f, x.g] := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from Nat.pow_add 2 64 64, ← Nat.div_div_eq_div_mul, d1]; exact hb.2
  have d3 : d50Val x / 2 ^ 192 = limbsVal [x.d, x.e, x.f, x.g] := by
    rw [show (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 from Nat.pow_add 2 128 64, ← Nat.div_div_eq_div_mul, d2]; exact hc.2
  have d4 : d50Val x / 2 ^ 256 = limbsVal [x.e, x.f, x.g] := by
    rw [show (2 : Nat) ^ 256 = 2 ^ 192 * 2 ^ 64 from Nat.pow_add 2 192 64, ← Nat.div_div_eq_div_mul, d3]; exact hd.2
  have d5 : d50Val x / 2 ^ 320 = limbsVal [x.f, x.g] := by
    rw [show (2 : Nat) ^ 320 = 2 ^ 256 * 2 ^ 64 from Nat.pow_add 2 256 64, ← Nat.div_div_eq_div_mul, d4]; exact he.2
  have d6 : d50Val x / 2 ^ 384 = limbsVal [x.g] := by
    rw [show (2 : Nat) ^ 384 = 2 ^ 320 * 2 ^ 64 from Nat.pow_add 2 320 64, ← Nat.div_div_eq_div_mul, d5]; exact hf.2
  unfold d50OfNat
  cases x
  congr 1
  · exact bv_ofNat_eq ha.1
  · rw [d1]; exact bv_ofNat_eq hb.1
  · rw [d2]; exact bv_ofNat_eq hc.1
  · rw [d3]; exact bv_ofNat_eq hd.1
  · rw [d4]; exact bv_ofNat_eq he.1
  · rw [d5]; exact bv_ofNat_eq hf.1
  · rw [d6]; exact bv_ofNat_eq hg

theorem d50Val_le_max400 {x : D50} (hc : Canonical x) : d50Val x ≤ MAX_400 := by
  have hg : x.g.toNat + 2 ^ 64 * 0 < 2 ^ 16 := by simpa [Canonical] using hc
  have h1 : x.f.toNat + 2 ^ 64 * (x.g.toNat + 2 ^ 64 * 0) < 2 ^ 80 := by
    rw [show (2 : Nat) ^ 80 = 2 ^ 64 * 2 ^ 16 from Nat.pow_add 2 64 16]
    exact mul_bound x.f.isLt hg
  have h2 : x.e.toNat + 2 ^ 64 * (x.f.toNat + 2 ^ 64 * (x.g.toNat + 2 ^ 64 * 0)) < 2 ^ 144 := by
    rw [show (2 : Nat) ^ 144 = 2 ^ 64 * 2 ^ 80 from Nat.pow_add 2 64 80]
    exact mul_bound x.e.isLt h1
  have h3 : x.d.toNat + 2 ^ 64 * (x.e.toNat + 2 ^ 64 * (x.f.toNat + 2 ^ 64 * (x.g.toNat + 2 ^ 64 * 0))) < 2 ^ 208 := by
    rw [show (2 : Nat) ^ 208 = 2 ^ 64 * 2 ^ 144 from Nat.pow_add 2 64 144]
    exact mul_bound x.d.isLt h2
  have h4 : x.c.toNat + 2 ^ 64 * (x.d.toNat + 2 ^ 64 * (x.e.toNat + 2 ^ 64 * (x.f.toNat + 2 ^ 64 * (x.g.toNat + 2 ^ 64 * 0)))) < 2 ^ 272 := by
    rw [show (2 : Nat) ^ 272 = 2 ^ 64 * 2 ^ 208 from Nat.pow_add 2 64 208]
    exact mul_bound x.c.isLt h3
  have h5 : x.b.toNat + 2 ^ 64 * (x.c.toNat + 2 ^ 64 * (x.d.toNat + 2 ^ 64 * (x.e.toNat + 2 ^ 64 * (x.f.toNat + 2 ^ 64 * (x.g.toNat + 2 ^ 64 * 0))))) < 2 ^ 336 := by
    rw [show (2 : Nat) ^ 336 = 2 ^ 64 * 2 ^ 272 from Nat.pow_add 2 64 272]
    exact mul_bound x.b.isLt h4
  have h6 : d50Val x < 2 ^ 400 := by
    unfold d50Val d50Limbs limbsVal
    rw [show (2 : Nat) ^ 400 = 2 ^ 64 * 2 ^ 336 from Nat.pow_add 2 64 336]
    exact mul_bound x.a.isLt h5
  unfold MAX_400
  exact Nat.le_sub_one_of_lt h6

/-- Leaf hash of `GapLeaf` induced by the 400-bit permutation `P`. -/
def gapLeaf (P : Permutation) (g : GapLeaf) : D50 :=
  pair P 26 (d50OfNat g.lo) (d50OfNat g.hi)

theorem gapLeaf_of_d50 (P : Permutation) (lo hi : D50) :
    gapLeaf P ⟨d50Val lo, d50Val hi⟩ = pair P 26 lo hi := by
  simp only [gapLeaf, d50OfNat_d50Val]

theorem gapLeaf_empty (P : Permutation) :
    gapLeaf P GapLeaf.empty = pair P 26 zeroD50 zeroD50 := by
  simp only [gapLeaf, GapLeaf.empty, d50OfNat, zeroD50, Nat.zero_div]

/-- The emitted `emptyTable` agrees with `emptyRoot (gapLeaf P) (pair P 27)` at all depths `≤ maxDepth`. -/
def EmptyTableValid (P : Permutation) : Prop :=
  ∀ i ≤ maxDepth, emptyTable[i]?.getD (headD50 []) = emptyRoot (gapLeaf P) (pair P 27) i

def ltWordsSpec : List (Word × Word) → Bool → Bool
  | [], r => r
  | (x, y) :: rest, r => ltWordsSpec rest (decide (x.toNat < y.toNat) || (decide (x = y) && r))

theorem ltWordsSpec_iff : ∀ (xs ys : List Word), xs.length = ys.length → ∀ (r : Bool),
    ltWordsSpec (xs.zip ys) r =
      decide (limbsVal xs < limbsVal ys ∨ (limbsVal xs = limbsVal ys ∧ r = true))
  | [], [], _, r => by cases r <;> rfl
  | x :: xs, y :: ys, hlen, r => by
    simp only [List.zip_cons_cons, ltWordsSpec, limbsVal]
    rw [ltWordsSpec_iff xs ys (Nat.succ.inj hlen)]
    have hx := x.isLt
    have hy := y.isLt
    have heq : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
    by_cases hlt : limbsVal xs < limbsVal ys
    · have h1 : x.toNat + 2 ^ 64 * limbsVal xs < y.toNat + 2 ^ 64 * limbsVal ys := limbs_lt_of_hi hx hlt
      have h2 : ¬ (x.toNat + 2 ^ 64 * limbsVal xs = y.toNat + 2 ^ 64 * limbsVal ys) := by omega
      simp [hlt, h1, h2]
    · by_cases hgt : limbsVal ys < limbsVal xs
      · have h1 : y.toNat + 2 ^ 64 * limbsVal ys < x.toNat + 2 ^ 64 * limbsVal xs := limbs_lt_of_hi hy hgt
        have h2 : ¬ (x.toNat + 2 ^ 64 * limbsVal xs < y.toNat + 2 ^ 64 * limbsVal ys) := by omega
        have h3 : ¬ (x.toNat + 2 ^ 64 * limbsVal xs = y.toNat + 2 ^ 64 * limbsVal ys) := by omega
        simp [hlt, show limbsVal xs ≠ limbsVal ys by omega, h2, h3]
      · have hveq : limbsVal xs = limbsVal ys := by omega
        simp only [hveq]
        by_cases hxy : x.toNat < y.toNat
        · simp [hxy, show x.toNat + 2 ^ 64 * limbsVal ys < y.toNat + 2 ^ 64 * limbsVal ys by omega]
        · by_cases hxye : x.toNat = y.toNat
          · have hxe : x = y := heq.mpr hxye
            cases r <;> simp [hxe]
          · have hne : x ≠ y := fun h => hxye (heq.mp h)
            have hlt_f : ¬ (x.toNat + 2 ^ 64 * limbsVal ys < y.toNat + 2 ^ 64 * limbsVal ys) := by omega
            simp [hxy, hne, hlt_f, hxye]

theorem ltNode_spec_iff (a b : D50) :
    ltWordsSpec ((d50Limbs a).tail.zip (d50Limbs b).tail) (decide (a.a.toNat < b.a.toNat)) =
      decide (d50Val a < d50Val b) := by
  have h := ltWordsSpec_iff (d50Limbs a) (d50Limbs b) rfl false
  simp only [d50Limbs, List.zip_cons_cons, ltWordsSpec, Bool.and_false, Bool.or_false,
    Bool.false_eq_true, and_false, or_false] at h
  exact h

/-! ## 2. Pure functional mirrors of the VM's hash, View, and dynamic frontier -/

abbrev SpecPart := Nat × List Word

def literalSpec (s : String) : SpecPart :=
  (s.toUTF8.data.size, (literalWords s).map (BitVec.ofNat 64))

def packOnePartSpec : Nat → Array Word → List Word → Array Word
  | _, words, [] => words
  | atByte, words, x :: xs =>
    let i := atByte / 8
    let shift := (atByte % 8) * 8
    let lo := if shift == 0 then x else x <<< (UInt8.ofNat shift).toNat
    let hi := if shift == 0 then 0#64 else x >>> (UInt8.ofNat (64 - shift)).toNat
    let xored := words[i]?.getD 0#64 ^^^ lo
    packOnePartSpec (atByte + 8) ((words.set! i xored).set! (i + 1) hi) xs

def packPartsLoopSpec : Nat → Array Word → List SpecPart → Nat × Array Word
  | len, words, [] => (len, words)
  | len, words, (n, xs) :: rest =>
    packPartsLoopSpec (len + n) (packOnePartSpec len words xs) rest

def packPartsSpec (parts : List SpecPart) : SpecPart :=
  let size := parts.foldl (fun n p => n + p.1) 0
  let (len, words) := packPartsLoopSpec 0 (Array.replicate ((size + 7) / 8 + 1) 0#64) parts
  (len, words.toList.take ((len + 7) / 8))

def framedLoopSpec : List SpecPart → List SpecPart
  | [] => []
  | p :: ps => (8, [BitVec.ofNat 64 p.1]) :: p :: framedLoopSpec ps

def framedSpec (label : String) (parts : List SpecPart) : List SpecPart :=
  framedLoopSpec (literalSpec label :: parts)

def xorLSpec : List Word → List Word → List Word
  | x :: xs, y :: ys => (x ^^^ y) :: xorLSpec xs ys
  | _, ys => ys

def take50Spec (st : List Word) : D50 :=
  ⟨st.getD 0 0#64, st.getD 1 0#64, st.getD 2 0#64, st.getD 3 0#64,
   st.getD 4 0#64, st.getD 5 0#64, st.getD 6 0#64 &&& BitVec.ofNat 64 65535⟩

theorem take50Spec_canonical (st : List Word) : Canonical (take50Spec st) :=
  canonical_and_ffff _

def absorbBlockSpec (words : Array Word) (i : Nat) (last : Bool) : List Nat → Array Word → Array Word
  | [], blk => blk
  | j :: rest, blk =>
    let x := words[17 * i + j]?.getD 0#64
    let w := if j == 16 then x ^^^ (if last then 0x8000000000000000#64 else 0#64) else x
    absorbBlockSpec words i last rest (blk.push w)

def absorbLoopSpec (P : Permutation) (words : Array Word) (len : Word) : List Nat → List Word → D50 → D50
  | [], _, out => out
  | i :: rest, st, out =>
    let active := decide ((BitVec.ofNat 64 (i * 136)).toNat < len.toNat)
    let last := decide (len.toNat ≤ (BitVec.ofNat 64 ((i + 1) * 136)).toNat)
    let blk := absorbBlockSpec words i last (List.range 17) #[]
    let st' := P (xorLSpec blk.toList st)
    let out' := if active then take50Spec st' else out
    absorbLoopSpec P words len rest st' out'

def absorbSpec (P : Permutation) (parts : List SpecPart) (len : Word) : D50 :=
  let (size, packed) := packPartsSpec parts
  let words := packed.toArray
  let st := List.replicate 25 0#64
  absorbLoopSpec P words len (List.range ((size + 135) / 136)) st (take50Spec st)

def rawSpec (P : Permutation) (parts : List SpecPart) : D50 :=
  let n := parts.foldl (fun i p => i + p.1) 1
  absorbSpec P (parts ++ [(1, [BitVec.ofNat 64 31])]) (BitVec.ofNat 64 n)

def hash32FramedSpec (P : Permutation) (label : String) (parts : List SpecPart) : Dg :=
  d50Lo (rawSpec P (framedSpec label parts))

def chunksWordSpec (tailWords : List Word) (inside first second : Bool) :
    Nat → List Word → Array Word → Array Word
  | _, [], acc => acc
  | j, w :: ws, acc =>
    let t2 := if second then tailWords.getD (j + 4) 0#64 else 0#64
    let t := if first then tailWords.getD j 0#64 else t2
    let v := if inside then w else t
    chunksWordSpec tailWords inside first second (j + 1) ws (acc.push v)

def chunksLoopSpec (mem : Heap) (base count : Word) (capacity : Nat) (tailWords : List Word) :
    List Nat → Array Word → Array Word
  | [], body => body
  | i :: rest, body =>
    let pos := BitVec.ofNat 64 i
    let inside := decide (pos.toNat < count.toNat)
    let first := decide (pos = count)
    let second := decide (pos = count + 1#64)
    let d := if i < capacity then recAt mem (base + BitVec.ofNat 64 (2 * i)) else Dg.zero
    let body' := chunksWordSpec tailWords inside first second 0 d.words body
    chunksLoopSpec mem base count capacity tailWords rest body'

def chunksSpec (P : Permutation) (mem : Heap) (label : String) (parts : List SpecPart)
    (base count : Word) (capacity : Nat) (suffix : Option D50) : D50 :=
  let bytes := count <<< (5 : UInt8).toNat
  let pre := framedSpec label parts ++ [(8, [bytes])]
  let rest := match suffix with
    | none => []
    | some d => [(8, [BitVec.ofNat 64 50]), (50, d50Limbs d)]
  let (tailLen, tailWords) := packPartsSpec (rest ++ [(1, [BitVec.ofNat 64 31])])
  let n := pre.foldl (fun i p => i + p.1) tailLen
  let body := chunksLoopSpec mem base count capacity tailWords (List.range (capacity + 2)) #[]
  absorbSpec P (pre ++ [(body.size * 8, body.toList)]) (bytes + BitVec.ofNat 64 n)

def quadBlkSpec (ws : Array Word) : List Nat → Array Word → Array Word
  | [], blk => blk
  | i :: rest, blk =>
    let prev := ws[i - 1]?.getD 0#64 >>> (8 : UInt8).toNat
    let cur := ws[i]?.getD 0#64 <<< (56 : UInt8).toNat
    quadBlkSpec ws rest (blk.push (prev ^^^ cur))

def quadNodeSpec (P : Permutation) (c0 c1 c2 c3 : Dg) : Dg :=
  let ws : Array Word := #[c0.a, c0.b, c0.c, c0.d, c1.a, c1.b, c1.c, c1.d,
                           c2.a, c2.b, c2.c, c2.d, c3.a, c3.b, c3.c, c3.d]
  let w0 := poolNodeTagWord ^^^ (ws[0]?.getD 0#64 <<< (56 : UInt8).toNat)
  let blk := quadBlkSpec ws (List.range' 1 15) #[w0]
  let w16 := (ws[15]?.getD 0#64 >>> (8 : UInt8).toNat) ^^^ poolNodePadWord
  let st := P ((blk.push w16).toList ++ List.replicate 8 0#64)
  ⟨st.getD 0 0#64, st.getD 1 0#64, st.getD 2 0#64, st.getD 3 0#64⟩

def keySpec (P : Permutation) (nf : Dg) : D50 :=
  let x := rawSpec P [literalSpec "DRG-GNF/v1", (32, nf.words)]
  let top := x.g >>> (8 : UInt8).toNat
  let wrap := decide ((BitVec.ofNat 64 254).toNat ≤ top.toNat)
  let g := x.g + 256#64
  { x with g := if wrap then g - BitVec.ofNat 64 (254 * 256) else g }

theorem absorbLoopSpec_canonical (P : Permutation) (words : Array Word) (len : Word) :
    ∀ (is : List Nat) (st : List Word) (out : D50),
      Canonical out → Canonical (absorbLoopSpec P words len is st out)
  | [], _, _, ho => ho
  | i :: rest, st, out, ho => by
    unfold absorbLoopSpec
    apply absorbLoopSpec_canonical
    split
    · exact take50Spec_canonical _
    · exact ho

theorem rawSpec_canonical (P : Permutation) (parts : List SpecPart) :
    Canonical (rawSpec P parts) :=
  absorbLoopSpec_canonical _ _ _ _ _ _ (take50Spec_canonical _)

theorem keySpec_canonical (P : Permutation) (nf : Dg) : Canonical (keySpec P nf) := by
  unfold keySpec
  have hx : Canonical (rawSpec P [literalSpec "DRG-GNF/v1", (32, nf.words)]) := rawSpec_canonical _ _
  unfold Canonical at hx ⊢
  dsimp only
  generalize (rawSpec P [literalSpec "DRG-GNF/v1", (32, nf.words)]).g = g0 at hx ⊢
  have htop : (g0 >>> (8 : UInt8).toNat).toNat = g0.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_eq_div_pow g0.toNat 8
  split
  · rename_i h
    have hge : 254 ≤ g0.toNat / 256 := by
      have h0 := of_decide_eq_true h
      rw [htop] at h0
      simpa using h0
    have h1 : 254 * 256 ≤ g0.toNat := by omega
    have h2 : g0.toNat < 65536 := hx
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rename_i h
    have hlt : g0.toNat / 256 < 254 := by
      have h0 := of_decide_eq_false (Bool.eq_false_iff.mpr h)
      rw [htop] at h0
      simp only [BitVec.toNat_ofNat] at h0
      omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

def treeCommitSpec (P : Permutation) (depth : Word) (root : D50) (next : Word) : D50 :=
  rawSpec P (framedSpec "solana-squared.global-nullifiers/v1" [(8, [depth]), (50, d50Limbs root), (8, [next])])

def frontierRowReadSpec (mem : Heap) (ptr digit : Word) : List Nat → Array Dg → Array Dg
  | [], row => row
  | i :: rest, row =>
    let cell := recAt mem (ptr + BitVec.ofNat 64 (2 * i))
    let w := if decide ((BitVec.ofNat 64 i).toNat < digit.toNat) then cell else Dg.zero
    frontierRowReadSpec mem ptr digit rest (row.push w)

def frontierRowsSpec (mem : Heap) (base : Word) : Nat → Word → Word → Array (Array Dg) → Word × Array (Array Dg)
  | 0, _, count, left => (count, left)
  | rem + 1, cur, count, left =>
    let digit := cur &&& BitVec.ofNat 64 3
    let ptr := base + (count <<< (1 : UInt8).toNat)
    let row := frontierRowReadSpec mem ptr digit [0, 1, 2] #[]
    let count' := count + digit
    let cur' := cur >>> (2 : UInt8).toNat
    frontierRowsSpec mem base rem cur' count' (left.push row)

def frontierSpec (P : Permutation) (mem : Heap) (base next : Word) : Array (Array Dg) × D50 :=
  let (count, left) := frontierRowsSpec mem base frontierRows next 0#64 #[]
  let small := decide (next.toNat < (BitVec.ofNat 64 (4 ^ initialDepth)).toNat)
  let h := chunksSpec P mem "solana-squared.shielded-notes/v1" [(4, [next])] base count (3 * initialDepth) none
  let wide := chunksSpec P mem "solana-squared.shielded-notes/v1" [(8, [next])] base count (3 * frontierRows) none
  (left, if small then h else wide)

def viewSpec (P : Permutation) (mem : Heap) (tree : D50) (depth : Word) (root : D50) (nfNext : Word)
    (base n reserve0 reserve1 present : Word) (pending : D50) : Dg :=
  let someReserve := decide ((reserve0 ||| reserve1) ≠ 0#64)
  let reserve := rawSpec P (framedSpec "solana-squared.flow-reserve/v1" [(50, d50Limbs tree), (16, [reserve0, reserve1])])
  let b := if someReserve then reserve else tree
  let escrows := rawSpec P (framedSpec "solana-squared.flow-pending/v2" [(50, d50Limbs b), (50, d50Limbs pending)])
  let growing := if decide (present ≠ 0#64) then escrows else b
  let global := treeCommitSpec P depth root nfNext
  d50Lo (chunksSpec P mem "solana-squared.shielded/v3" [(50, d50Limbs growing)] base n 256 (some global))

def frontierPushLoopSpec (P : Permutation) :
    List Nat → Dg → Bool → Word → Array (Array Dg) → Dg × Bool × Array (Array Dg)
  | [], carry, active, _, out => (carry, active, out)
  | l :: rest, carry, active, curNext, out =>
    let digit := curNext &&& BitVec.ofNat 64 3
    let row := out[l]?.getD #[Dg.zero, Dg.zero, Dg.zero]
    let c0 := row[0]?.getD Dg.zero
    let c1 := row[1]?.getD Dg.zero
    let c2 := row[2]?.getD Dg.zero
    let is0 := active && decide (digit = 0#64)
    let is1 := active && decide (digit = 1#64)
    let is2 := active && decide (digit = 2#64)
    let is3 := active && decide (digit = 3#64)
    let parent := quadNodeSpec P c0 c1 c2 carry
    let n0 := if is3 then Dg.zero else if is0 then carry else c0
    let n1 := if is3 then Dg.zero else if is1 then carry else c1
    let n2 := if is3 then Dg.zero else if is2 then carry else c2
    let out' := out.set! l #[n0, n1, n2]
    let carry' := if is3 then parent else carry
    let curNext' := curNext >>> (2 : UInt8).toNat
    frontierPushLoopSpec P rest carry' is3 curNext' out'

def frontierPushSpec (P : Permutation) (next : Word) (left : Array (Array Dg)) (cm : Dg) :
    Word × Array (Array Dg) :=
  let (carry, activeEnd, out0) := frontierPushLoopSpec P (List.range pool5Depth) cm true next left
  let out := out0.set! pool5Depth #[if activeEnd then carry else Dg.zero, Dg.zero, Dg.zero]
  (next + 1#64, out)

def frontierRootLoopSpec (P : Permutation) (left : Array (Array Dg)) :
    List Nat → Dg → Dg → Word → Dg × Dg
  | [], acc, early, _ => (acc, early)
  | l :: rest, acc, early, cur =>
    let digit := cur &&& BitVec.ofNat 64 3
    let row := left[l]?.getD #[Dg.zero, Dg.zero, Dg.zero]
    let zl := pool5Zeros[l]?.getD Dg.zero
    let d0 := decide (digit = 0#64)
    let d1 := decide (digit = 1#64)
    let d2 := decide (digit = 2#64)
    let c0 := if d0 then acc else row[0]?.getD Dg.zero
    let c1 := if d0 then zl else if d1 then acc else row[1]?.getD Dg.zero
    let c2 := if (d0 || d1) then zl else if d2 then acc else row[2]?.getD Dg.zero
    let c3 := if decide (digit = 3#64) then acc else zl
    let acc' := quadNodeSpec P c0 c1 c2 c3
    let early' := if l + 1 == initialDepth then acc' else early
    let cur' := cur >>> (2 : UInt8).toNat
    frontierRootLoopSpec P left rest acc' early' cur'

def frontierRootSpec (P : Permutation) (next : Word) (left : Array (Array Dg)) : Dg :=
  let (acc, early) := frontierRootLoopSpec P left (List.range pool5Depth) Dg.zero Dg.zero next
  let full := (left[pool5Depth]?.getD #[Dg.zero, Dg.zero, Dg.zero])[0]?.getD Dg.zero
  let wide := if decide (next = BitVec.ofNat 64 pool5Cap) then full else acc
  if decide (next.toNat < (BitVec.ofNat 64 (4 ^ initialDepth)).toNat) then early else wide

def expectedTxSpec (H : Comp) (salt recipient : Dg) (amt0 opKind : Word) (account : Dg) : Dg :=
  let exitDue := H recipient (H Dg.zero (H ⟨8#64, amt0, 0#64, 0#64⟩ Dg.zero))
  let txDue := if opKind = 1#64 then exitDue else Dg.zero
  chain H [H salt txDue, account]

def scopeSpec (P : Permutation) (inst account : Dg) : Dg :=
  hash32FramedSpec P "solana-squared.shielded-scope/v1" [(32, inst.words), (32, account.words)]

def bindingSpec (P : Permutation) (inst account recipient tx : Dg) (opKind amt0 fee : Word) : Dg :=
  let sc := scopeSpec P inst account
  let bRenew := hash32FramedSpec P "solana-squared.shielded-renew/v1" [(32, sc.words)]
  let bExit := hash32FramedSpec P "solana-squared.shielded-exit/v1"
    [(32, sc.words), (32, recipient.words), (8, [amt0]), (8, [fee])]
  let bPay := hash32FramedSpec P "solana-squared.shielded-pay/v1"
    [(32, sc.words), (32, tx.words), (8, [amt0])]
  if opKind = 0#64 then bRenew else if opKind = 1#64 then bExit else bPay

/-! ## 3. Path evaluator bridge -/

section Paths

theorem path_up (P : Permutation) (sib : Nat → D50) (idx : Word) (x : D50) (d : Nat) :
    path P ((List.range d).map sib) idx x =
      upPath (pair P 27) idx.toNat x sib d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have join : ∀ (l : List D50) (j : Word) (a b : D50),
        path P (l ++ [b]) j a =
          if j.toNat / 2 ^ l.length % 2 = 1 then pair P 27 b (path P l j a)
          else pair P 27 (path P l j a) b := by
      intro l
      induction l with
      | nil =>
        intro j a b
        simp only [List.nil_append, path, odd_bit, decide_eq_true_eq, List.length_nil,
          Nat.pow_zero, Nat.div_one]
        split <;> rfl
      | cons u us h =>
        intro j a b
        rw [List.cons_append, path, h, path, half, Nat.div_div_eq_div_mul, List.length_cons,
          Nat.pow_succ, Nat.mul_comm 2]
    rw [List.range_succ, List.map_append, List.map_singleton, join, List.length_map,
      List.length_range, ih, upPath]

theorem path_validator (P : Permutation) (sib : Nat → D50) (idx : Word) (x : D50) (d : Nat) :
    path P ((List.range d).map sib) idx x =
      merkleEvalPath (pair P 27) d idx.toNat x ((List.range d).reverse.map sib) :=
  (path_up P sib idx x d).trans (upPath_eq _ _ _ _ _)

end Paths

/-! ## 4. Region 10 (`pathProg`) soundness -/

section Region
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}

theorem readNode_bwp {p : Wire} (hp : p.id < n) :
    SemBWP mem sponge C V g true n es (readNode p) (fun x m _ =>
      n ≤ m ∧ x.Lt m ∧ Canonical (x.val V) ∧ x.val V = readD50 mem (V p.id)) := by
  unfold readNode k
  refine (readD_bwp hp).step ?_
  intro lo _ _ _ ⟨_, hloLt, hlo⟩
  bstep q hq
  refine (readD_bwp (by omega)).step ?_
  intro hi _ _ _ ⟨_, hhiLt, hhi⟩
  bstep z hz
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hhiLt.d (by omega)) (by omega))).step ?_
  intro _ m _ _ ⟨_, _, _⟩
  have lt : Node.Lt ⟨lo, hi.a, hi.b, hi.c⟩ m :=
    ⟨hloLt.mono (by omega), Nat.lt_of_lt_of_le hhiLt.a (by omega),
     Nat.lt_of_lt_of_le hhiLt.b (by omega), Nat.lt_of_lt_of_le hhiLt.c (by omega)⟩
  refine (checkCanonicalM_bwp lt).step ?_
  intro _ _ _ _ ⟨_, hc⟩
  refine .pure fun _ _ _ => ⟨by omega, lt.mono (by omega), hc, ?_⟩
  have e1 : lo.v V = recAt mem (V p.id) := hlo rfl
  have e2 : hi.v V = recAt mem (V q.id) := hhi rfl
  simp only [Node.val, readD50, ← hq,
    ← congrArg Dg.a e1, ← congrArg Dg.b e1, ← congrArg Dg.c e1, ← congrArg Dg.d e1,
    ← congrArg Dg.a e2, ← congrArg Dg.b e2, ← congrArg Dg.c e2]
  rfl

def up (P : Permutation) (i : Word) (s x : D50) :=
  pair P 27 (if i.getLsbD 0 then s else x) (if i.getLsbD 0 then x else s)

theorem ascendM_bwp (hp : IsPerm P sponge) {i : Wire} {s x : Node}
    (hi : i.id < n) (hs : s.Lt n) (hx : x.Lt n) :
    SemBWP mem sponge C V g true n es (ascendM i s x) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = up P (V i.id) (s.val V) (x.val V)) := by
  unfold ascendM
  bstep side hside
  refine (selectM_bwp (by omega) (hs.mono (by omega)) (hx.mono (by omega))).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (selectM_bwp (by omega) (hx.mono (by omega)) (hs.mono (by omega))).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  refine (pairM_bwp hp _ (ba.mono (by omega)) bb).weaken ?_
  intro o _ _ _ ⟨_, bo, eo, _⟩
  rw [hside, maskOf_getLsbD_zero] at ha hb
  exact ⟨by omega, bo, by rw [eo, ha, hb]; rfl⟩

theorem sameNode_bwp {a b : Node} {gv : Bool} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g gv n es (sameNode a b) (fun _ m _ =>
      n ≤ m ∧ (gv = true → a.val V = b.val V)) := by
  unfold sameNode
  obtain ⟨la, _, _, _⟩ := ha
  obtain ⟨lb, _, _, _⟩ := hb
  refine (sameD_bwp la lb).step ?_
  intro _ _ _ _ ⟨_, hl⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hf⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hg⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := hl t
  simp only [DW.v, Dg.mk.injEq] at h
  simp only [Node.val, h.1, h.2.1, h.2.2.1, h.2.2.2, he t, hf t, hg t]

def carried (cs : List Word) (i : Nat) : D50 :=
  ⟨cs.getD i 0, cs.getD (i + 1) 0, cs.getD (i + 2) 0, cs.getD (i + 3) 0,
   cs.getD (i + 4) 0, cs.getD (i + 5) 0, cs.getD (i + 6) 0⟩

def returned (mem : Heap) (ret : Word) : D50 :=
  let a := recAt mem (mem ret).1
  let b := recAt mem (mem ret).2
  ⟨a.a, a.b, a.c, a.d, b.a, b.b, b.c⟩

def Edited (P : Permutation) (depth idx : Word) (old fresh want out : D50) : Prop :=
  ∃ ss : List D50, ss.length = depth.toNat ∧ (∀ s ∈ ss, Canonical s) ∧
    idx.toNat < 2 ^ ss.length ∧ path P ss idx old = want ∧ path P ss idx fresh = out

def Checked (P : Permutation) : RegionContract := fun mem _ d cs ret =>
  Edited P d (cs.getD 0 0#64) (carried cs 1) (carried cs 8) (carried cs 15) (returned mem ret)

def checks (P : Permutation) : BookContracts book :=
  fun r => if r = pathId then Checked P else fun _ _ _ _ _ => True

theorem edited_step {i d : Word} {s x y a b want out : D50} (hs : Canonical s)
    (ha : a = up P i s x) (hb : b = up P i s y) (hd : d ≠ 0#64)
    (h : Edited P (d - 1#64) (i >>> 1) a b want out) : Edited P d i x y want out := by
  obtain ⟨ss, len, can, lt, e, f⟩ := h
  obtain ⟨j, hj, hj'⟩ := step_down hd
  refine ⟨s :: ss, by simp only [List.length_cons, len, hj', hj], List.forall_mem_cons.mpr ⟨hs, can⟩, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] at lt
    rw [List.length_cons, Nat.pow_succ]
    omega
  · subst a; exact e
  · subst b; exact f

theorem carried_eq {cs : List Word} (hc : ∀ i < 22, V (2 + i) = cs.getD i 0#64) {i : Nat}
    (lt : i + 6 < 22) : (nodeAt (2 + i)).val V = carried cs i := by
  simp only [Node.val, nodeAt, dwAt, carried, Nat.add_assoc]
  simp only [hc _ (show i < 22 by omega), hc _ (show i + 1 < 22 by omega), hc _ (show i + 2 < 22 by omega),
    hc _ (show i + 3 < 22 by omega), hc _ (show i + 4 < 22 by omega), hc _ (show i + 5 < 22 by omega), hc _ lt]
  rfl

macro "nodeBound" : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [nodeAt, dwAt] <;> first | omega | exact ⟨by olt, by olt, by olt, by olt⟩))

set_option maxHeartbeats 4000000 in
theorem path_region (hp : IsPerm P sponge) :
    RegionSatisfiesContract book sponge (checks P) (SemM.regionC pathId "pool5_path" 1 22 pathProg) := by
  apply regionSatisfiesContract_of_bwp
  intro mem p d cs hcs V es₁ e0 e1 hc
  have ix := hc 0 (by decide)
  have old : (nodeAt 3).val V = carried cs 1 := carried_eq (i := 1) hc (by decide)
  have fresh : (nodeAt 10).val V = carried cs 8 := carried_eq (i := 8) hc (by decide)
  have want : (nodeAt 17).val V = carried cs 15 := carried_eq (i := 15) hc (by decide)
  clear hc hcs
  change V 2 = _ at ix
  have self : checks P pathId = Checked P := ite_eq_left rfl
  rw [self]
  unfold pathProg k
  bstep a₀ ha₀
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro a₁ _ _ _ ⟨_, _, _, _, ha₁⟩
  bstep z hz
  bstep more hm
  bstep fallback hfb
  bstep addr haddr
  refine (readNode_bwp (by omega)).step ?_
  intro s _ _ _ ⟨_, bs, hs, _⟩
  refine (ascendM_bwp hp (by olt) bs (by nodeBound)).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (ascendM_bwp hp (by olt) (bs.mono (by omega)) (by nodeBound)).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  bstep callee hk
  bstep q hq
  bstep one ho
  bstep depth hd
  bstep j hj
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := ba
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := bb
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [limbs, nodeAt, dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> olt
  intro nxt _ _ _ ⟨_, _, call, _⟩
  bstep last hl
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by olt) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hi⟩
  refine (sameNode_bwp (by nodeBound) (by nodeBound)).step ?_
  intro _ _ _ _ ⟨_, he⟩
  refine (allocD_bwp (by dsimp only [nodeAt, dwAt]; dlt)).step ?_
  intro l _ _ _ ⟨_, _, el⟩
  refine (allocD_bwp (by dsimp only [nodeAt]; dlt)).step ?_
  intro r _ _ _ ⟨_, _, er⟩
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, ee, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, eo⟩
  rw [ha₁, e1] at hm hd
  rw [hm, maskOf_getLsbD_zero] at eo
  unfold Checked
  rw [eo, ← ix, ← old, ← fresh, ← want]
  by_cases h : d = 0#64
  · have on : (true && (V last.id).getLsbD 0) = true := by
      rw [hl, hm, maskOf_not_eq, maskOf_getLsbD_zero]; simp [h]
    have zi : V 2 = 0#64 := (hi on).trans hz
    simp only [ne_eq, h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨[], rfl, (fun _ hh => by cases hh), by simp [zi], he on, ?_⟩
    change _ = returned mem (V e.id)
    unfold returned
    rw [ee on]
    dsimp only [W.fromHashPtr]
    rw [el on, er on]
    rfl
  · have on : (true && (V more.id).getLsbD 0) = true := by rw [hm, maskOf_getLsbD_zero]; simp [h]
    have c := call on rfl
    dsimp only at c
    rw [hk, show (BitVec.ofNat 64 pathId).toNat = pathId from rfl, self] at c
    change Edited P (V depth.id) (V j.id) (a.val V) (b.val V) ((nodeAt 17).val V) (returned mem (V nxt.id)) at c
    rw [hd, ho, hj] at c
    simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true]
    exact edited_step hs ha hb h c

theorem book_path {r : SRec} (hp : IsPerm P sponge) (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 pathId) (ok : r.status = 0#64) :
    Checked P mem r.arg0 r.arg1 r.carry r.ret := by
  have bounded : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := by
    intro src h
    have i := List.mem_map_of_mem (f := fun x : SemSrc => x.regionId) h
    rw [book_ids, List.mem_range] at i
    omega
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge (checks P) src := by
    intro src h
    by_cases eq : src.regionId = pathId
    · have inst := has_of book 11 (by decide) book_ids pathId (SemM.regionC pathId "pool5_path" 1 22 pathProg) rfl
      rw [inst.3 src h (by rw [eq])]
      exact path_region hp
    · intro _ _ _ _ _ _ _ _ _
      rw [checks, ite_eq_right eq]
      trivial
  have h := prove_sembook_all_records book bounded sponge (checks P) all mem r run ok
  rw [id] at h
  exact h

end Region

/-! ## 5. GlobalNullifiers insertion soundness -/

section Inserts
variable {D : Type} [DecidableEq D] {leaf : GapLeaf → D} {node : D → D → D}

/-- The actual two root comparisons of an insertion. The append opens
against the root computed from the first pair of paths. -/
structure Split (leaf : GapLeaf → D) (node : D → D → D)
    (s : VState D) (nf slot : Nat) (gap : GapLeaf) (cut app : List D) (post : D) : Prop where
  live : slot < s.next
  room : s.next < 2 ^ s.depth
  upper : gap.hi ≤ MAX_400
  strict : gap.lo < nf ∧ nf < gap.hi
  headLen : cut.length = s.depth
  tailLen : app.length = s.depth
  head : merkleEvalPath node s.depth slot (leaf gap) cut = s.root
  middle : merkleEvalPath node s.depth s.next (leaf GapLeaf.empty) app =
    merkleEvalPath node s.depth slot (leaf ⟨gap.lo, nf⟩) cut
  result : merkleEvalPath node s.depth s.next (leaf ⟨nf, gap.hi⟩) app = post

theorem Split.accepts {s : VState D} {nf slot : Nat} {gap : GapLeaf} {cut app : List D} {post : D}
    (h : Split leaf node s nf slot gap cut app post) :
    verifyBatchInsert leaf node MAX_400 s.depth s.root post s.next (s.next + 1) [nf]
      [⟨slot, gap, [nf], cut, [app]⟩] = true := by
  have bd : s.next + 1 ≤ 2 ^ s.depth := h.room
  simp [verifyBatchInsert, verifyRunsAux, verifyTailAppends, splitGapTail, checkChainStrict,
    h.strict, h.live, h.room, h.upper, bd, h.headLen, h.tailLen, h.head, h.middle, h.result]

/-- The right half added by the capacity check is the canonical empty
subtree at the old depth. Slot numbers and history do not move. -/
def Ready (leaf : GapLeaf → D) (node : D → D → D) (s t : VState D) : Prop :=
  (s.next < 2 ^ s.depth ∧ t = s) ∨
  (s.next = 2 ^ s.depth ∧ s.depth < maxDepth ∧
   t = ⟨s.depth + 1, node s.root (emptyRoot leaf node s.depth), s.next⟩)

theorem Ready.preserves {hist : List Nat} {G : GState} {t : VState D}
    (inv : Inv MAX_400 startDepth maxDepth hist G) (hr : Ready leaf node (G.toV leaf node) t) :
    ∃ G' : GState, Inv MAX_400 startDepth maxDepth hist G' ∧ G'.toV leaf node = t := by
  rcases hr with ⟨_, rfl⟩ | ⟨_, lt, rfl⟩
  · exact ⟨G, inv, rfl⟩
  · exact ⟨growG G, inv_grow MAX_400 inv lt, growG_toV leaf node G⟩

def Inserted (leaf : GapLeaf → D) (node : D → D → D) (s : VState D) (nf : Nat) (u : VState D) : Prop :=
  ∃ t slot gap cut app, Ready leaf node s t ∧ Split leaf node t nf slot gap cut app u.root ∧
    u.depth = t.depth ∧ u.next = t.next + 1

theorem Inserted.step {s u : VState D} {nf : Nat} (h : Inserted leaf node s nf u) :
    ∃ w : InsertWitness D, w.nf = nf ∧ stepInsertOne leaf node MAX_400 maxDepth s w = some u := by
  obtain ⟨t, slot, gap, cut, app, ready, split, hd, hn⟩ := h
  let w : InsertWitness D := ⟨nf, u.root, t.next + 1, [⟨slot, gap, [nf], cut, [app]⟩]⟩
  refine ⟨w, rfl, ?_⟩
  have e : (if s.next == 2 ^ s.depth then stepGrow leaf node maxDepth s else some s) = some t := by
    rcases ready with ⟨lt, rfl⟩ | ⟨eq, lt, rfl⟩
    · simp [Nat.ne_of_lt lt]
    · simp [stepGrow, eq, lt]
  unfold stepInsertOne
  rw [e]
  simp only [w, split.accepts, ite_true]
  cases u
  simp_all only

theorem pair_sound_or_collision {hist : List Nat} {G : GState} {mid post : VState D} {x y : Nat}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (first : Inserted leaf node (G.toV leaf node) x mid)
    (second : Inserted leaf node mid y post) :
    (∃ G' : GState, Inv MAX_400 startDepth maxDepth (hist ++ [x, y]) G' ∧ G'.toV leaf node = post)
      ∨ Nonempty (MerkleCollision leaf node) := by
  obtain ⟨a, ea, ha⟩ := first.step
  obtain ⟨b, eb, hb⟩ := second.step
  have ok : stepBatch leaf node MAX_400 maxDepth (G.toV leaf node) [a, b] = some post := by
    simp only [stepBatch, ha, hb]
  match stepBatch_sound_or_collision leaf node MAX_400 [a, b] inv ok with
  | .inl ⟨G', i, e⟩ => exact .inl ⟨G', by simpa only [List.map_cons, List.map_nil, ea, eb] using i, e⟩
  | .inr c => exact .inr ⟨c⟩

omit [DecidableEq D] in
#tooth tooth_wrong_right_half :
    ∀ (s t : VState D), s.next = 2 ^ s.depth →
      node s.root s.root ≠ node s.root (emptyRoot leaf node s.depth) →
      t.root = node s.root s.root → ¬ Ready leaf node s t := by
  intro s t full ne bad h
  rcases h with ⟨lt, _⟩ | ⟨_, _, rfl⟩
  · exact (Nat.ne_of_lt lt) full
  · exact ne bad.symm

omit [DecidableEq D] in
#tooth tooth_slot_past_next :
    ∀ {s : VState D} {nf slot : Nat} {gap : GapLeaf} {cut app : List D} {post : D},
      s.next ≤ slot → ¬ Split leaf node s nf slot gap cut app post := by
  intro _ _ _ _ _ _ _ le h
  exact Nat.not_lt_of_le le h.live

#tooth tooth_duplicate :
    ∀ {hist : List Nat} {G : GState} {mid post : VState D} {nf : Nat},
      Inv MAX_400 startDepth maxDepth hist G →
      Inserted leaf node (G.toV leaf node) nf mid → Inserted leaf node mid nf post →
      Nonempty (MerkleCollision leaf node) := by
  intro _ _ _ _ _ inv h₁ h₂
  rcases pair_sound_or_collision inv h₁ h₂ with ⟨_, i, _⟩ | h
  · have := i.fresh
    rw [List.nodup_append] at this
    exact False.elim ((List.nodup_cons.mp this.2.1).1 List.mem_cons_self)
  · exact h

end Inserts

section Calls

variable {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {hashLeaf : GapLeaf → D50}

theorem validator_of_path (P : Permutation) (ss : List D50) (idx : Word) (x : D50) :
    path P ss idx x = merkleEvalPath (pair P 27) ss.length idx.toNat x ss.reverse := by
  let f := fun i => ss.getD i (headD50 [])
  have eq : (List.range ss.length).map f = ss := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp only [List.getElem_map, List.getElem_range, f, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have h := path_validator P f idx x ss.length
  rw [List.map_reverse, eq] at h
  exact h

/-- A successful call and the precise inputs the caller supplied. The
shared siblings and both evaluations are recovered from the book. -/
def PathCall (mem : Heap) (sponge : SpongeRel) (d i : Nat) (x y want out : D50) : Prop :=
  ∃ r : SRec, BookSem book mem sponge r ∧ r.region = BitVec.ofNat 64 pathId ∧ r.status = 0#64 ∧
    r.arg1.toNat = d ∧ (r.carry.getD 0 0#64).toNat = i ∧
    carried r.carry 1 = x ∧ carried r.carry 8 = y ∧ carried r.carry 15 = want ∧ returned mem r.ret = out

theorem PathCall.paths {d i : Nat} {x y want out : D50} (hp : IsPerm P sponge)
    (h : PathCall mem sponge d i x y want out) :
    ∃ ss : List D50, ss.length = d ∧ merkleEvalPath (pair P 27) d i x ss = want ∧
      merkleEvalPath (pair P 27) d i y ss = out := by
  obtain ⟨r, sem, id, ok, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨ss, hl, _, _, e, f⟩ := book_path hp sem id ok
  rw [validator_of_path, hl] at e f
  exact ⟨ss.reverse, by rw [List.length_reverse, hl], e, f⟩

/-- The two path calls of one VM insertion with the same intermediate
root, together with the guards and growth choice of the caller. -/
def InsertCalls (mem : Heap) (sponge : SpongeRel) (P : Permutation) (leaf : GapLeaf → D50)
    (s : VState D50) (nf : Nat) (u : VState D50) : Prop :=
  ∃ (t : VState D50) (slot : Nat) (gap : GapLeaf) (mid : D50),
    Ready leaf (pair P 27) s t ∧ slot < t.next ∧ t.next < 2 ^ t.depth ∧
    gap.hi ≤ MAX_400 ∧ (gap.lo < nf ∧ nf < gap.hi) ∧
    PathCall mem sponge t.depth slot (leaf gap) (leaf ⟨gap.lo, nf⟩) t.root mid ∧
    PathCall mem sponge t.depth t.next (leaf GapLeaf.empty) (leaf ⟨nf, gap.hi⟩) mid u.root ∧
    u.depth = t.depth ∧ u.next = t.next + 1

theorem InsertCalls.inserted {s u : VState D50} {nf : Nat} (hp : IsPerm P sponge)
    (h : InsertCalls mem sponge P hashLeaf s nf u) :
    Inserted hashLeaf (pair P 27) s nf u := by
  obtain ⟨t, slot, gap, mid, ready, live, room, upper, strict, hc, ha, hd, hn⟩ := h
  obtain ⟨cut, clen, head, first⟩ := hc.paths hp
  obtain ⟨app, alen, second, result⟩ := ha.paths hp
  exact ⟨t, slot, gap, cut, app, ready, ⟨live, room, upper, strict, clen, alen, head, second.trans first.symm, result⟩, hd, hn⟩

theorem book_pair_sound_or_collision {hist : List Nat} {G : GState} {mid post : VState D50} {x y : Nat}
    (hp : IsPerm P sponge) (inv : Inv MAX_400 startDepth maxDepth hist G)
    (first : InsertCalls mem sponge P hashLeaf (G.toV hashLeaf (pair P 27)) x mid)
    (second : InsertCalls mem sponge P hashLeaf mid y post) :
    (∃ G' : GState, Inv MAX_400 startDepth maxDepth (hist ++ [x, y]) G' ∧ G'.toV hashLeaf (pair P 27) = post)
      ∨ Nonempty (MerkleCollision hashLeaf (pair P 27)) := by
  classical
  exact pair_sound_or_collision inv (first.inserted hp) (second.inserted hp)

end Calls

/-! ## 6. Complete `SemBWP` proofs of all VM helpers -/

section Helpers

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}

def ArrayW.Lt (a : Array Wire) (n : Nat) : Prop :=
  ∀ i (hi : i < a.size), a[i].id < n

theorem ArrayW.Lt.mono {a : Array Wire} {n m : Nat} (h : ArrayW.Lt a n) (hle : n ≤ m) :
    ArrayW.Lt a m := fun i hi => Nat.lt_of_lt_of_le (h i hi) hle

theorem ArrayW.Lt.getD {a : Array Wire} {z : Wire} {n : Nat} (ha : ArrayW.Lt a n) (hz : z.id < n) (i : Nat) :
    (a[i]?.getD z).id < n := by
  by_cases hi : i < a.size
  · simp [hi]; exact ha i hi
  · simp [hi]; exact hz

theorem ArrayW.Lt.set! {a : Array Wire} {w : Wire} {n : Nat} (ha : ArrayW.Lt a n) (hw : w.id < n) (i : Nat) :
    ArrayW.Lt (a.set! i w) n := by
  intro j hj
  simp only [Array.set!_eq_setIfInBounds] at hj ⊢
  rw [Array.getElem_setIfInBounds]
  split
  · exact hw
  · exact ha j (by simpa using hj)

theorem ArrayW.Lt.push {a : Array Wire} {w : Wire} {n : Nat} (ha : ArrayW.Lt a n) (hw : w.id < n) :
    ArrayW.Lt (a.push w) n := by
  intro j hj
  rw [Array.getElem_push]
  split
  · exact ha j ‹_›
  · exact hw

theorem ArrayW.map_getD {a : Array Wire} {z : Wire} (hz : V z.id = 0#64) (i : Nat) :
    V (a[i]?.getD z).id = (a.map (fun w => V w.id))[i]?.getD 0#64 := by
  by_cases hi : i < a.size <;> simp [hi, hz]

theorem ArrayW.map_set! (a : Array Wire) (i : Nat) (w : Wire) :
    (a.set! i w).map (fun x => V x.id) = (a.map (fun x => V x.id)).set! i (V w.id) := by
  apply Array.ext
  · simp
  · intro j h1 h2
    by_cases hij : i = j <;> simp [Array.set!_eq_setIfInBounds, hij]

def Grid.Lt (a : Array (Array DW)) (n : Nat) : Prop :=
  ∀ i (hi : i < a.size) j (hj : j < a[i].size), a[i][j].Lt n

theorem Grid.Lt.mono {a : Array (Array DW)} {n m : Nat} (h : Grid.Lt a n) (hle : n ≤ m) :
    Grid.Lt a m := fun i hi j hj => (h i hi j hj).mono hle

def Grid.val (V : Nat → Word) (a : Array (Array DW)) : Array (Array Dg) :=
  a.map (fun row => row.map (DW.v V))

theorem Grid.Lt.getD {a : Array (Array DW)} {z : DW} {n : Nat} (ha : Grid.Lt a n) (hz : z.Lt n) (l i : Nat) :
    ((a[l]?.getD #[z, z, z])[i]?.getD z).Lt n := by
  by_cases hl : l < a.size
  · simp only [hl, getElem?_pos, Option.getD_some]
    by_cases hi : i < a[l].size
    · simp only [hi, getElem?_pos, Option.getD_some]; exact ha l hl i hi
    · simp [hi]; exact hz
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl), Option.getD_none]
    by_cases hi : i < 3
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> exact hz
    · have hsz : (#[z, z, z] : Array DW).size = 3 := rfl
      rw [Array.getElem?_eq_none (by omega), Option.getD_none]; exact hz

theorem Grid.val_getD {a : Array (Array DW)} {z : DW} (hz : z.v V = Dg.zero) (l i : Nat) :
    ((a[l]?.getD #[z, z, z])[i]?.getD z).v V =
      ((Grid.val V a)[l]?.getD #[Dg.zero, Dg.zero, Dg.zero])[i]?.getD Dg.zero := by
  unfold Grid.val
  by_cases hl : l < a.size
  · simp only [hl, Array.size_map, getElem?_pos, Option.getD_some, Array.getElem_map]
    by_cases hi : i < a[l].size <;> simp [hi, hz]
  · have hlm : ¬ l < (a.map (fun row => row.map (DW.v V))).size := by simpa using hl
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl),
        Array.getElem?_eq_none (Nat.le_of_not_lt hlm), Option.getD_none, Option.getD_none]
    by_cases hi : i < 3
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [hz]
    · have hsz1 : (#[z, z, z] : Array DW).size = 3 := rfl
      have hsz2 : (#[Dg.zero, Dg.zero, Dg.zero] : Array Dg).size = 3 := rfl
      rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; simp [hz]

private theorem array_getElem_setIfInBounds_prop {α : Type} (P : α → Prop)
    (a : Array α) (l : Nat) (x : α) (i : Nat) (hi : i < (a.setIfInBounds l x).size)
    (ha : P (a[i]'(by simpa using hi))) (hx : P x) : P (a.setIfInBounds l x)[i] := by
  rw [Array.getElem_setIfInBounds]
  split
  · exact hx
  · exact ha

theorem Grid.Lt.set! {a : Array (Array DW)} {row : Array DW} {n : Nat}
    (ha : Grid.Lt a n) (hr : ∀ j (hj : j < row.size), row[j].Lt n) (l : Nat) :
    Grid.Lt (a.set! l row) n := by
  intro i hi
  simp only [Array.set!_eq_setIfInBounds] at hi ⊢
  exact array_getElem_setIfInBounds_prop (fun r => ∀ j (hj : j < r.size), r[j].Lt n)
    a l row i hi (ha i (by simpa using hi)) hr

theorem Grid.val_set! (a : Array (Array DW)) (l : Nat) (row : Array DW) :
    Grid.val V (a.set! l row) = (Grid.val V a).set! l (row.map (DW.v V)) := by
  unfold Grid.val
  apply Array.ext
  · simp
  · intro i h1 h2
    by_cases hli : l = i <;> simp [Array.set!_eq_setIfInBounds, hli]

theorem constDg_bwp (d : Dg) :
    SemBWP mem sponge C V g true n es (constDg d) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = d) := by
  unfold constDg
  bstep a ha
  bstep b hb
  bstep c hc
  bstep e he
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, by simp [DW.v, ha, hb, hc, he]⟩

theorem eqDM'_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (eqDM' a b) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ V r.id = maskOf (decide (a.v V = b.v V))) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  unfold eqDM'
  bstep e1 h1
  bstep e2 h2
  bstep ab hab
  bstep e3 h3
  bstep e4 h4
  bstep cd hcd
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).weaken ?_
  intro r m _ _ ⟨_, hrLt, _, hr⟩
  refine ⟨by omega, hrLt, ?_⟩
  rw [hr, hab, hcd, h1, h2, h3, h4]
  have and_mask : ∀ x y : Bool, maskOf x &&& maskOf y = maskOf (x && y) := by
    intro x y; cases x <;> cases y <;> decide
  rw [and_mask, and_mask, and_mask]
  congr 1
  simp only [DW.v, Dg.mk.injEq]
  by_cases hA : V a.a.id = V b.a.id <;> by_cases hB : V a.b.id = V b.b.id <;>
    by_cases hC : V a.c.id = V b.c.id <;> by_cases hD : V a.d.id = V b.d.id <;>
    simp [hA, hB, hC, hD]

theorem neZeroD_bwp {a z : DW} (ha : a.Lt n) (hz : z.Lt n) (hzz : z.v V = Dg.zero) :
    SemBWP mem sponge C V g true n es (neZeroD a z) (fun _ m _ =>
      n ≤ m ∧ a.v V ≠ Dg.zero) := by
  unfold neZeroD
  bfrag eqDM'_bwp ha hz with eq heq
  bstep ne hne
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ m _ _ ⟨_, _, hreq⟩
  refine ⟨by omega, ?_⟩
  have hreq' := hreq rfl
  rw [hne, heq, maskOf_not_eq, maskOf_getLsbD_zero, hzz] at hreq'
  simpa using hreq'

theorem constWordsM_bwp : ∀ (ws : List Nat) {n : Nat} {es : ESt},
    SemBWP mem sponge C V g true n es (constWordsM ws) (fun xs m _ =>
      n ≤ m ∧ (∀ x ∈ xs, x.id < m) ∧ xs.map (fun x => V x.id) = ws.map (BitVec.ofNat 64))
  | [], _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, (fun _ h => by cases h), rfl⟩
  | w :: ws, _, _ => by
    unfold constWordsM k
    bstep x hx
    refine (constWordsM_bwp ws).step ?_
    intro xs _ _ _ ⟨_, hxs, hmap⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [hx, hmap]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact hxs y hy'

theorem literalPart_bwp (s : String) :
    SemBWP mem sponge C V g true n es (literalPart s) (fun p m _ =>
      n ≤ m ∧ (∀ x ∈ p.2, x.id < m) ∧ (p.1, p.2.map (fun x => V x.id)) = literalSpec s) := by
  unfold literalPart
  refine (constWordsM_bwp (literalWords s)).step ?_
  intro xs _ _ _ ⟨_, hxs, hmap⟩
  exact .pure fun _ _ _ => ⟨by omega, hxs, by simp [literalSpec, hmap]⟩

theorem xorL_bwp : ∀ (xs ys : List Wire) {n : Nat} {es : ESt},
    (∀ x ∈ xs, x.id < n) → (∀ y ∈ ys, y.id < n) →
    SemBWP mem sponge C V g true n es (xorL xs ys) (fun zs m _ =>
      n ≤ m ∧ (∀ z ∈ zs, z.id < m) ∧
      zs.map (fun z => V z.id) = xorLSpec (xs.map (fun x => V x.id)) (ys.map (fun y => V y.id)))
  | [], ys, _, _, _, hys => .pure fun _ _ _ => ⟨Nat.le_refl _, hys, rfl⟩
  | _ :: _, [], _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, (fun _ h => by cases h), rfl⟩
  | x :: xs, y :: ys, _, _, hxs, hys => by
    unfold xorL
    have hx := hxs x List.mem_cons_self
    have hy := hys y List.mem_cons_self
    refine (SemBWP.of_semWP (wp_xorW hx hy)).step ?_
    intro z _ _ _ ⟨_, _, _, hz⟩
    refine (xorL_bwp xs ys (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem _ hu)) (by omega))
      (fun u hu => Nat.lt_of_lt_of_le (hys u (List.mem_cons_of_mem _ hu)) (by omega))).step ?_
    intro r _ _ _ ⟨_, hr, hrm⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [xorLSpec, hz, hrm]⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · omega
    · exact hr w hw'

theorem take50_bwp {st : List Wire} {z : Wire} (hst : ∀ w ∈ st, w.id < n) (hz : z.id < n) (hzz : V z.id = 0#64) :
    SemBWP mem sponge C V g true n es (take50 st z) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = take50Spec (st.map (fun w => V w.id))) := by
  unfold take50 k
  dsimp only
  have hget : ∀ i, (st.getD i z).id < n := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : st[i]? with
    | none => exact hz
    | some w => exact hst w (List.mem_of_getElem? h)
  have hval : ∀ i, V (st.getD i z).id = (st.map (fun w => V w.id)).getD i 0#64 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases st[i]? <;> simp [hzz]
  bstep mask hmask
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (hget 6) (by omega)) (by omega))).step ?_
  intro top _ _ _ ⟨_, _, _, htop⟩
  refine .pure fun _ _ _ => ⟨by omega,
    ⟨⟨Nat.lt_of_lt_of_le (hget 0) (by omega), Nat.lt_of_lt_of_le (hget 1) (by omega),
      Nat.lt_of_lt_of_le (hget 2) (by omega), Nat.lt_of_lt_of_le (hget 3) (by omega)⟩,
     Nat.lt_of_lt_of_le (hget 4) (by omega), Nat.lt_of_lt_of_le (hget 5) (by omega), by omega⟩, ?_⟩
  simp only [Node.val, take50Spec, htop, hmask, hval]

theorem packOnePartM_bwp {z : Wire} (hzz : V z.id = 0#64) :
    ∀ (xs : List Wire) (atByte : Nat) (words : Array Wire) {n : Nat} {es : ESt},
      z.id < n → ArrayW.Lt words n → (∀ x ∈ xs, x.id < n) →
      SemBWP mem sponge C V g true n es (packOnePartM z atByte words xs) (fun o m _ =>
        n ≤ m ∧ ArrayW.Lt o m ∧
        o.map (fun w => V w.id) = packOnePartSpec atByte (words.map (fun w => V w.id)) (xs.map (fun w => V w.id)))
  | [], _, _, _, _, _, hw, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, hw, rfl⟩
  | x :: xs, atByte, words, n, es, hz, hw, hxs => by
    unfold packOnePartM
    dsimp only
    have hx := hxs x List.mem_cons_self
    by_cases hsh : ((atByte % 8) * 8 == 0) = true
    · simp only [hsh, ↓reduceIte, pure_bind]
      have hcur : (words[atByte / 8]?.getD z).id < n := hw.getD hz (atByte / 8)
      refine (SemBWP.of_semWP (wp_xorW hcur hx)).step ?_
      intro xored n1 _ _ ⟨hn1, hxored, _, hvx⟩
      have hwords' : ArrayW.Lt ((words.set! (atByte / 8) xored).set! (atByte / 8 + 1) z) n1 :=
        ((hw.mono (by omega)).set! hxored _).set! (by omega) _
      refine (packOnePartM_bwp hzz xs (atByte + 8) _ (by omega) hwords'
        (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem _ hu)) (by omega))).weaken ?_
      intro o m _ _ ⟨hm, ho, hmap⟩
      refine ⟨by omega, ho, ?_⟩
      simp only [List.map_cons, packOnePartSpec, hsh, ↓reduceIte]
      rw [hmap, ArrayW.map_set!, ArrayW.map_set!, hvx, ArrayW.map_getD hzz, hzz]
    · have hshf : ((atByte % 8) * 8 == 0) = false := Bool.eq_false_iff.mpr hsh
      simp only [hshf, Bool.false_eq_true, ↓reduceIte]
      refine (SemBWP.of_semWP (wp_shlW hx)).step ?_
      intro lo n1 _ _ ⟨hn1, hlo, _, hvlo⟩
      refine (SemBWP.of_semWP (wp_shrW (Nat.lt_of_lt_of_le hx (by omega)))).step ?_
      intro hi n2 _ _ ⟨hn2, hhi, _, hvhi⟩
      have hcur : (words[atByte / 8]?.getD z).id < n2 :=
        (hw.mono (by omega)).getD (by omega) (atByte / 8)
      refine (SemBWP.of_semWP (wp_xorW hcur (Nat.lt_of_lt_of_le hlo (by omega)))).step ?_
      intro xored n3 _ _ ⟨hn3, hxored, _, hvx⟩
      have hwords' : ArrayW.Lt ((words.set! (atByte / 8) xored).set! (atByte / 8 + 1) hi) n3 :=
        ((hw.mono (by omega)).set! hxored _).set! (by omega) _
      refine (packOnePartM_bwp hzz xs (atByte + 8) _ (by omega) hwords'
        (fun u hu => Nat.lt_of_lt_of_le (hxs u (List.mem_cons_of_mem _ hu)) (by omega))).weaken ?_
      intro o m _ _ ⟨hm, ho, hmap⟩
      refine ⟨by omega, ho, ?_⟩
      simp only [List.map_cons, packOnePartSpec, hshf, Bool.false_eq_true, ↓reduceIte]
      rw [hmap, ArrayW.map_set!, ArrayW.map_set!, hvx, ArrayW.map_getD hzz, hvlo, hvhi]

theorem packPartsLoop_bwp {z : Wire} (hzz : V z.id = 0#64) :
    ∀ (parts : List Part) (len : Nat) (words : Array Wire) {n : Nat} {es : ESt},
      z.id < n → ArrayW.Lt words n → (∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) →
      SemBWP mem sponge C V g true n es (packPartsLoop z len words parts) (fun r m _ =>
        n ≤ m ∧ ArrayW.Lt r.2 m ∧
        (r.1, r.2.map (fun w => V w.id)) =
          packPartsLoopSpec len (words.map (fun w => V w.id)) (parts.map (fun p => (p.1, p.2.map (fun w => V w.id)))))
  | [], _, _, _, _, _, hw, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, hw, rfl⟩
  | (sz, xs) :: rest, len, words, _, _, hz, hw, hps => by
    unfold packPartsLoop
    refine (packOnePartM_bwp hzz xs len words hz hw (hps _ List.mem_cons_self)).step ?_
    intro words' _ _ _ ⟨hn1, hw', hmap'⟩
    refine (packPartsLoop_bwp hzz rest (len + sz) words' (by omega) hw'
      (fun p hp x hx => Nat.lt_of_lt_of_le (hps p (List.mem_cons_of_mem _ hp) x hx) hn1)).weaken ?_
    intro r m _ _ ⟨hm, hr, hrm⟩
    refine ⟨by omega, hr, ?_⟩
    rw [hrm, hmap']
    rfl

theorem packParts_bwp {parts : List Part} (hps : ∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) :
    SemBWP mem sponge C V g true n es (packParts parts) (fun r m _ =>
      n ≤ m ∧ (∀ x ∈ r.2, x.id < m) ∧
      (r.1, r.2.map (fun w => V w.id)) = packPartsSpec (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))) := by
  unfold packParts k
  dsimp only
  bstep z hz
  refine (packPartsLoop_bwp hz parts 0 _ (by omega)
    (fun i hi => by simp [Array.getElem_replicate]; omega)
    (fun p hp x hx => Nat.lt_of_lt_of_le (hps p hp x hx) (by omega))).step ?_
  intro r m _ _ ⟨_, hr, hrm⟩
  rcases r with ⟨rlen, rwords⟩
  dsimp only at hr hrm ⊢
  refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
  · intro x hx
    have hm' := List.mem_of_mem_take hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm')
    exact hr i hi
  · have hsz : (parts.map (fun p => (p.1, p.2.map (fun w => V w.id)))).foldl (fun n p => n + p.1) 0 =
        parts.foldl (fun n p => n + p.1) 0 := by
      rw [List.foldl_map]
    have hrmap : (Array.replicate ((parts.foldl (fun n p => n + p.1) 0 + 7) / 8 + 1) z).map (fun w => V w.id) =
        Array.replicate ((parts.foldl (fun n p => n + p.1) 0 + 7) / 8 + 1) 0#64 := by
      apply Array.ext
      · simp
      · intro i h1 h2; simp [hz]
    rw [hrmap] at hrm
    unfold packPartsSpec
    dsimp only
    rw [hsz, ← hrm]
    simp only [Prod.mk.injEq, true_and]
    rw [List.map_take, Array.toList_map]

theorem framedLoop_bwp : ∀ (ps : List Part) {n : Nat} {es : ESt},
    (∀ p ∈ ps, ∀ x ∈ p.2, x.id < n) →
    SemBWP mem sponge C V g true n es (framedLoop ps) (fun out m _ =>
      n ≤ m ∧ (∀ p ∈ out, ∀ x ∈ p.2, x.id < m) ∧
      out.map (fun p => (p.1, p.2.map (fun w => V w.id))) =
        framedLoopSpec (ps.map (fun p => (p.1, p.2.map (fun w => V w.id)))))
  | [], _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, (fun _ h => by cases h), rfl⟩
  | p :: ps, _, _, hps => by
    unfold framedLoop k
    bstep lw hlw
    refine (framedLoop_bwp ps (fun q hq x hx => Nat.lt_of_lt_of_le (hps q (List.mem_cons_of_mem _ hq) x hx) (by omega))).step ?_
    intro rest m _ _ ⟨_, hrest, hrm⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [framedLoopSpec, hlw, hrm]⟩
    intro q hq x hx
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp at hx; subst hx; omega
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · exact Nat.lt_of_lt_of_le (hps q List.mem_cons_self x hx) (by omega)
      · exact hrest q hq'' x hx

theorem framed_bwp (label : String) {parts : List Part} (hps : ∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) :
    SemBWP mem sponge C V g true n es (framed label parts) (fun out m _ =>
      n ≤ m ∧ (∀ p ∈ out, ∀ x ∈ p.2, x.id < m) ∧
      out.map (fun p => (p.1, p.2.map (fun w => V w.id))) =
        framedSpec label (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))) := by
  unfold framed
  refine (literalPart_bwp label).step ?_
  intro lp _ _ _ ⟨hn1, hlp, hlm⟩
  refine (framedLoop_bwp (lp :: parts) ?_).weaken ?_
  · intro q hq x hx
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hlp x hx
    · exact Nat.lt_of_lt_of_le (hps q hq' x hx) hn1
  intro out m _ _ ⟨_, hout, hrm⟩
  refine ⟨by omega, hout, ?_⟩
  simpa [framedSpec, hlm] using hrm

theorem absorbBlockM_bwp {words : Array Wire} {z : Wire} {i : Nat} {last : W .mask} (hzz : V z.id = 0#64) :
    ∀ (js : List Nat) (blk : Array Wire) {n : Nat} {es : ESt},
      ArrayW.Lt words n → z.id < n → last.id < n → ArrayW.Lt blk n →
      SemBWP mem sponge C V g true n es (absorbBlockM words z i last js blk) (fun o m _ =>
        n ≤ m ∧ ArrayW.Lt o m ∧ o.size = blk.size + js.length ∧
        o.map (fun w => V w.id) = absorbBlockSpec (words.map (fun w => V w.id)) i ((V last.id).getLsbD 0) js (blk.map (fun w => V w.id)))
  | [], blk, _, _, _, _, _, hblk => .pure fun _ _ _ => ⟨Nat.le_refl _, hblk, by simp, rfl⟩
  | j :: rest, blk, n, es, hw, hz, hlast, hblk => by
    unfold absorbBlockM
    dsimp only
    have hcur : (words[17 * i + j]?.getD z).id < n := hw.getD hz _
    by_cases hj : (j == 16) = true
    · simp only [hj, ↓reduceIte]
      bstep hi hhi
      bstep m1 hm1
      refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le hcur (by omega)) (by omega))).step ?_
      intro w _ _ _ ⟨_, hwid, _, hvw⟩
      refine (absorbBlockM_bwp hzz rest (blk.push w) (hw.mono (by omega)) (by omega) (by omega)
        ((hblk.mono (by omega)).push hwid)).weaken ?_
      intro o m _ _ ⟨hm, ho, hsz, hmap⟩
      refine ⟨by omega, ho, by simp [hsz]; omega, ?_⟩
      unfold absorbBlockSpec
      simp only [hj, ↓reduceIte]
      rw [hmap, Array.map_push, hvw, ArrayW.map_getD hzz, hm1, hhi, hzz]
    · have hjf : (j == 16) = false := Bool.eq_false_iff.mpr hj
      simp only [hjf, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine (absorbBlockM_bwp hzz rest (blk.push (words[17 * i + j]?.getD z)) hw hz hlast
        (hblk.push hcur)).weaken ?_
      intro o m _ _ ⟨hm, ho, hsz, hmap⟩
      refine ⟨by omega, ho, by simp [hsz]; omega, ?_⟩
      unfold absorbBlockSpec
      simp only [hjf, Bool.false_eq_true, ↓reduceIte]
      rw [hmap, Array.map_push, ArrayW.map_getD hzz]

set_option maxHeartbeats 1200000 in
theorem absorbLoop_bwp (hp : IsPerm P sponge) {words : Array Wire} {z len : Wire} (hzz : V z.id = 0#64) :
    ∀ (is : List Nat) (st : List Wire) (out : Node) {n : Nat} {es : ESt},
      ArrayW.Lt words n → z.id < n → len.id < n → st.length = 25 → (∀ w ∈ st, w.id < n) → out.Lt n →
      SemBWP mem sponge C V g true n es (absorbLoop words z len is st out) (fun o m _ =>
        n ≤ m ∧ o.Lt m ∧
        o.val V = absorbLoopSpec P (words.map (fun w => V w.id)) (V len.id) is (st.map (fun w => V w.id)) (out.val V))
  | [], _, out, _, _, _, _, _, _, _, ho => .pure fun _ _ _ => ⟨Nat.le_refl _, ho, rfl⟩
  | i :: rest, st, out, _, _, hw, hz, hlen, hslen, hst, ho => by
    unfold absorbLoop k
    bstep ki hki
    bstep act hact
    bstep ki1 hki1
    refine (SemBWP.of_semWP (wp_leW (by omega) (by omega))).step ?_
    intro last _ _ _ ⟨_, _, _, hlast⟩
    refine (absorbBlockM_bwp hzz (List.range 17) #[] (hw.mono (by omega)) (by omega) (by omega) (fun _ h => by simp at h)).step ?_
    intro blk _ _ _ ⟨_, hblk, hblksz, hblkmap⟩
    have hblkl : ∀ w ∈ blk.toList, w.id < _ := fun w h => by
      obtain ⟨idx, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
      exact hblk idx hi
    refine (xorL_bwp blk.toList st hblkl (fun w hw' => Nat.lt_of_lt_of_le (hst w hw') (by omega))).step ?_
    intro xored _ _ _ ⟨_, hxl, hxmap⟩
    have hxlen : xored.length = 25 := by
      have := congrArg List.length hxmap
      simp only [List.length_map] at this
      have hxl_spec : ∀ (a b : List Word), a.length ≤ b.length → (xorLSpec a b).length = b.length := by
        intro a; induction a with
        | nil => intro b _; rfl
        | cons _ as ih => intro b h; cases b with
          | nil => simp at h
          | cons _ bs => simp [xorLSpec, ih bs (Nat.le_of_succ_le_succ h)]
      rw [hxl_spec _ _ (by simp [Array.length_toList, hblksz, hslen])] at this
      simpa [hslen] using this
    refine (permW_bwp hp hxlen hxl).step ?_
    intro st' _ _ _ ⟨_, ⟨hst'len, hst'⟩, hpmap⟩
    refine (take50_bwp hst' (by omega) hzz).step ?_
    intro cand _ _ _ ⟨_, hcand, hcandv⟩
    refine (selectM_bwp (by omega) hcand (ho.mono (by omega))).step ?_
    intro out' _ _ _ ⟨_, hout', hout'v⟩
    refine (absorbLoop_bwp hp hzz rest st' out' (hw.mono (by omega)) (by omega) (by omega) hst'len
      (fun w hw' => Nat.lt_of_lt_of_le (hst' w hw') (by omega)) hout').weaken ?_
    intro o m _ _ ⟨hm, hbo, hbo_v⟩
    refine ⟨by omega, hbo, ?_⟩
    have hemp : (#[] : Array Wire).map (fun w => V w.id) = #[] := by simp
    rw [hbo_v, hout'v, hcandv, hpmap, hxmap, ← Array.toList_map, hblkmap, hemp, hlast,
      hact, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hki1, hki]
    rfl

theorem absorbM_bwp (hp : IsPerm P sponge) {parts : List Part} {len : Wire}
    (hps : ∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) (hlen : len.id < n) :
    SemBWP mem sponge C V g true n es (absorbM parts len) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.val V = absorbSpec P (parts.map (fun p => (p.1, p.2.map (fun w => V w.id)))) (V len.id)) := by
  unfold absorbM k
  refine (packParts_bwp hps).step ?_
  intro pk _ _ _ ⟨_, hpk, hpkv⟩
  rcases pk with ⟨size, packed⟩
  dsimp only at hpk hpkv ⊢
  bstep z hz
  refine (take50_bwp (fun w hw => by simp at hw; subst hw; omega) (by omega) hz).step ?_
  intro out0 _ _ _ ⟨_, hout0, hout0v⟩
  refine (absorbLoop_bwp hp hz (List.range ((size + 135) / 136)) (List.replicate 25 z) out0
    (fun i hi => Nat.lt_of_lt_of_le (hpk _ (by simp)) (by omega)) (by omega) (by omega) (List.length_replicate)
    (fun w hw => by simp at hw; subst hw; omega) hout0).weaken ?_
  intro o m _ _ ⟨hm, ho, hov⟩
  refine ⟨by omega, ho, ?_⟩
  unfold absorbSpec
  have h1 : size = (packPartsSpec (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))).1 :=
    congrArg Prod.fst hpkv
  have h2 : packed.toArray.map (fun w => V w.id) =
      (packPartsSpec (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))).2.toArray := by
    rw [← congrArg Prod.snd hpkv, ← List.map_toArray]
  have h3 : (List.replicate 25 z).map (fun w => V w.id) = List.replicate 25 0#64 := by
    simp [hz]
  rw [hov, hout0v, h1, h2, h3]

theorem rawM_bwp (hp : IsPerm P sponge) {parts : List Part}
    (hps : ∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) :
    SemBWP mem sponge C V g true n es (rawM parts) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.val V = rawSpec P (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))) := by
  unfold rawM k
  dsimp only
  bstep d31 hd31
  bstep kn hkn
  refine (absorbM_bwp hp (parts := parts ++ [(1, [d31])]) (len := kn) ?_ (by omega)).weaken ?_
  · intro p hp' x hx
    rcases List.mem_append.mp hp' with h1 | h2
    · exact Nat.lt_of_lt_of_le (hps p h1 x hx) (by omega)
    · simp at h2; subst h2; simp at hx; subst hx; omega
  intro o m _ _ ⟨hm, ho, hov⟩
  refine ⟨by omega, ho, ?_⟩
  have hsz : (parts.map (fun p => (p.1, p.2.map (fun w => V w.id)))).foldl (fun i p => i + p.1) 1 =
      parts.foldl (fun i p => i + p.1) 1 := by rw [List.foldl_map]
  simpa [rawSpec, hd31, hkn, hsz] using hov

theorem hash32FramedM_bwp (hp : IsPerm P sponge) (label : String) {parts : List Part}
    (hps : ∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) :
    SemBWP mem sponge C V g true n es (hash32FramedM label parts) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = hash32FramedSpec P label (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))) := by
  unfold hash32FramedM
  refine (framed_bwp label hps).step ?_
  intro fs _ _ _ ⟨_, hfs, hfm⟩
  refine (rawM_bwp hp hfs).step ?_
  intro r _ _ _ ⟨_, hr, hrv⟩
  refine .pure fun _ _ _ => ⟨by omega, hr.lo, ?_⟩
  unfold hash32FramedSpec d50Lo
  rw [← hfm, ← hrv]
  rfl

theorem chunksWordLoop_bwp {tailWords : List Wire} {z : Wire} {inside first second : W .mask}
    (hzz : V z.id = 0#64) :
    ∀ (ws : List Wire) (j : Nat) (acc : Array Wire) {n : Nat} {es : ESt},
      (∀ w ∈ tailWords, w.id < n) → z.id < n → inside.id < n → first.id < n → second.id < n →
      (∀ w ∈ ws, w.id < n) → ArrayW.Lt acc n →
      SemBWP mem sponge C V g true n es (chunksWordLoop tailWords z inside first second j ws acc) (fun o m _ =>
        n ≤ m ∧ ArrayW.Lt o m ∧
        o.map (fun w => V w.id) = chunksWordSpec (tailWords.map (fun w => V w.id))
          ((V inside.id).getLsbD 0) ((V first.id).getLsbD 0) ((V second.id).getLsbD 0)
          j (ws.map (fun w => V w.id)) (acc.map (fun w => V w.id)))
  | [], _, _, _, _, _, _, _, _, _, _, hacc => .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, rfl⟩
  | w :: ws, j, acc, _, _, htw, hz, hins, hfir, hsec, hws, hacc => by
    unfold chunksWordLoop
    have hget : ∀ k, (tailWords.getD k z).id < _ := fun k => by
      rw [List.getD_eq_getElem?_getD]
      cases h : tailWords[k]? with
      | none => exact hz
      | some u => exact htw u (List.mem_of_getElem? h)
    have hval : ∀ k, V (tailWords.getD k z).id = (tailWords.map (fun u => V u.id)).getD k 0#64 := fun k => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases tailWords[k]? <;> simp [hzz]
    refine (SemBWP.of_semWP (wp_muxW hsec (hget (j + 4)) hz)).step ?_
    intro t2 _ _ _ ⟨_, ht2, _, hvt2⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (Nat.lt_of_lt_of_le (hget j) (by omega)) ht2)).step ?_
    intro t _ _ _ ⟨_, ht, _, hvt⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (Nat.lt_of_lt_of_le (hws w List.mem_cons_self) (by omega)) ht)).step ?_
    intro v _ _ _ ⟨_, hv, _, hvv⟩
    refine (chunksWordLoop_bwp hzz ws (j + 1) (acc.push v)
      (fun u hu => Nat.lt_of_lt_of_le (htw u hu) (by omega)) (by omega) (by omega) (by omega) (by omega)
      (fun u hu => Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) (by omega))
      ((hacc.mono (by omega)).push hv)).weaken ?_
    intro o m _ _ ⟨hm, ho, hmap⟩
    refine ⟨by omega, ho, ?_⟩
    rw [hmap, Array.map_push, hvv, hvt, hvt2, hval, hval, hzz]
    rfl

theorem chunksLoop_bwp {base count : Wire} {capacity : Nat} {tailWords : List Wire} {z : Wire}
    (hzz : V z.id = 0#64) :
    ∀ (is : List Nat) (body : Array Wire) {n : Nat} {es : ESt},
      base.id < n → count.id < n → (∀ w ∈ tailWords, w.id < n) → z.id < n → ArrayW.Lt body n →
      SemBWP mem sponge C V g true n es (chunksLoop base count capacity tailWords z is body) (fun o m _ =>
        n ≤ m ∧ ArrayW.Lt o m ∧
        o.map (fun w => V w.id) = chunksLoopSpec mem (V base.id) (V count.id) capacity
          (tailWords.map (fun w => V w.id)) is (body.map (fun w => V w.id)))
  | [], _, _, _, _, _, _, _, hbody => .pure fun _ _ _ => ⟨Nat.le_refl _, hbody, rfl⟩
  | i :: rest, body, n, es, hbase, hcount, htw, hz, hbody => by
    unfold chunksLoop k
    bstep pos hpos
    bstep inside hins
    bstep first hfir
    bstep c1 hc1
    bstep second hsec
    have finish : ∀ (d : DW) {m1 : Nat} {es1 : ESt},
        n ≤ m1 → d.Lt m1 → pos.id < m1 → inside.id < m1 → first.id < m1 → second.id < m1 →
        d.v V = (if i < capacity then recAt mem (V base.id + BitVec.ofNat 64 (2 * i)) else Dg.zero) →
        SemBWP mem sponge C V g true m1 es1
          (do let body' ← chunksWordLoop tailWords z inside first second 0 d.wires body
              chunksLoop base count capacity tailWords z rest body')
          (fun o m _ =>
            n ≤ m ∧ ArrayW.Lt o m ∧
            o.map (fun w => V w.id) = chunksLoopSpec mem (V base.id) (V count.id) capacity
              (tailWords.map (fun w => V w.id)) (i :: rest) (body.map (fun w => V w.id))) := by
      intro d m1 es1 hm1 hd hpos1 hins1 hfir1 hsec1 hdv
      obtain ⟨hd1, hd2, hd3, hd4⟩ := hd
      have hdw : ∀ w ∈ d.wires, w.id < m1 := by
        intro w hw; simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> omega
      refine (chunksWordLoop_bwp hzz d.wires 0 body
        (fun u hu => Nat.lt_of_lt_of_le (htw u hu) hm1) (by omega) hins1 hfir1 hsec1
        hdw (hbody.mono hm1)).step ?_
      intro body' _ _ _ ⟨_, hbody', hbm⟩
      refine (chunksLoop_bwp hzz rest body' (by omega) (by omega)
        (fun u hu => Nat.lt_of_lt_of_le (htw u hu) (by omega)) (by omega) hbody').weaken ?_
      intro o m _ _ ⟨hm, ho, hom⟩
      refine ⟨by omega, ho, ?_⟩
      have hdmap : d.wires.map (fun w => V w.id) = (d.v V).words := rfl
      rw [hom, hbm, hdmap, hdv, hins, hfir, hsec, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
        maskOf_getLsbD_zero, hpos, hc1]
      rfl
    by_cases hic : i < capacity
    · simp only [hic, ↓reduceIte]
      bstep ptr hptr
      refine (readD_bwp (by omega)).step ?_
      intro d _ _ _ ⟨_, hdLt, hd⟩
      exact finish d (by omega) hdLt (by omega) (by omega) (by omega) (by omega)
        (by simp [hic, hd rfl, hptr])
    · simp only [hic, ↓reduceIte, pure_bind]
      exact finish ⟨z, z, z, z⟩ (by omega) ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
        (by omega) (by omega) (by omega) (by omega)
        (by simp [hic, DW.v, hzz, Dg.zero])

theorem chunksM_bwp (hp : IsPerm P sponge) (label : String) {parts : List Part} {base count : Wire}
    (capacity : Nat) {suffix : Option Node}
    (hps : ∀ p ∈ parts, ∀ x ∈ p.2, x.id < n) (hbase : base.id < n) (hcount : count.id < n)
    (hsuf : ∀ d, suffix = some d → d.Lt n) :
    SemBWP mem sponge C V g true n es (chunksM label parts base count capacity suffix) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.val V = chunksSpec P mem label (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))
        (V base.id) (V count.id) capacity (suffix.map (Node.val V))) := by
  unfold chunksM k
  bstep bytes hbytes
  refine (framed_bwp label (fun p hp' x hx => Nat.lt_of_lt_of_le (hps p hp' x hx) (by omega))).step ?_
  intro fs _ _ _ ⟨_, hfs, hfm⟩
  have finish : ∀ (rest : List Part) {m1 : Nat} {es1 : ESt},
      n ≤ m1 → bytes.id < m1 → (∀ p ∈ fs, ∀ x ∈ p.2, x.id < m1) →
      (∀ p ∈ rest, ∀ x ∈ p.2, x.id < m1) →
      rest.map (fun p => (p.1, p.2.map (fun w => V w.id))) =
        (match suffix.map (Node.val V) with
         | none => []
         | some d => [(8, [BitVec.ofNat 64 50]), (50, d50Limbs d)]) →
      SemBWP mem sponge C V g true m1 es1
        (do let d31 ← constW (BitVec.ofNat 64 31)
            let pk ← packParts (rest ++ [(1, [d31])])
            let z ← constW (BitVec.ofNat 64 0)
            let body ← chunksLoop base count capacity pk.2 z (List.range (capacity + 2)) #[]
            let total ← addKW bytes (BitVec.ofNat 64 ((fs ++ [(8, [bytes])]).foldl (fun (i : Nat) (p : Part) => i + p.1) pk.1))
            absorbM ((fs ++ [(8, [bytes])]) ++ [(body.size * 8, body.toList)]) total)
        (fun o m _ =>
          n ≤ m ∧ o.Lt m ∧
          o.val V = chunksSpec P mem label (parts.map (fun p => (p.1, p.2.map (fun w => V w.id))))
            (V base.id) (V count.id) capacity (suffix.map (Node.val V))) := by
    intro rest m1 es1 hm1 hbytes1 hfs1 hrest hrestm
    bstep d31 hd31
    refine (packParts_bwp (parts := rest ++ [(1, [d31])]) ?_).step ?_
    · intro p hp' x hx
      rcases List.mem_append.mp hp' with h1 | h2
      · exact Nat.lt_of_lt_of_le (hrest p h1 x hx) (by omega)
      · simp at h2; subst h2; simp at hx; subst hx; omega
    intro pk _ _ _ ⟨_, hpk, hpkv⟩
    bstep z hz
    refine (chunksLoop_bwp hz (List.range (capacity + 2)) #[] (by omega) (by omega)
      (fun u hu => Nat.lt_of_lt_of_le (hpk u hu) (by omega)) (by omega) (fun _ h => by simp at h)).step ?_
    intro body _ _ _ ⟨_, hbody, hbodym⟩
    bstep total htotal
    refine (absorbM_bwp hp (parts := (fs ++ [(8, [bytes])]) ++ [(body.size * 8, body.toList)]) (len := total)
      (fun p hp' x hx => by
        rcases List.mem_append.mp hp' with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact Nat.lt_of_lt_of_le (hfs1 p h1a x hx) (by omega)
          · simp at h1b; subst h1b; simp at hx; subst hx; omega
        · simp at h2; subst h2
          obtain ⟨idx, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
          exact Nat.lt_of_lt_of_le (hbody idx hi) (by omega))
      (by omega)).weaken ?_
    intro o m _ _ ⟨hm, ho, hov⟩
    refine ⟨by omega, ho, ?_⟩
    unfold chunksSpec
    have hpk1 : pk.1 = (packPartsSpec ((match suffix.map (Node.val V) with
        | none => [] | some d => [(8, [BitVec.ofNat 64 50]), (50, d50Limbs d)]) ++ [(1, [BitVec.ofNat 64 31])])).1 := by
      have := congrArg Prod.fst hpkv; simpa [hrestm, hd31] using this
    have hpk2 : pk.2.map (fun w => V w.id) = (packPartsSpec ((match suffix.map (Node.val V) with
        | none => [] | some d => [(8, [BitVec.ofNat 64 50]), (50, d50Limbs d)]) ++ [(1, [BitVec.ofNat 64 31])])).2 := by
      have := congrArg Prod.snd hpkv; simpa [hrestm, hd31] using this
    have hfold : (fs ++ [(8, [bytes])]).foldl (fun (i : Nat) (p : Part) => i + p.1) pk.1 =
        (framedSpec label (parts.map (fun (p : Part) => (p.1, p.2.map (fun (w : Wire) => V w.id)))) ++
          [(8, [V count.id <<< (5 : UInt8).toNat])]).foldl (fun (i : Nat) (p : SpecPart) => i + p.1)
          (packPartsSpec ((match suffix.map (Node.val V) with
            | none => [] | some d => [(8, [BitVec.ofNat 64 50]), (50, d50Limbs d)]) ++ [(1, [BitVec.ofNat 64 31])])).1 := by
      rw [← hfm, ← hpk1]
      simp only [List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    have hbd_sz : body.size = (body.map (fun w => V w.id)).size := by simp
    have hemp : (#[] : Array Wire).map (fun w => V w.id) = #[] := by simp
    rw [hov, htotal, hbytes, hfold, hbd_sz, List.map_append, List.map_append, List.map_singleton,
      List.map_singleton, List.map_singleton, hfm, hbytes, ← Array.toList_map, hbodym, hemp, hpk2]
  cases hsf : suffix with
  | none =>
    dsimp only
    simp only [pure_bind]
    rw [← hsf]
    exact finish [] (by omega) (by omega) hfs (fun _ h => by cases h) (by simp [hsf])
  | some d =>
    dsimp only
    bstep c50 hc50
    simp only [pure_bind]
    rw [← hsf]
    obtain ⟨⟨hd1, hd2, hd3, hd4⟩, hd5, hd6, hd7⟩ := hsuf d hsf
    refine finish [(8, [c50]), (50, limbs d)] (by omega) (by omega)
      (fun p hp' x hx => Nat.lt_of_lt_of_le (hfs p hp' x hx) (by omega)) ?_
      (by simp [hsf, limbs, DW.wires, d50Limbs, Node.val, hc50])
    intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp at hx; subst hx; omega
    · simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem quadBlkLoop_bwp {ws : Array Wire} {z : Wire} (hzz : V z.id = 0#64) :
    ∀ (is : List Nat) (blk : Array Wire) {n : Nat} {es : ESt},
      ArrayW.Lt ws n → z.id < n → ArrayW.Lt blk n →
      SemBWP mem sponge C V g true n es (quadBlkLoop ws z is blk) (fun o m _ =>
        n ≤ m ∧ ArrayW.Lt o m ∧ o.size = blk.size + is.length ∧
        o.map (fun w => V w.id) = quadBlkSpec (ws.map (fun w => V w.id)) is (blk.map (fun w => V w.id)))
  | [], blk, _, _, _, _, hblk => .pure fun _ _ _ => ⟨Nat.le_refl _, hblk, by simp, rfl⟩
  | i :: rest, blk, _, _, hws, hz, hblk => by
    unfold quadBlkLoop
    refine (SemBWP.of_semWP (wp_shrW (hws.getD hz (i - 1)))).step ?_
    intro prev _ _ _ ⟨_, _, _, hprev⟩
    refine (SemBWP.of_semWP (wp_shlW ((hws.mono (by omega)).getD (by omega) i))).step ?_
    intro cur _ _ _ ⟨_, _, _, hcur⟩
    refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
    intro w _ _ _ ⟨_, hwid, _, hvw⟩
    refine (quadBlkLoop_bwp hzz rest (blk.push w) (hws.mono (by omega)) (by omega) ((hblk.mono (by omega)).push hwid)).weaken ?_
    intro o m _ _ ⟨hm, ho, hsz, hmap⟩
    refine ⟨by omega, ho, by simp [hsz]; omega, ?_⟩
    rw [hmap, Array.map_push, hvw, hprev, hcur, ArrayW.map_getD hzz, ArrayW.map_getD hzz]
    rfl

set_option maxHeartbeats 1200000 in
theorem quadNodeM_bwp (hp : IsPerm P sponge) {c0 c1 c2 c3 : DW}
    (h0 : c0.Lt n) (h1 : c1.Lt n) (h2 : c2.Lt n) (h3 : c3.Lt n) :
    SemBWP mem sponge C V g true n es (quadNodeM c0 c1 c2 c3) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = quadNodeSpec P (c0.v V) (c1.v V) (c2.v V) (c3.v V)) := by
  obtain ⟨h0a, h0b, h0c, h0d⟩ := h0
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
  obtain ⟨h2a, h2b, h2c, h2d⟩ := h2
  obtain ⟨h3a, h3b, h3c, h3d⟩ := h3
  let ws : Array Wire := #[c0.a, c0.b, c0.c, c0.d, c1.a, c1.b, c1.c, c1.d,
                           c2.a, c2.b, c2.c, c2.d, c3.a, c3.b, c3.c, c3.d]
  have hws : ArrayW.Lt ws n := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                 i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by
                 simp [ws] at hi; omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ws] <;> omega
  unfold quadNodeM k
  bstep z hz
  bstep tag htag
  refine (SemBWP.of_semWP (wp_shlW ((hws.mono (by omega)).getD (by omega) 0))).step ?_
  intro s0 _ _ _ ⟨_, _, _, hs0⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro w0 _ _ _ ⟨_, hw0, _, hvw0⟩
  refine (quadBlkLoop_bwp hz (List.range' 1 15) #[w0] (hws.mono (by omega)) (by omega)
    (fun i hi => by simp at hi; subst hi; exact hw0)).step ?_
  intro blk _ _ _ ⟨_, hblk, hblksz, hblkmap⟩
  bstep pad hpad
  refine (SemBWP.of_semWP (wp_shrW ((hws.mono (by omega)).getD (by omega) 15))).step ?_
  intro s15 _ _ _ ⟨_, _, _, hs15⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro w16 _ _ _ ⟨_, hw16, _, hvw16⟩
  have hlen25 : ((blk.push w16).toList ++ List.replicate 8 z).length = 25 := by
    simp [hblksz]
  refine (permW_bwp hp hlen25 (fun w hw' => by
    rcases List.mem_append.mp hw' with h1' | h2'
    · obtain ⟨idx, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1')
      exact ((hblk.mono (by omega)).push hw16) idx hi
    · simp at h2'; subst h2'; omega)).step ?_
  intro st m _ hpm_le ⟨_, ⟨_, hst⟩, hpmap⟩
  have hget : ∀ i, (st.getD i z).id < m := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : st[i]? with
    | none => simp only [Option.getD_none]; omega
    | some w => simp only [Option.getD_some]; exact hst w (List.mem_of_getElem? h)
  have hval : ∀ i, V (st.getD i z).id = (st.map (fun w => V w.id)).getD i 0#64 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases st[i]? <;> simp [hz]
  refine .pure fun _ _ _ => ⟨by omega,
    ⟨by dsimp; exact Nat.lt_of_lt_of_le (hget 0) (by omega),
     by dsimp; exact Nat.lt_of_lt_of_le (hget 1) (by omega),
     by dsimp; exact Nat.lt_of_lt_of_le (hget 2) (by omega),
     by dsimp; exact Nat.lt_of_lt_of_le (hget 3) (by omega)⟩, ?_⟩
  have hws_map : ws.map (fun w => V w.id) =
      #[(c0.v V).a, (c0.v V).b, (c0.v V).c, (c0.v V).d, (c1.v V).a, (c1.v V).b, (c1.v V).c, (c1.v V).d,
        (c2.v V).a, (c2.v V).b, (c2.v V).c, (c2.v V).d, (c3.v V).a, (c3.v V).b, (c3.v V).c, (c3.v V).d] := by
    simp [ws, DW.v]
  unfold quadNodeSpec
  simp only [DW.v, hval, hpmap, List.map_append, ← Array.toList_map, Array.map_push, hblkmap,
    Array.map_singleton, hvw16, hs15, hpad, ArrayW.map_getD hz, hvw0, htag, hs0, hws_map,
    List.map_replicate, hz]

theorem ltLimbsM_bwp : ∀ (ps : List (Wire × Wire)) (r : W .mask) {n : Nat} {es : ESt},
    (∀ p ∈ ps, p.1.id < n ∧ p.2.id < n) → r.id < n →
    SemBWP mem sponge C V g true n es (ltLimbsM ps r) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧
      (V o.id).getLsbD 0 = ltWordsSpec (ps.map (fun p => (V p.1.id, V p.2.id))) ((V r.id).getLsbD 0))
  | [], r, _, _, _, hr => .pure fun _ _ _ => ⟨Nat.le_refl _, hr, rfl⟩
  | (x, y) :: rest, r, n0, es, hps, hr => by
    unfold ltLimbsM
    have ⟨hx, hy⟩ : x.id < n0 ∧ y.id < n0 := hps (x, y) List.mem_cons_self
    refine (SemBWP.of_semWP (wp_ltW hx hy)).step ?_
    intro lt n1 _ hn1 ⟨_, hltId, _, hlt⟩
    refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le hx hn1) (Nat.lt_of_lt_of_le hy hn1))).step ?_
    intro eq n2 _ hn2 ⟨_, heqId, _, heq⟩
    refine (SemBWP.of_semWP (wp_andW heqId (Nat.lt_of_lt_of_le hr (Nat.le_trans hn1 hn2)))).step ?_
    intro an n3 _ hn3 ⟨_, hanId, _, han⟩
    refine (SemBWP.of_semWP (wp_orW (Nat.lt_of_lt_of_le hltId (Nat.le_trans hn2 hn3)) hanId)).step ?_
    intro r' n4 _ hn4 ⟨_, hr'Id, _, hr'⟩
    refine (ltLimbsM_bwp rest r' (fun p hp' => by
      have ⟨h1, h2⟩ := hps p (List.mem_cons_of_mem _ hp'); exact ⟨by omega, by omega⟩) hr'Id).weaken ?_
    intro o m _ _ ⟨hm, ho, hov⟩
    refine ⟨by omega, ho, ?_⟩
    rw [hov, hr', BitVec.getLsbD_or, han, BitVec.getLsbD_and, hlt, heq,
      maskOf_getLsbD_zero, maskOf_getLsbD_zero]
    rfl

theorem ltNode_bwp {a b : Node} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (ltNode a b) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ (V o.id).getLsbD 0 = decide (d50Val (a.val V) < d50Val (b.val V))) := by
  obtain ⟨⟨ha1, ha2, ha3, ha4⟩, ha5, ha6, ha7⟩ := ha
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hb5, hb6, hb7⟩ := hb
  unfold ltNode
  bstep r0 hr0
  refine (ltLimbsM_bwp ((limbs a).tail.zip (limbs b).tail) r0 ?_ (by omega)).weaken ?_
  · intro p hp'
    simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega⟩
  intro o m _ _ ⟨hm, ho, hov⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hov, hr0, maskOf_getLsbD_zero]
  exact ltNode_spec_iff (a.val V) (b.val V)

theorem keyM_bwp (hp : IsPerm P sponge) {nf : DW} (hnf : nf.Lt n) :
    SemBWP mem sponge C V g true n es (keyM nf) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = keySpec P (nf.v V) ∧ Canonical (o.val V)) := by
  obtain ⟨hnf1, hnf2, hnf3, hnf4⟩ := hnf
  unfold keyM k
  refine (literalPart_bwp "DRG-GNF/v1").step ?_
  intro lp _ _ _ ⟨_, hlp, hlm⟩
  refine (rawM_bwp hp (parts := [lp, (32, nf.wires)]) ?_).step ?_
  · intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hlp x hx
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  intro x _ _ _ ⟨_, hx, hxv⟩
  obtain ⟨⟨hx1, hx2, hx3, hx4⟩, hx5, hx6, hx7⟩ := hx
  bstep top htop
  bstep c254 hc254
  refine (SemBWP.of_semWP (wp_leW (by omega) (by omega))).step ?_
  intro wrap _ _ _ ⟨_, _, _, hwrap⟩
  bstep g1 hg1
  bstep csub hcsub
  bstep gsub hgsub
  bstep g2 hg2
  refine .pure fun _ _ _ => ⟨by omega,
    ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
     by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_, ?_⟩
  · have hxv' : x.val V = rawSpec P [literalSpec "DRG-GNF/v1", (32, (nf.v V).words)] := by
      simpa [hlm, DW.wires, DW.v, Dg.words] using hxv
    simp only [Node.val, keySpec, ← hxv', hg2, hwrap, maskOf_getLsbD_zero, hc254, htop, hgsub, hg1, hcsub]
  · have hxv' : x.val V = rawSpec P [literalSpec "DRG-GNF/v1", (32, (nf.v V).words)] := by
      simpa [hlm, DW.wires, DW.v, Dg.words] using hxv
    have heq : (Node.mk x.lo x.e x.f g2).val V = keySpec P (nf.v V) := by
      simp only [Node.val, keySpec, ← hxv', hg2, hwrap, maskOf_getLsbD_zero, hc254, htop, hgsub, hg1, hcsub]
    rw [heq]
    exact keySpec_canonical P (nf.v V)

theorem emptyM_bwp (i : Nat) :
    SemBWP mem sponge C V g true n es (emptyM i) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = emptyTable[i]?.getD (headD50 [])) := by
  unfold emptyM
  dsimp only
  refine (constDg_bwp _).step ?_
  intro lo _ _ _ ⟨_, hlo, hvlo⟩
  bstep e he
  bstep f hf
  bstep g1 hg1
  refine .pure fun _ _ _ => ⟨by omega, ⟨hlo.mono (by omega), by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
  have hv := hvlo
  simp only [DW.v, Dg.mk.injEq] at hv
  simp only [Node.val, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, he, hf, hg1]

def Tree.Lt (t : Tree) (n : Nat) : Prop :=
  t.depth.id < n ∧ t.root.Lt n ∧ t.next.id < n

def Tree.toV (V : Nat → Word) (t : Tree) : VState D50 :=
  ⟨(V t.depth.id).toNat, t.root.val V, (V t.next.id).toNat⟩

theorem growLookupM_bwp {depth : Wire} (hd : depth.id < n) :
    ∀ (ds : List Nat) (cap : Wire) (empty : Node) {n : Nat} {es : ESt},
      depth.id < n → cap.id < n → empty.Lt n → (∀ i ∈ ds, i ≤ maxDepth) →
      SemBWP mem sponge C V g true n es (growLookupM depth ds cap empty) (fun r m _ =>
        n ≤ m ∧ r.1.id < m ∧ r.2.Lt m ∧
        ((V depth.id).toNat ∈ ds →
          V r.1.id = BitVec.ofNat 64 (2 ^ (V depth.id).toNat) ∧
          r.2.val V = emptyTable[(V depth.id).toNat]?.getD (headD50 [])) ∧
        ((V depth.id).toNat ∉ ds → V r.1.id = V cap.id ∧ r.2.val V = empty.val V))
  | [], cap, empty, _, _, _, hcap, hemp, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hcap, hemp, (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩)⟩
  | i :: rest, cap, empty, _, _, hd', hcap, hemp, hds => by
    unfold growLookupM k
    bstep ki hki
    bstep hit hhit
    bstep kc hkc
    bstep cap' hcap'
    refine (emptyM_bwp i).step ?_
    intro ei _ _ _ ⟨_, hei, hvei⟩
    refine (selectM_bwp (by omega) hei (hemp.mono (by omega))).step ?_
    intro empty' _ _ _ ⟨_, hemp', hvemp'⟩
    refine (growLookupM_bwp hd rest cap' empty' (by omega) (by omega) hemp'
      (fun j hj => hds j (List.mem_cons_of_mem _ hj))).weaken ?_
    intro r m _ _ ⟨hm, hr1, hr2, hin, hout⟩
    have hi_le : i ≤ maxDepth := hds i List.mem_cons_self
    have hi_small : (BitVec.ofNat 64 i).toNat = i := by
      simp [BitVec.toNat_ofNat, maxDepth] at *; omega
    refine ⟨by omega, hr1, hr2, ?_, ?_⟩
    · intro hmem
      by_cases hrest : (V depth.id).toNat ∈ rest
      · exact hin hrest
      · have hdi : (V depth.id).toNat = i := by
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact h1
          · exact False.elim (hrest h2)
        have hdeq : V depth.id = BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq; rw [hdi, hi_small]
        obtain ⟨hc_eq, he_eq⟩ := hout hrest
        rw [hc_eq, he_eq, hcap', hvemp', hhit, maskOf_getLsbD_zero, hki, hdeq]
        simp [hkc, hvei, hi_small]
    · intro hnot
      have hne_i : (V depth.id).toNat ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot_rest : (V depth.id).toNat ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      have hdeq : V depth.id ≠ BitVec.ofNat 64 i := fun h => hne_i (by rw [h, hi_small])
      obtain ⟨hc_eq, he_eq⟩ := hout hnot_rest
      rw [hc_eq, he_eq, hcap', hvemp', hhit, maskOf_getLsbD_zero, hki]
      simp [hdeq]

theorem growM_bwp (hp : IsPerm P sponge) (htbl : EmptyTableValid P) {t : Tree} (ht : t.Lt n) :
    SemBWP mem sponge C V g true n es (growM t) (fun t' m _ =>
      n ≤ m ∧ t'.Lt m ∧
      startDepth ≤ (V t.depth.id).toNat ∧ (V t.depth.id).toNat ≤ maxDepth ∧
      0 < (V t.next.id).toNat ∧
      Ready (gapLeaf P) (pair P 27) (t.toV V) (t'.toV V) ∧
      (V t'.next.id).toNat < 2 ^ (V t'.depth.id).toNat ∧
      startDepth ≤ (V t'.depth.id).toNat ∧ (V t'.depth.id).toNat ≤ maxDepth) := by
  obtain ⟨hd, hroot, hnext⟩ := ht
  unfold growM k
  bstep ks hks
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hge_s⟩
  bstep km hkm
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hle_m⟩
  bstep kz hkz
  bstep uPos hpos_n
  bstep cap0 hcap0
  refine (emptyM_bwp startDepth).step ?_
  intro empty0 _ _ _ ⟨_, hemp0, hvemp0⟩
  refine (growLookupM_bwp (by omega) (List.range' (startDepth + 1) (maxDepth - startDepth)) cap0 empty0
    (by omega) (by omega) hemp0 (fun j hj => by rw [List.mem_range'] at hj; unfold startDepth maxDepth at *; omega)).step ?_
  intro ce _ _ _ ⟨_, hcap, hemp, hin, hout⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) hcap)).step ?_
  intro _ _ _ _ ⟨_, _, hle_cap⟩
  bstep full hfull
  bstep km2 hkm2
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hlt_max⟩
  bstep d1 hd1
  bstep depth' hdepth'
  refine (pairM_bwp hp 27 (hroot.mono (by omega)) (hemp.mono (by omega))).step ?_
  intro grown _ _ _ ⟨_, hgrown, hvgrown, _⟩
  refine (selectM_bwp (by omega) hgrown (hroot.mono (by omega))).step ?_
  intro root' _ _ _ ⟨_, hroot', hvroot'⟩
  refine .pure fun _ _ _ => ?_
  have hd_ge : startDepth ≤ (V t.depth.id).toNat := by simpa [hks, startDepth] using hge_s rfl
  have hd_le : (V t.depth.id).toNat ≤ maxDepth := by simpa [hkm, maxDepth] using hle_m rfl
  have hn_pos : 0 < (V t.next.id).toNat := by simpa [hkz] using hpos_n
  have hcap_val : V ce.1.id = BitVec.ofNat 64 (2 ^ (V t.depth.id).toNat) ∧
      ce.2.val V = emptyTable[(V t.depth.id).toNat]?.getD (headD50 []) := by
    by_cases h16 : (V t.depth.id).toNat = startDepth
    · have hnot : (V t.depth.id).toNat ∉ List.range' (startDepth + 1) (maxDepth - startDepth) := by
        rw [List.mem_range']; omega
      obtain ⟨h1, h2⟩ := hout hnot
      rw [h1, h2, hcap0, hvemp0, h16]
      exact ⟨rfl, rfl⟩
    · have hmem : (V t.depth.id).toNat ∈ List.range' (startDepth + 1) (maxDepth - startDepth) := by
        rw [List.mem_range']; unfold startDepth maxDepth at *
        exact ⟨(V t.depth.id).toNat - 17, by omega, by omega⟩
      exact hin hmem
  have hpow_lt : 2 ^ (V t.depth.id).toNat < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by decide) (by unfold maxDepth at *; omega)
  have hcap_nat : (V ce.1.id).toNat = 2 ^ (V t.depth.id).toNat := by
    rw [hcap_val.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow_lt]
  have hn_le : (V t.next.id).toNat ≤ 2 ^ (V t.depth.id).toNat := by
    rw [← hcap_nat]; exact hle_cap rfl
  refine ⟨by omega, ⟨by dsimp; omega, hroot', by dsimp; omega⟩, hd_ge, hd_le, hn_pos, ?_, ?_, ?_, ?_⟩
  · by_cases hEq : (V t.next.id).toNat = 2 ^ (V t.depth.id).toNat
    · have hveq : V t.next.id = V ce.1.id := BitVec.eq_of_toNat_eq (hEq.trans hcap_nat.symm)
      have hfull_t : (V full.id).getLsbD 0 = true := by rw [hfull, maskOf_getLsbD_zero, hveq]; simp
      have hd_lt : (V t.depth.id).toNat < maxDepth := by
        have := hlt_max (by simp [hfull_t])
        simpa [hkm2, maxDepth] using this
      have hd'_nat : (V depth'.id).toNat = (V t.depth.id).toNat + 1 := by
        rw [hdepth', hfull_t]; simp only [↓reduceIte, hd1, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold maxDepth at *; omega
      refine Or.inr ⟨hEq, hd_lt, ?_⟩
      simp only [Tree.toV, hd'_nat, hvroot', hfull_t, ↓reduceIte, hvgrown, hcap_val.2, htbl _ hd_le]
    · have hlt : (V t.next.id).toNat < 2 ^ (V t.depth.id).toNat := by omega
      have hvne : V t.next.id ≠ V ce.1.id := fun h => hEq ((congrArg BitVec.toNat h).trans hcap_nat)
      have hfull_f : (V full.id).getLsbD 0 = false := by rw [hfull, maskOf_getLsbD_zero]; simp [hvne]
      refine Or.inl ⟨hlt, ?_⟩
      simp only [Tree.toV, hdepth', hvroot', hfull_f, Bool.false_eq_true, ↓reduceIte]
  · by_cases hEq : (V t.next.id).toNat = 2 ^ (V t.depth.id).toNat
    · have hveq : V t.next.id = V ce.1.id := BitVec.eq_of_toNat_eq (hEq.trans hcap_nat.symm)
      have hfull_t : (V full.id).getLsbD 0 = true := by rw [hfull, maskOf_getLsbD_zero, hveq]; simp
      have hd_lt : (V t.depth.id).toNat < maxDepth := by
        have := hlt_max (by simp [hfull_t]); simpa [hkm2, maxDepth] using this
      have hd'_nat : (V depth'.id).toNat = (V t.depth.id).toNat + 1 := by
        rw [hdepth', hfull_t]; simp only [↓reduceIte, hd1, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold maxDepth at *; omega
      dsimp only
      rw [hd'_nat, hEq, Nat.pow_succ]
      have : 0 < 2 ^ (V t.depth.id).toNat := Nat.pow_pos (by decide)
      omega
    · have hlt : (V t.next.id).toNat < 2 ^ (V t.depth.id).toNat := by omega
      have hvne : V t.next.id ≠ V ce.1.id := fun h => hEq ((congrArg BitVec.toNat h).trans hcap_nat)
      have hfull_f : (V full.id).getLsbD 0 = false := by rw [hfull, maskOf_getLsbD_zero]; simp [hvne]
      dsimp only; rw [hdepth', hfull_f]; simpa using hlt
  · by_cases hEq : (V t.next.id).toNat = 2 ^ (V t.depth.id).toNat
    · have hveq : V t.next.id = V ce.1.id := BitVec.eq_of_toNat_eq (hEq.trans hcap_nat.symm)
      have hfull_t : (V full.id).getLsbD 0 = true := by rw [hfull, maskOf_getLsbD_zero, hveq]; simp
      have hd_lt : (V t.depth.id).toNat < maxDepth := by
        have := hlt_max (by simp [hfull_t]); simpa [hkm2, maxDepth] using this
      have hd'_nat : (V depth'.id).toNat = (V t.depth.id).toNat + 1 := by
        rw [hdepth', hfull_t]; simp only [↓reduceIte, hd1, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold maxDepth at *; omega
      dsimp only; rw [hd'_nat]; omega
    · have hvne : V t.next.id ≠ V ce.1.id := fun h => hEq ((congrArg BitVec.toNat h).trans hcap_nat)
      have hfull_f : (V full.id).getLsbD 0 = false := by rw [hfull, maskOf_getLsbD_zero]; simp [hvne]
      dsimp only; rw [hdepth', hfull_f]; simpa using hd_ge
  · by_cases hEq : (V t.next.id).toNat = 2 ^ (V t.depth.id).toNat
    · have hveq : V t.next.id = V ce.1.id := BitVec.eq_of_toNat_eq (hEq.trans hcap_nat.symm)
      have hfull_t : (V full.id).getLsbD 0 = true := by rw [hfull, maskOf_getLsbD_zero, hveq]; simp
      have hd_lt : (V t.depth.id).toNat < maxDepth := by
        have := hlt_max (by simp [hfull_t]); simpa [hkm2, maxDepth] using this
      have hd'_nat : (V depth'.id).toNat = (V t.depth.id).toNat + 1 := by
        rw [hdepth', hfull_t]; simp only [↓reduceIte, hd1, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold maxDepth at *; omega
      dsimp only; rw [hd'_nat]; omega
    · have hvne : V t.next.id ≠ V ce.1.id := fun h => hEq ((congrArg BitVec.toNat h).trans hcap_nat)
      have hfull_f : (V full.id).getLsbD 0 = false := by rw [hfull, maskOf_getLsbD_zero]; simp [hvne]
      dsimp only; rw [hdepth', hfull_f]; simpa using hd_le

/-- Hypothesis that any status-0 call to `pathId` in `C` satisfies `Checked P`. -/
def PathCallsChecked (P : Permutation) (mem : Heap) (C : SRec → Prop) : Prop :=
  ∀ r : SRec, C r → r.region = BitVec.ofNat 64 pathId → r.status = 0#64 →
    Checked P mem r.arg0 r.arg1 r.carry r.ret

theorem updateM_bwp (hpath : PathCallsChecked P mem C) {p depth idx : Wire} {old fresh want : Node}
    (hp' : p.id < n) (hd : depth.id < n) (hi : idx.id < n) (ho : old.Lt n) (hf : fresh.Lt n) (hw : want.Lt n) :
    SemBWP mem sponge C V g true n es (updateM p depth idx old fresh want) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧
      Edited P (V depth.id) (V idx.id) (old.val V) (fresh.val V) (want.val V) (out.val V)) := by
  obtain ⟨⟨ho1, ho2, ho3, ho4⟩, ho5, ho6, ho7⟩ := ho
  obtain ⟨⟨hf1, hf2, hf3, hf4⟩, hf5, hf6, hf7⟩ := hf
  obtain ⟨⟨hw1, hw2, hw3, hw4⟩, hw5, hw6, hw7⟩ := hw
  unfold updateM k
  bstep pid hpid
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro ptr _ _ _ ⟨_, _, hcall, _⟩
  bstep lr hlr
  refine (readD_bwp (by wlt)).step ?_
  intro lo _ _ _ ⟨_, hloLt, hlo⟩
  refine (readD_bwp (by wlt)).step ?_
  intro hi' _ _ _ ⟨_, hhiLt, hhi'⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨hloLt.mono (by omega), hhiLt.a, hhiLt.b, hhiLt.c⟩, ?_⟩
  have hc := hpath _ (hcall rfl) hpid rfl
  unfold Checked at hc
  have hret : (Node.mk lo hi'.a hi'.b hi'.c).val V = returned mem (V ptr.id) := by
    have e1 : lo.v V = recAt mem (mem (V ptr.id)).1 := by rw [hlo rfl, hlr.1]; rfl
    have e2 : hi'.v V = recAt mem (mem (V ptr.id)).2 := by rw [hhi' rfl, hlr.2]; rfl
    simp only [Node.val, returned,
      ← congrArg Dg.a e1, ← congrArg Dg.b e1, ← congrArg Dg.c e1, ← congrArg Dg.d e1,
      ← congrArg Dg.a e2, ← congrArg Dg.b e2, ← congrArg Dg.c e2]
    rfl
  rw [hret]
  simpa only [limbs, DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    carried, List.getD_cons_zero, List.getD_cons_succ, Node.val] using hc

theorem insertM_bwp (hp : IsPerm P sponge) (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C)
    {t : Tree} {nf : DW} (base : Nat) (ht : t.Lt n) (hnf : nf.Lt n) :
    SemBWP mem sponge C V g true n es (insertM t nf base) (fun u m _ =>
      n ≤ m ∧ u.Lt m ∧
      Inserted (gapLeaf P) (pair P 27) (t.toV V) (d50Val (keySpec P (nf.v V))) (u.toV V)) := by
  unfold insertM k
  refine (growM_bwp hp htbl ht).step ?_
  intro ready _ _ _ ⟨_, hready, _, _, _, hReady, hroom, _, hdm⟩
  obtain ⟨hrd, hrroot, hrnext⟩ := hready
  refine (keyM_bwp hp (hnf.mono (by omega))).step ?_
  intro x _ _ _ ⟨_, hx, hvx, _⟩
  bstep kb hkb
  bstep slotPair hslot
  bstep uLive hlive
  bstep kb2 hkb2
  refine (readNode_bwp (by omega)).step ?_
  intro lo _ _ _ ⟨_, hlo, hlo_can, _⟩
  bstep kb6 hkb6
  refine (readNode_bwp (by omega)).step ?_
  intro hi _ _ _ ⟨_, hhi, hhi_can, _⟩
  refine (ltNode_bwp (hlo.mono (by omega)) (hx.mono (by omega))).step ?_
  intro lt1 _ _ _ ⟨_, _, hlt1⟩
  bstep uReq1 hreq1
  refine (ltNode_bwp (hx.mono (by omega)) (hhi.mono (by omega))).step ?_
  intro lt2 _ _ _ ⟨_, _, hlt2⟩
  bstep uReq2 hreq2
  bstep kb10 hkb10
  refine (pairM_bwp hp 26 (hlo.mono (by omega)) (hhi.mono (by omega))).step ?_
  intro gOld _ _ _ ⟨_, hgOld, hvgOld, _⟩
  refine (pairM_bwp hp 26 (hlo.mono (by omega)) (hx.mono (by omega))).step ?_
  intro gLo _ _ _ ⟨_, hgLo, hvgLo, _⟩
  refine (updateM_bwp hpath (by omega) (by omega) (by omega) (hgOld.mono (by omega)) hgLo (hrroot.mono (by omega))).step ?_
  intro mid _ _ _ ⟨_, hmid, hed1⟩
  bstep kb170 hkb170
  refine (emptyM_bwp 0).step ?_
  intro emp0 _ _ _ ⟨_, hemp0, hvemp0⟩
  refine (pairM_bwp hp 26 (hx.mono (by omega)) (hhi.mono (by omega))).step ?_
  intro gHi _ _ _ ⟨_, hgHi, hvgHi, _⟩
  refine (updateM_bwp hpath (by omega) (by omega) (by omega) (hemp0.mono (by omega)) hgHi (hmid.mono (by omega))).step ?_
  intro root _ _ _ ⟨_, hroot, hed2⟩
  bstep next' hnext'
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩, ?_⟩
  have h1 : d50Val (lo.val V) < d50Val (keySpec P (nf.v V)) := by
    rw [hlt1, hvx] at hreq1; exact of_decide_eq_true hreq1
  have h2 : d50Val (keySpec P (nf.v V)) < d50Val (hi.val V) := by
    rw [hlt2, hvx] at hreq2; exact of_decide_eq_true hreq2
  obtain ⟨ss1, hl1, _, _, he1, hf1⟩ := hed1
  obtain ⟨ss2, hl2, _, _, he2, hf2⟩ := hed2
  rw [validator_of_path, hl1] at he1 hf1
  rw [validator_of_path, hl2] at he2 hf2
  rw [hvgOld, ← gapLeaf_of_d50] at he1
  rw [hvgLo, hvx, ← gapLeaf_of_d50] at hf1
  rw [hvemp0, htbl 0 (Nat.zero_le _)] at he2
  rw [hvgHi, hvx, ← gapLeaf_of_d50] at hf2
  have hnext'_nat : (V next'.id).toNat = (V ready.next.id).toNat + 1 := by
    have hpow : 2 ^ (V ready.depth.id).toNat < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by unfold maxDepth at *; omega)
    rw [hnext', BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨ready.toV V, (V slotPair.1.id).toNat, ⟨d50Val (lo.val V), d50Val (hi.val V)⟩,
    ss1.reverse, ss2.reverse, hReady, ?_, rfl, hnext'_nat⟩
  exact ⟨hlive, hroom, d50Val_le_max400 hhi_can, ⟨h1, h2⟩,
    by simpa [Tree.toV, List.length_reverse] using hl1,
    by simpa [Tree.toV, List.length_reverse] using hl2,
    he1, he2.trans hf1.symm, hf2⟩

theorem treeCommitM_bwp (hp : IsPerm P sponge) {t : Tree} (ht : t.Lt n) :
    SemBWP mem sponge C V g true n es (treeCommitM t) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = treeCommitSpec P (V t.depth.id) (t.root.val V) (V t.next.id)) := by
  obtain ⟨htd, ⟨⟨ht1, ht2, ht3, ht4⟩, ht5, ht6, ht7⟩, htn⟩ := ht
  unfold treeCommitM
  refine (framed_bwp "solana-squared.global-nullifiers/v1" (parts := [(8, [t.depth]), (50, limbs t.root), (8, [t.next])]) ?_).step ?_
  · intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · simp at hx; subst hx; omega
    · simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · simp at hx; subst hx; omega
  intro fs _ _ _ ⟨_, hfs, hfm⟩
  refine (rawM_bwp hp hfs).weaken ?_
  intro o m _ _ ⟨hm, ho, hov⟩
  refine ⟨by omega, ho, ?_⟩
  simpa [treeCommitSpec, hfm, limbs, DW.wires, d50Limbs, Node.val] using hov

theorem frontierRowReadM_bwp {ptr digit : Wire} {z : DW} (hzz : z.v V = Dg.zero) :
    ∀ (is : List Nat) (row : Array DW) {n : Nat} {es : ESt},
      ptr.id < n → digit.id < n → z.Lt n → (∀ j (hj : j < row.size), row[j].Lt n) →
      SemBWP mem sponge C V g true n es (frontierRowReadM ptr digit z is row) (fun o m _ =>
        n ≤ m ∧ (∀ j (hj : j < o.size), o[j].Lt m) ∧
        o.map (DW.v V) = frontierRowReadSpec mem (V ptr.id) (V digit.id) is (row.map (DW.v V)))
  | [], _, _, _, _, _, _, hrow => .pure fun _ _ _ => ⟨Nat.le_refl _, hrow, rfl⟩
  | i :: rest, row, _, _, hptr, hdig, hz, hrow => by
    unfold frontierRowReadM k
    bstep p1 hp1
    bfrag readD_bwp (by omega) with cell hcell
    bstep ki hki
    bstep lt hlt
    bfrag muxD_bwp (by omega) (by dlt) (hz.mono (by omega)) with w hw
    refine (frontierRowReadM_bwp hzz rest (row.push w) (by omega) (by omega) (hz.mono (by omega)) ?_).weaken ?_
    · intro j hj; rw [Array.getElem_push]; split
      · exact (hrow j ‹_›).mono (by omega)
      · exact by dlt
    intro o m _ _ ⟨hm, ho, hom⟩
    refine ⟨by omega, ho, ?_⟩
    rw [hom, Array.map_push, hw, hlt, maskOf_getLsbD_zero, hki, hcell, hp1, hzz]
    rfl

theorem frontierRowsM_bwp {base : Wire} {z : DW} (hzz : z.v V = Dg.zero) :
    ∀ (rem : Nat) (cur count : Wire) (left : Array (Array DW)) {n : Nat} {es : ESt},
      base.id < n → z.Lt n → cur.id < n → count.id < n → Grid.Lt left n →
      SemBWP mem sponge C V g true n es (frontierRowsM base z rem cur count left) (fun r m _ =>
        n ≤ m ∧ r.1.id < m ∧ Grid.Lt r.2 m ∧
        (V r.1.id, Grid.val V r.2) = frontierRowsSpec mem (V base.id) rem (V cur.id) (V count.id) (Grid.val V left))
  | 0, _, count, left, _, _, _, _, _, hcount, hleft =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hcount, hleft, rfl⟩
  | rem + 1, cur, count, left, _, _, hbase, hz, hcur, hcount, hleft => by
    unfold frontierRowsM k
    bstep c3 hc3
    bstep dig hdig
    bstep sh hsh
    bstep ptr hptr
    refine (frontierRowReadM_bwp hzz [0, 1, 2] #[] (by omega) (by omega) (hz.mono (by omega)) (fun _ h => by simp at h)).step ?_
    intro row _ _ _ ⟨_, hrow, hrowm⟩
    bstep count' hcount'
    bstep cur' hcur'
    refine (frontierRowsM_bwp hzz rem cur' count' (left.push row) (by omega) (hz.mono (by omega))
      (by omega) (by omega) (fun i hi j hj => by
        generalize hr_eq : (left.push row)[i] = r at hj ⊢
        rw [Array.getElem_push] at hr_eq
        split at hr_eq
        · subst hr_eq; exact (hleft i ‹_› j hj).mono (by omega)
        · subst hr_eq; exact (hrow j hj).mono (by omega))).weaken ?_
    intro r m _ _ ⟨hm, hr1, hr2, hrm⟩
    refine ⟨by omega, hr1, hr2, ?_⟩
    have hpush : Grid.val V (left.push row) = (Grid.val V left).push (row.map (DW.v V)) := by
      simp [Grid.val]
    have hemp : (#[] : Array DW).map (DW.v V) = #[] := by simp
    rw [hrm, hpush, hrowm, hemp, hcur', hcount', hptr, hsh, hdig, hc3]
    rfl

theorem frontierM_bwp (hp : IsPerm P sponge) {base next : Wire} {z : DW}
    (hbase : base.id < n) (hnext : next.id < n) (hz : z.Lt n) (hzz : z.v V = Dg.zero) :
    SemBWP mem sponge C V g true n es (frontierM base next z) (fun r m _ =>
      n ≤ m ∧ Grid.Lt r.1 m ∧ r.2.Lt m ∧
      (Grid.val V r.1, r.2.val V) = frontierSpec P mem (V base.id) (V next.id)) := by
  have hza : V z.a.id = 0#64 := (Dg.mk.inj hzz).1
  unfold frontierM k
  refine (frontierRowsM_bwp hzz frontierRows next z.a #[] hbase hz hnext hz.a (fun _ h => by simp at h)).step ?_
  intro cl _ _ _ ⟨_, hcnt, hleft, hclm⟩
  rcases cl with ⟨count, left⟩
  dsimp only at hcnt hleft hclm ⊢
  bstep cap hcap
  bstep small hsmall
  refine (chunksM_bwp hp "solana-squared.shielded-notes/v1" (3 * initialDepth)
    (parts := [(4, [next])]) (suffix := none)
    (fun p hp' x hx => by simp at hp'; subst hp'; simp at hx; subst hx; omega) (by omega) (by omega) (fun _ h => by cases h)).step ?_
  intro h _ _ _ ⟨_, hh, hhv⟩
  refine (chunksM_bwp hp "solana-squared.shielded-notes/v1" (3 * frontierRows)
    (parts := [(8, [next])]) (suffix := none)
    (fun p hp' x hx => by simp at hp'; subst hp'; simp at hx; subst hx; omega) (by omega) (by omega) (fun _ h => by cases h)).step ?_
  intro wide _ _ _ ⟨_, hwide, hwidev⟩
  refine (selectM_bwp (by omega) (hh.mono (by omega)) hwide).step ?_
  intro sel _ _ _ ⟨_, hsel, hselv⟩
  refine .pure fun _ _ _ => ⟨by omega, hleft.mono (by omega), hsel, ?_⟩
  unfold frontierSpec
  have hemp : Grid.val V #[] = #[] := by simp [Grid.val]
  rw [hza, hemp] at hclm
  have h1 : V count.id = (frontierRowsSpec mem (V base.id) frontierRows (V next.id) 0#64 #[]).1 :=
    congrArg Prod.fst hclm
  have h2 : Grid.val V left = (frontierRowsSpec mem (V base.id) frontierRows (V next.id) 0#64 #[]).2 :=
    congrArg Prod.snd hclm
  simp only [Prod.mk.injEq, h2, true_and]
  rw [hselv, hsmall, maskOf_getLsbD_zero, hcap, hhv, hwidev, h1]
  rfl

theorem viewM_bwp (hp : IsPerm P sponge) {tree pending : Node} {t : Tree}
    {base nW reserve0 reserve1 present : Wire}
    (htree : tree.Lt n) (ht : t.Lt n) (hbase : base.id < n) (hnW : nW.id < n)
    (hr0 : reserve0.id < n) (hr1 : reserve1.id < n) (hpres : present.id < n) (hpend : pending.Lt n) :
    SemBWP mem sponge C V g true n es (viewM tree t base nW reserve0 reserve1 present pending) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = viewSpec P mem (tree.val V) (V t.depth.id) (t.root.val V) (V t.next.id)
        (V base.id) (V nW.id) (V reserve0.id) (V reserve1.id) (V present.id) (pending.val V)) := by
  have ⟨⟨ht1, ht2, ht3, ht4⟩, ht5, ht6, ht7⟩ := htree
  have ⟨⟨hp1, hp2, hp3, hp4⟩, hp5, hp6, hp7⟩ := hpend
  unfold viewM
  bstep ror hror
  bstep someR hsomeR
  refine (framed_bwp "solana-squared.flow-reserve/v1" (parts := [(50, limbs tree), (16, [reserve0, reserve1])]) ?_).step ?_
  · intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  intro fr1 _ _ _ ⟨_, hfr1, hfr1m⟩
  refine (rawM_bwp hp hfr1).step ?_
  intro res _ _ _ ⟨_, hres, hresv⟩
  refine (selectM_bwp (by omega) hres (htree.mono (by omega))).step ?_
  intro b _ _ _ ⟨_, hb, hbv⟩
  have ⟨⟨hb1, hb2, hb3, hb4⟩, hb5, hb6, hb7⟩ := hb
  refine (framed_bwp "solana-squared.flow-pending/v2" (parts := [(50, limbs b), (50, limbs pending)]) ?_).step ?_
  · intro p hp' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro fr2 _ _ _ ⟨_, hfr2, hfr2m⟩
  refine (rawM_bwp hp hfr2).step ?_
  intro esc _ _ _ ⟨_, hesc, hescv⟩
  bstep hasP hhasP
  refine (selectM_bwp (by omega) (hesc.mono (by omega)) (hb.mono (by omega))).step ?_
  intro grow _ _ _ ⟨_, hgrow, hgrowv⟩
  have ⟨⟨hg1, hg2, hg3, hg4⟩, hg5, hg6, hg7⟩ := hgrow
  refine (treeCommitM_bwp hp ⟨Nat.lt_of_lt_of_le ht.1 (by omega), ht.2.1.mono (by omega), Nat.lt_of_lt_of_le ht.2.2 (by omega)⟩).step ?_
  intro glob _ _ _ ⟨_, hglob, hglobv⟩
  refine (chunksM_bwp hp "solana-squared.shielded/v3" 256 (parts := [(50, limbs grow)]) (suffix := some glob)
    (fun p hp' x hx => by
      simp at hp'; subst hp'
      simp only [limbs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
    (by omega) (by omega) (fun d hd => by cases hd; exact hglob)).step ?_
  intro out _ _ _ ⟨_, hout, houtv⟩
  refine .pure fun _ _ _ => ⟨by omega, hout.lo, ?_⟩
  unfold viewSpec d50Lo
  have hlim : ∀ x : Node, (limbs x).map (fun w => V w.id) = d50Limbs (x.val V) := fun _ => rfl
  rw [show out.lo.v V = d50Lo (out.val V) from rfl]
  unfold d50Lo
  rw [houtv]
  simp only [List.map_cons, List.map_nil, Option.map_some, hlim, hglobv, hgrowv, hhasP, hescv,
    hfr2m, hbv, hsomeR, hror, hresv, hfr1m, maskOf_getLsbD_zero]

theorem frontierPushLoop_bwp (hp : IsPerm P sponge) {z : DW} {three : Wire}
    (hzz : z.v V = Dg.zero) (hthree : V three.id = 3#64) :
    ∀ (ls : List Nat) (carry : DW) (active : W .mask) (curNext : Wire) (out : Array (Array DW)) {n : Nat} {es : ESt},
      z.Lt n → three.id < n → carry.Lt n → active.id < n → curNext.id < n → Grid.Lt out n →
      SemBWP mem sponge C V g true n es (frontierPushLoop z three ls carry active curNext out) (fun r m _ =>
        n ≤ m ∧ r.1.Lt m ∧ r.2.1.id < m ∧ Grid.Lt r.2.2 m ∧
        (r.1.v V, (V r.2.1.id).getLsbD 0, Grid.val V r.2.2) =
          frontierPushLoopSpec P ls (carry.v V) ((V active.id).getLsbD 0) (V curNext.id) (Grid.val V out))
  | [], carry, active, _, out, _, _, _, _, hc, ha, _, ho =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hc, ha, ho, rfl⟩
  | l :: rest, carry, active, curNext, out, _, _, hz, h3, hc, ha, hcur, ho => by
    unfold frontierPushLoop k
    bstep dig hdig
    let row := out[l]?.getD #[z, z, z]
    have hc0 : (row[0]?.getD z).Lt _ := (ho.mono (by omega)).getD (hz.mono (by omega)) l 0
    have hc1 : (row[1]?.getD z).Lt _ := (ho.mono (by omega)).getD (hz.mono (by omega)) l 1
    have hc2 : (row[2]?.getD z).Lt _ := (ho.mono (by omega)).getD (hz.mono (by omega)) l 2
    bstep k0 hk0; bstep e0 he0; bstep is0 his0
    bstep k1 hk1; bstep e1 he1; bstep is1 his1
    bstep k2 hk2; bstep e2 he2; bstep is2 his2
    bstep e3 he3; bstep is3 his3
    refine (quadNodeM_bwp hp (hc0.mono (by omega)) (hc1.mono (by omega)) (hc2.mono (by omega)) (hc.mono (by omega))).step ?_
    intro parent _ _ _ ⟨_, hpar, hvpar⟩
    bfrag muxD_bwp (by omega) (hc.mono (by omega)) (hc0.mono (by omega)) with m0 hm0
    bfrag muxD_bwp (by omega) (hz.mono (by omega)) (by dlt) with n0 hn0
    bfrag muxD_bwp (by omega) (hc.mono (by omega)) (hc1.mono (by omega)) with m1 hm1
    bfrag muxD_bwp (by omega) (hz.mono (by omega)) (by dlt) with n1 hn1
    bfrag muxD_bwp (by omega) (hc.mono (by omega)) (hc2.mono (by omega)) with m2 hm2
    bfrag muxD_bwp (by omega) (hz.mono (by omega)) (by dlt) with n2 hn2
    bfrag muxD_bwp (by omega) (hpar.mono (by omega)) (hc.mono (by omega)) with carry' hcarry'
    bstep curNext' hcurNext'
    refine (frontierPushLoop_bwp hp hzz hthree rest carry' is3 curNext' (out.set! l #[n0, n1, n2])
      (hz.mono (by omega)) (by omega) (by dlt) (by omega) (by omega)
      ((ho.mono (by omega)).set! (fun j hj => by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl <;> dlt) l)).weaken ?_
    intro r m _ _ ⟨hm, hr1, hr21, hr22, hrm⟩
    refine ⟨by omega, hr1, hr21, hr22, ?_⟩
    have hset : Grid.val V (out.set! l #[n0, n1, n2]) =
        (Grid.val V out).set! l #[n0.v V, n1.v V, n2.v V] := by
      rw [Grid.val_set!]; simp
    rw [hrm, hset, hcarry', hcurNext', hn0, hm0, hn1, hm1, hn2, hm2, hvpar,
      Grid.val_getD hzz l 0, Grid.val_getD hzz l 1, Grid.val_getD hzz l 2,
      his0, his1, his2, his3, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      he0, he1, he2, he3, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
      hk0, hk1, hk2, hdig, hthree, hzz]
    rfl

theorem frontierPushM_bwp (hp : IsPerm P sponge) {next : Wire} {left : Array (Array DW)} {cm z : DW}
    (hnext : next.id < n) (hleft : Grid.Lt left n) (hcm : cm.Lt n) (hz : z.Lt n) (hzz : z.v V = Dg.zero) :
    SemBWP mem sponge C V g true n es (frontierPushM next left cm z) (fun r m _ =>
      n ≤ m ∧ r.1.id < m ∧ Grid.Lt r.2 m ∧ cm.v V ≠ Dg.zero ∧
      (V r.1.id, Grid.val V r.2) = frontierPushSpec P (V next.id) (Grid.val V left) (cm.v V)) := by
  unfold frontierPushM k
  refine (neZeroD_bwp hcm hz hzz).step ?_
  intro _ _ _ _ ⟨_, hne⟩
  bstep k1 hk1
  bstep act hact
  bstep c3 hc3
  refine (frontierPushLoop_bwp hp hzz hc3 (List.range pool5Depth) cm act next left
    (hz.mono (by omega)) (by omega) (hcm.mono (by omega)) (by omega) (by omega) (hleft.mono (by omega))).step ?_
  intro st _ _ _ ⟨_, hcar, hae, hout0, hstm⟩
  rcases st with ⟨carryEnd, activeEnd, out0⟩
  dsimp only at hcar hae hout0 hstm ⊢
  bfrag muxD_bwp hae hcar (hz.mono (by omega)) with top htop
  bstep next' hnext'
  refine .pure fun _ _ _ => ⟨by omega, by omega,
    (hout0.mono (by omega)).set! (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp at hj; omega) with rfl | rfl | rfl <;> dlt) pool5Depth,
    hne, ?_⟩
  have hact_t : (V act.id).getLsbD 0 = true := by rw [hact, maskOf_getLsbD_zero, hk1]; decide
  rw [hact_t] at hstm
  unfold frontierPushSpec
  rw [← hstm]
  have hset : Grid.val V (out0.set! pool5Depth #[top, z, z]) =
      (Grid.val V out0).set! pool5Depth #[top.v V, Dg.zero, Dg.zero] := by
    rw [Grid.val_set!]; simp [hzz]
  simp only [hnext', hset, htop, hzz]

theorem frontierRootLoop_bwp (hp : IsPerm P sponge) {left : Array (Array DW)} {z : DW} {three : Wire}
    (hzz : z.v V = Dg.zero) (hthree : V three.id = 3#64) :
    ∀ (ls : List Nat) (acc early : DW) (cur : Wire) {n : Nat} {es : ESt},
      Grid.Lt left n → z.Lt n → three.id < n → acc.Lt n → early.Lt n → cur.id < n →
      SemBWP mem sponge C V g true n es (frontierRootLoop left z three ls acc early cur) (fun r m _ =>
        n ≤ m ∧ r.1.Lt m ∧ r.2.Lt m ∧
        (r.1.v V, r.2.v V) = frontierRootLoopSpec P (Grid.val V left) ls (acc.v V) (early.v V) (V cur.id))
  | [], acc, early, _, _, _, _, _, _, hacc, hearly, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, hearly, rfl⟩
  | l :: rest, acc, early, cur, _, _, hleft, hz, h3, hacc, hearly, hcur => by
    unfold frontierRootLoop k
    bstep dig hdig
    refine (constDg_bwp (pool5Zeros[l]?.getD Dg.zero)).step ?_
    intro zl _ _ _ ⟨_, hzl, hvzl⟩
    bstep k0 hk0; bstep d0 hd0
    bstep k1 hk1; bstep d1 hd1
    bstep k2 hk2; bstep d2 hd2
    bfrag muxD_bwp (by omega) (hacc.mono (by omega)) ((hleft.mono (by omega)).getD (hz.mono (by omega)) l 0) with c0 hc0
    bfrag muxD_bwp (by omega) (hacc.mono (by omega)) ((hleft.mono (by omega)).getD (hz.mono (by omega)) l 1) with m1 hm1
    bfrag muxD_bwp (by omega) (hzl.mono (by omega)) (by dlt) with c1 hc1
    bstep d01 hd01
    bfrag muxD_bwp (by omega) (hacc.mono (by omega)) ((hleft.mono (by omega)).getD (hz.mono (by omega)) l 2) with m2 hm2
    bfrag muxD_bwp (by omega) (hzl.mono (by omega)) (by dlt) with c2 hc2
    bstep d3 hd3
    bfrag muxD_bwp (by omega) (hacc.mono (by omega)) (hzl.mono (by omega)) with c3 hc3
    refine (quadNodeM_bwp hp (by dlt) (by dlt) (by dlt) (by dlt)).step ?_
    intro acc' _ _ _ ⟨_, hacc', hvacc'⟩
    bstep cur' hcur'
    refine (frontierRootLoop_bwp hp hzz hthree rest acc' (if l + 1 == initialDepth then acc' else early) cur'
      (hleft.mono (by omega)) (hz.mono (by omega)) (by omega) (hacc'.mono (by omega))
      (by split <;> dlt) (by omega)).weaken ?_
    intro r m _ _ ⟨hm, hr1, hr2, hrm⟩
    refine ⟨by omega, hr1, hr2, ?_⟩
    have hea : (if l + 1 == initialDepth then acc' else early).v V =
        if l + 1 == initialDepth then acc'.v V else early.v V := by split <;> rfl
    rw [hrm, hea, hvacc', hc0, hc1, hm1, hc2, hm2, hc3, hvzl, hcur',
      Grid.val_getD hzz l 0, Grid.val_getD hzz l 1, Grid.val_getD hzz l 2,
      hd01, BitVec.getLsbD_or, hd0, hd1, hd2, hd3,
      maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
      hk0, hk1, hk2, hdig, hthree]
    rfl

theorem frontierRootM_bwp (hp : IsPerm P sponge) {next : Wire} {left : Array (Array DW)} {z : DW}
    (hnext : next.id < n) (hleft : Grid.Lt left n) (hz : z.Lt n) (hzz : z.v V = Dg.zero) :
    SemBWP mem sponge C V g true n es (frontierRootM next left z) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = frontierRootSpec P (V next.id) (Grid.val V left)) := by
  unfold frontierRootM k
  bstep c3 hc3
  refine (frontierRootLoop_bwp hp hzz hc3 (List.range pool5Depth) z z next
    (hleft.mono (by omega)) (hz.mono (by omega)) (by omega) (hz.mono (by omega)) (hz.mono (by omega)) (by omega)).step ?_
  intro ae _ _ _ ⟨_, ha, he, haev⟩
  rcases ae with ⟨acc, early⟩
  dsimp only at ha he haev ⊢
  bstep kcap hkcap
  bstep isFull hisFull
  bfrag muxD_bwp (by omega) ((hleft.mono (by omega)).getD (hz.mono (by omega)) pool5Depth 0) (ha.mono (by omega)) with wide hwide
  bstep kinit hkinit
  bstep isSmall hisSmall
  refine (muxD_bwp (by omega) (he.mono (by omega)) (by dlt)).weaken ?_
  intro out m _ _ ⟨_, houtLt, hout⟩
  refine ⟨by omega, houtLt, ?_⟩
  unfold frontierRootSpec
  rw [hzz] at haev
  rw [← haev, hout, hisSmall, maskOf_getLsbD_zero, hkinit, hwide, hisFull, maskOf_getLsbD_zero,
    hkcap, Grid.val_getD hzz pool5Depth 0]

theorem sameRowM_bwp : ∀ (ps : List (DW × DW)) {n : Nat} {es : ESt},
    (∀ p ∈ ps, p.1.Lt n ∧ p.2.Lt n) →
    SemBWP mem sponge C V g true n es (sameRowM ps) (fun _ m _ =>
      n ≤ m ∧ ∀ p ∈ ps, p.1.v V = p.2.v V)
  | [], _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | (x, y) :: rest, _, _, hps => by
    unfold sameRowM
    have ⟨hx, hy⟩ := hps (x, y) List.mem_cons_self
    refine (sameD_bwp hx hy).step ?_
    intro _ _ _ _ ⟨_, hxy⟩
    refine (sameRowM_bwp rest (fun p hp' => by
      have ⟨h1, h2⟩ := hps p (List.mem_cons_of_mem _ hp'); exact ⟨h1.mono (by omega), h2.mono (by omega)⟩)).weaken ?_
    intro _ m _ _ ⟨hm, hrest⟩
    refine ⟨by omega, fun p hp' => ?_⟩
    rcases List.mem_cons.mp hp' with rfl | hp''
    · exact hxy rfl
    · exact hrest p hp''

theorem sameGridM_bwp : ∀ (ps : List (Array DW × Array DW)) {n : Nat} {es : ESt},
    (∀ p ∈ ps, (∀ i (hi : i < p.1.size), p.1[i].Lt n) ∧ (∀ i (hi : i < p.2.size), p.2[i].Lt n)) →
    SemBWP mem sponge C V g true n es (sameGridM ps) (fun _ m _ =>
      n ≤ m ∧ ∀ p ∈ ps, ∀ q ∈ p.1.toList.zip p.2.toList, q.1.v V = q.2.v V)
  | [], _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | (a, b) :: rest, _, _, hps => by
    unfold sameGridM
    have ⟨ha, hb⟩ := hps (a, b) List.mem_cons_self
    refine (sameRowM_bwp (a.toList.zip b.toList) ?_).step ?_
    · intro q hq
      have ⟨h1, h2⟩ := List.of_mem_zip hq
      obtain ⟨i, hi, e1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1)
      obtain ⟨j, hj, e2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h2)
      exact ⟨e1 ▸ ha i hi, e2 ▸ hb j hj⟩
    intro _ _ _ _ ⟨_, hrow⟩
    refine (sameGridM_bwp rest (fun p hp' => by
      have ⟨h1, h2⟩ := hps p (List.mem_cons_of_mem _ hp')
      exact ⟨fun i hi => (h1 i hi).mono (by omega), fun i hi => (h2 i hi).mono (by omega)⟩)).weaken ?_
    intro _ m _ _ ⟨hm, hrest⟩
    refine ⟨by omega, fun p hp' => ?_⟩
    rcases List.mem_cons.mp hp' with rfl | hp''
    · exact hrow
    · exact hrest p hp''

end Helpers

/-! ## 7. Full entry refinement (`transitionM_bwp`, `entry_bwp`, `book_entry_sound`) -/

section Entry

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def outputs (mem : Heap) : Word → Nat → List Word
  | _, 0 => []
  | ptr, i + 1 => (mem ptr).1 :: outputs mem (mem ptr).2 i

theorem publish_bwp {t : Wire} : ∀ (xs : List Wire) {n : Nat} {es : ESt}, t.id < n →
    (∀ x ∈ xs, x.id < n) →
    SemBWP mem sponge C V g true n es (publishM t xs) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ outputs mem (V o.id) xs.length = xs.map (fun x => V x.id))
  | [], _, _, ht, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, ht, rfl⟩
  | x :: xs, _, _, ht, hl => by
    rw [publishM]
    refine (publish_bwp xs ht fun y hy => hl y (List.mem_cons_of_mem _ hy)).step ?_
    intro r _ _ _ ⟨_, _, hr⟩
    have := hl x List.mem_cons_self
    bstep c hc
    refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_⟩
    simp only [W.fromConsPtr, List.length_cons, outputs, hc, hr, List.map_cons]

/-- Public outputs in ClosingBook order, with the token selector restricted
to Pay by transitionM. The signed deltas use the VM's word representation. -/
def expected (mem : Heap) : List Word :=
  let op := (mem 7#64).1
  let token := (mem 7#64).2
  let amount := (mem 8#64).1
  let fee := (mem 8#64).2
  let gain := 0#64 - (if op = 0#64 then 0#64 else if op = 1#64 then amount + fee else amount)
  [op, if token ≠ 0#64 then 0#64 else gain, if token ≠ 0#64 then gain else 0#64] ++
    (recAt mem 0#64).words ++ [(mem 6#64).1, (mem 6#64).2] ++ (recAt mem 2#64).words ++ (recAt mem 4#64).words

theorem expected_length (mem : Heap) : (expected mem).length = 17 := rfl

def Published : RegionContract := fun mem _ _ _ ret =>
  recAt mem (mem ret).1 = recAt mem 32#64 ∧ outputs mem (mem ret).2 17 = expected mem

/-- Complete semantic postcondition discharged by `transitionM` on arena `mem`
for public arguments `args` and pre-state root `pre`. -/
structure EntryValid (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop)
    (mem : Heap) (args pre : Dg) : Prop where
  assetPos : 0 < (mem 9#64).2.toNat
  smallNeZero : recAt mem 14#64 ≠ Dg.zero
  narrowRoom : recAt mem 30#64 = Dg.zero → (mem 16#64).1.toNat ≤ 4 ^ initialDepth - 4
  termsCommit : PoolTerms.commit H ⟨(mem 9#64).2, recAt mem 28#64, recAt mem 14#64, recAt mem 30#64, recAt mem 34#64, recAt mem 36#64⟩ = args
  termsChain : ChainIn H Q Dg.zero [⟨tagPool5Leg, (mem 9#64).2, 16, 40⟩, recAt mem 28#64, recAt mem 14#64, recAt mem 30#64, recAt mem 34#64, recAt mem 36#64]
  presentBound : (mem 18#64).2.toNat ≤ 1
  anchorsBound : (mem 16#64).2.toNat ≤ 256
  anchorIdxLt : (mem 18#64).1.toNat < (mem 16#64).2.toNat
  notesRoom : (mem 16#64).1.toNat ≤ pool5Cap - 3
  preRootCanon : Canonical (readD50 mem 20#64)
  prePendingCanon : Canonical (readD50 mem 24#64)
  preViewOk :
    let (_, preTree) := frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1
    viewSpec P mem preTree (mem 17#64).1 (readD50 mem 20#64) (mem 17#64).2
      (BitVec.ofNat 64 anchorsAt) (mem 16#64).2 (mem 19#64).1 (mem 19#64).2
      (mem 18#64).2 (readD50 mem 24#64) = pre
  opKindLt : (mem 7#64).1.toNat < 3
  payTokenBound : (mem 7#64).2.toNat ≤ 1
  nonPayZeroToken : (mem 7#64).1 ≠ 2#64 → (mem 7#64).2 = 0#64
  exitGuards : (mem 7#64).1 = 1#64 →
    (mem 8#64).1.toNat < amountLimit ∧ (mem 8#64).2.toNat < amountLimit ∧
    0 < ((mem 8#64).1 + (mem 8#64).2).toNat ∧ ((mem 8#64).1 + (mem 8#64).2).toNat < amountLimit
  payGuards : (mem 7#64).1 = 2#64 → 0 < (mem 8#64).1.toNat ∧ (mem 8#64).1.toNat < amountLimit
  renewGuards : (mem 7#64).1 = 0#64 → (mem 8#64).1 = 0#64 ∧ (mem 8#64).2 = 0#64
  txBinding : ((mem 7#64).1 = 0#64 ∨ (mem 7#64).1 = 1#64) →
    expectedTxSpec H (recAt mem 12#64) (recAt mem 10#64) (mem 8#64).1 (mem 7#64).1 (recAt mem 2#64) = recAt mem 0#64
  childPos : 0 < (mem 9#64).1.toNat
  childEven : (mem 9#64).1.getLsbD 0 = false
  childLow : (mem 9#64).1.toNat < 2 ^ 32
  childCall : ∃ f f', C ⟨0#64, 0#64, (mem 9#64).1, f, (mem ((mem 9#64).1 + 4#64)).2, f', 0#64, []⟩
  childDescOk :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let d := dgS (heapStream mem out) 0
    d = recAt mem 14#64 ∨ (d = recAt mem 30#64 ∧ 4 ^ initialDepth ≤ (mem 16#64).1.toNat)
  childWordsOk :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let op := (mem 7#64).1
    let pubOut := if op = 0#64 then 0#64 else if op = 1#64 then (mem 8#64).1 + (mem 8#64).2 else (mem 8#64).1
    let pubAsset : Dg := ⟨if (mem 7#64).2 ≠ 0#64 then (mem 9#64).2 else 0#64, 0#64, 0#64, 0#64⟩
    let bnd := bindingSpec P (recAt mem 4#64) (recAt mem 2#64) (recAt mem 10#64) (recAt mem 0#64) op (mem 8#64).1 (mem 8#64).2
    dgS S (nameWords + 0) = recAt mem (BitVec.ofNat 64 anchorsAt + ((mem 18#64).1 <<< (1 : UInt8).toNat)) ∧
    dgS S (nameWords + 4) = scopeSpec P (recAt mem 4#64) (recAt mem 2#64) ∧
    dgS S (nameWords + 8) ≠ Dg.zero ∧
    dgS S (nameWords + 12) ≠ Dg.zero ∧
    dgS S (nameWords + 8) ≠ dgS S (nameWords + 12) ∧
    dgS S (nameWords + 16) ≠ Dg.zero ∧
    dgS S (nameWords + 20) ≠ Dg.zero ∧
    dgS S (nameWords + 24) ≠ Dg.zero ∧
    dgS S (nameWords + 28) = pubAsset ∧
    S (nameWords + 32) = pubOut ∧
    dgS S (nameWords + 33) = bnd ∧
    dgS S (nameWords + 37) = bnd
  frontierUpdated :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let (left0, _) := frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1
    let (n1, left1) := frontierPushSpec P (mem 16#64).1 left0 (dgS S (nameWords + 16))
    let (n2, left2) := frontierPushSpec P n1 left1 (dgS S (nameWords + 20))
    let (n3, left3) := frontierPushSpec P n2 left2 (dgS S (nameWords + 24))
    let (claimed, _) := frontierSpec P mem (BitVec.ofNat 64 postAt) n3
    (∀ p ∈ left3.toList.zip claimed.toList, ∀ q ∈ p.1.toList.zip p.2.toList, q.1 = q.2) ∧
    frontierRootSpec P n3 left3 = recAt mem (BitVec.ofNat 64 anchorsAt + ((mem 16#64).2 <<< (1 : UInt8).toNat))
  nullifiersAndPostOk :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let n3 := (mem 16#64).1 + 1#64 + 1#64 + 1#64
    let (_, postTree) := frontierSpec P mem (BitVec.ofNat 64 postAt) n3
    let full := decide ((mem 16#64).2 = BitVec.ofNat 64 256)
    let newBase := if full then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt
    let count := if full then (mem 16#64).2 else (mem 16#64).2 + 1#64
    let t0 : VState D50 := ⟨(mem 17#64).1.toNat, readD50 mem 20#64, (mem 17#64).2.toNat⟩
    ∃ (mid last : VState D50),
      Inserted (gapLeaf P) (pair P 27) t0 (d50Val (keySpec P (dgS S (nameWords + 8)))) mid ∧
      Inserted (gapLeaf P) (pair P 27) mid (d50Val (keySpec P (dgS S (nameWords + 12)))) last ∧
      viewSpec P mem postTree (BitVec.ofNat 64 last.depth) last.root (BitVec.ofNat 64 last.next)
        newBase count (mem 19#64).1 (mem 19#64).2 (mem 18#64).2 (readD50 mem 24#64) = recAt mem 32#64

set_option maxHeartbeats 12000000 in
theorem transitionM_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C)
    {tx account inst post : DW} {opKind payToken amt0 fee outExit pubOut : Wire}
    {isRenew isExit isTokenPay : W .mask}
    (h10 : 10 ≤ n)
    (htx : tx.Lt n) (hacc : account.Lt n) (hinst : inst.Lt n) (hpost : post.Lt n)
    (hop : opKind.id < n) (hpt : payToken.id < n) (hamt : amt0.id < n) (hfee : fee.id < n)
    (hoex : outExit.id < n) (hpout : pubOut.id < n)
    (hren : isRenew.id < n) (hext : isExit.id < n) (htok : isTokenPay.id < n)
    (etx : tx.v V = recAt mem 0#64) (eacc : account.v V = recAt mem 2#64)
    (einst : inst.v V = recAt mem 4#64) (epost : post.v V = recAt mem 32#64)
    (eop : V opKind.id = (mem 7#64).1) (ept : V payToken.id = (mem 7#64).2)
    (eamt : V amt0.id = (mem 8#64).1) (efee : V fee.id = (mem 8#64).2)
    (eoex : V outExit.id = V amt0.id + V fee.id)
    (epout : V pubOut.id = if V opKind.id = 0#64 then 0#64 else if V opKind.id = 1#64 then V amt0.id + V fee.id else V amt0.id)
    (eren : (V isRenew.id).getLsbD 0 = decide (V opKind.id = 0#64))
    (eext : (V isExit.id).getLsbD 0 = decide (V opKind.id = 1#64))
    (etok : (V isTokenPay.id).getLsbD 0 = decide (V payToken.id ≠ 0#64)) :
    SemBWP mem sponge C V g true n es
      (transitionM tx account inst post opKind payToken amt0 fee outExit pubOut isRenew isExit isTokenPay)
      (fun _ m _ => n ≤ m ∧ EntryValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold transitionM k
  bstep zero hzero
  bstep one hone
  let z : DW := ⟨zero, zero, zero, zero⟩
  have hzz : z.v V = Dg.zero := by simp [z, DW.v, hzero, Dg.zero]
  have hzlt : z.Lt _ := ⟨by omega, by omega, by omega, by omega⟩
  bstep k9 hk9; bstep ca hca
  bstep k10 hk10; bfrag readD_bwp (by omega) with recipient hrecip
  bstep k12 hk12; bfrag readD_bwp (by omega) with salt hsalt
  bstep k14 hk14; bfrag readD_bwp (by omega) with smallDesc hsmallDesc
  bstep k30 hk30; bfrag readD_bwp (by omega) with wideDesc hwideDesc
  bstep k34 hk34; bfrag readD_bwp (by omega) with venue hvenue
  bstep k36 hk36; bfrag readD_bwp (by omega) with selfDesc hselfDesc
  bstep k16 hk16; bstep nn hnn
  bstep k17 hk17; bstep dn hdn
  bstep k18 hk18; bstep ap hap
  bstep k19 hk19; bstep res hres
  bstep k20 hk20
  refine (readNode_bwp (by omega)).step ?_
  intro root _ _ _ ⟨_, hroot, hrootCan, hrootVal⟩
  bstep k24 hk24
  refine (readNode_bwp (by omega)).step ?_
  intro pending _ _ _ ⟨_, hpend, hpendCan, hpendVal⟩
  bstep k28 hk28; bfrag readD_bwp (by omega) with vk hvk
  bstep uAsset hassetPos
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hsmallNz⟩
  bfrag eqDM'_bwp (by dlt) (hzlt.mono (by omega)) with noWide hnoWide
  bstep knarrow hknarrow
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hnarrow⟩
  bstep ktag hktag; bstep ksd hksd; bstep kmd hkmd
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with terms hterms
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsEq⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hpresBd⟩
  bstep k256 hk256
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hnBd⟩
  bstep uIdx hidxLt
  bstep kcap3 hkcap3
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hnextBd⟩
  bstep kfront hkfront
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro fr0 _ _ _ ⟨_, hleft0, hpreTree, hfr0v⟩
  rcases fr0 with ⟨left0, preTree⟩
  dsimp only at hleft0 hpreTree hfr0v ⊢
  bstep kanc hkanc
  refine (viewM_bwp hp (hpreTree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩)
    (base := kanc) (nW := nn.2) (reserve0 := res.1) (reserve1 := res.2) (present := ap.2)
    ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (hpend.mono (by omega))).step ?_
  intro preV _ _ _ ⟨_, hpreV, hpreVv⟩
  refine (sameD_bwp hpreV (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreEq⟩
  -- Operation guards
  bstep k3 hk3
  bstep uOp hopLt
  bstep k2 hk2
  bstep isPay hisPay
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hptBd⟩
  bstep notPay hnotPay
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hnonPayZero⟩
  bstep klim hklim
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hex1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hex2⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hex3⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hex4⟩
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hpay1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hpay2⟩
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hren1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hren2⟩
  bstep pubAssetW0 hpubAssetW0
  let pubAsset : DW := ⟨pubAssetW0, zero, zero, zero⟩
  -- Transaction digest
  bstep keight hkeight
  bfrag hashD_bwp hs (by dlt) (hzlt.mono (by omega)) with hd1 hhd1
  bfrag hashD_bwp hs (hzlt.mono (by omega)) (by dlt) with hd2 hhd2
  bfrag hashD_bwp hs (by dlt) (by dlt) with exitDue hexitDue
  bfrag muxD_bwp (by omega) (by dlt) (hzlt.mono (by omega)) with txDue htxDue
  bfrag hashD_bwp hs (by dlt) (by dlt) with hstx hhstx
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with expTx hexpTx
  bstep renOrEx hrenOrEx
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (htx.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, htxEq⟩
  -- Scope & binding
  refine (hash32FramedM_bwp hp "solana-squared.shielded-scope/v1" (parts := [(32, inst.wires), (32, account.wires)])
    (fun p hp' x hx => by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hinst
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> omega
      · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> omega)).step ?_
  intro sc _ _ _ ⟨_, hsc, hvsc⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-renew/v1" (parts := [(32, sc.wires)])
    (fun p hp' x hx => by
      have ⟨hs1, hs2, hs3, hs4⟩ := hsc
      simp at hp'; subst hp'
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega)).step ?_
  intro bRenew _ _ _ ⟨_, hbRenew, hvbRenew⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-exit/v1"
    (parts := [(32, sc.wires), (32, recipient.wires), (8, [amt0]), (8, [fee])]) ?_).step ?_
  · have ⟨hs1, hs2, hs3, hs4⟩ := hsc
    have hrecLt : recipient.Lt _ := by dlt
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hrecLt
    intro p hp' x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp at hx; subst hx; omega
    · simp at hx; subst hx; omega
  intro bExit _ _ _ ⟨_, hbExit, hvbExit⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-pay/v1"
    (parts := [(32, sc.wires), (32, tx.wires), (8, [amt0])]) ?_).step ?_
  · have ⟨hs1, hs2, hs3, hs4⟩ := hsc
    obtain ⟨ht1, ht2, ht3, ht4⟩ := htx
    intro p hp' x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp at hx; subst hx; omega
  intro bPay _ _ _ ⟨_, hbPay, hvbPay⟩
  bfrag muxD_bwp (by omega) (hbExit.mono (by omega)) hbPay with bEP hbEP
  bfrag muxD_bwp (by omega) (hbRenew.mono (by omega)) (by dlt) with bnd hbnd
  -- Invoke TransparentMachine region 0 on childBase
  bstep uChild hchildPos
  refine (childM_bwp (by omega)).step ?_
  intro out _ _ _ ⟨_, houtId, hchEven, hchLow, hchCall, houtVal⟩
  bfrag fourM_bwp (by omega) 0 0 with p5Desc hp5Desc
  bfrag eqDM'_bwp (by dlt) (by dlt) with wide hwide
  bfrag eqDM'_bwp (by dlt) (by dlt) with isSm hisSm
  bstep descOk hdescOk
  bstep uDesc hdescReq
  bstep kinit4 hkinit4
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hwideGe⟩
  -- Bind all 37 public words + 4 context words
  bfrag fourM_bwp (by omega) nameWords 0 with anchor hanchor
  bfrag fourM_bwp (by omega) nameWords 4 with scOut hscOut
  refine (sameD_bwp (hsc.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hscSame⟩
  bfrag fourM_bwp (by omega) nameWords 8 with nf0 hnf0
  bfrag fourM_bwp (by omega) nameWords 12 with nf1 hnf1
  bfrag fourM_bwp (by omega) nameWords 16 with cm0 hcm0
  bfrag fourM_bwp (by omega) nameWords 20 with cm1 hcm1
  bfrag fourM_bwp (by omega) nameWords 24 with cm2 hcm2
  bfrag fourM_bwp (by omega) nameWords 28 with paOut hpaOut
  refine (sameD_bwp (⟨by dsimp [pubAsset]; omega, by dsimp [pubAsset]; omega,
    by dsimp [pubAsset]; omega, by dsimp [pubAsset]; omega⟩ : pubAsset.Lt _) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpaSame⟩
  bfrag wordM_bwp (by omega) (nameWords + 32) with poOut hpoOut
  bstep uPo hpoSame
  bfrag fourM_bwp (by omega) nameWords 33 with b33 hb33
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hb33Same⟩
  bfrag fourM_bwp (by omega) nameWords 37 with b37 hb37
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hb37Same⟩
  -- Nullifiers distinct and nonzero, anchor in window
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hnf0Nz⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hnf1Nz⟩
  bfrag eqDM'_bwp (by dlt) (by dlt) with nfEq hnfEq
  bstep nfNe hnfNe
  bstep uNfDist hnfDist
  bstep shIdx hshIdx
  bstep ancPtr hancPtr
  bfrag readD_bwp (by omega) with ancCell hancCell
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hancSame⟩
  -- Dynamic-depth frontier push x3 + post frontier + newRoot
  refine (frontierPushM_bwp hp (by omega) (hleft0.mono (by omega)) (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp1 _ _ _ ⟨_, hn1, hl1, hcm0Nz, hfp1v⟩
  rcases fp1 with ⟨n1W_, left1⟩
  dsimp only at hn1 hl1 hfp1v ⊢
  refine (frontierPushM_bwp hp hn1 hl1 (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp2 _ _ _ ⟨_, hn2, hl2, hcm1Nz, hfp2v⟩
  rcases fp2 with ⟨n2W_, left2⟩
  dsimp only at hn2 hl2 hfp2v ⊢
  refine (frontierPushM_bwp hp hn2 hl2 (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp3 _ _ _ ⟨_, hn3, hl3, hcm2Nz, hfp3v⟩
  rcases fp3 with ⟨n3W_, left3⟩
  dsimp only at hn3 hl3 hfp3v ⊢
  bstep kpost hkpost
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro frPost _ _ _ ⟨_, hclaimed, hpostTree, hfrPostv⟩
  rcases frPost with ⟨claimed, postTree⟩
  dsimp only at hclaimed hpostTree hfrPostv ⊢
  refine (sameGridM_bwp (left3.toList.zip claimed.toList) ?_).step ?_
  · intro p hp'
    have ⟨h1, h2⟩ := List.of_mem_zip hp'
    obtain ⟨i, hi, e1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1)
    obtain ⟨j, hj, e2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h2)
    exact ⟨fun k hk => (hl3 i hi k (by simpa [e1] using hk)).mono (by omega),
           fun k hk => (hclaimed j hj k (by simpa [e2] using hk)).mono (by omega)⟩
  intro _ _ _ _ ⟨_, hgridEq⟩
  refine (frontierRootM_bwp hp (by omega) (hl3.mono (by omega)) (hzlt.mono (by omega)) hzz).step ?_
  intro newRoot _ _ _ ⟨_, hnewRoot, hnewRootv⟩
  bstep shN hshN
  bstep newAncPtr hnewAncPtr
  bfrag readD_bwp (by omega) with newAncCell hnewAncCell
  refine (sameD_bwp (hnewRoot.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hnewAncSame⟩
  -- Anchor window FIFO shift
  bstep k256b hk256b
  bstep fullW hfullW
  bstep base2 hbase2
  bstep newBase hnewBase
  bstep n1W hn1W
  bstep countW hcountW
  -- Two sequential GlobalNullifiers insertions
  refine (insertM_bwp hp htbl hpath proofAt ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩ (by dlt)).step ?_
  intro first _ _ _ ⟨_, hfirst, hins1⟩
  refine (insertM_bwp hp htbl hpath (proofAt + 330) hfirst (by dlt)).step ?_
  intro last _ _ _ ⟨_, hlast, hins2⟩
  -- Post View commitment
  refine (viewM_bwp hp (hpostTree.mono (by omega)) hlast (by omega) (by omega) (by omega) (by omega) (by omega) (hpend.mono (by omega))).step ?_
  intro postState _ _ _ ⟨_, hpostState, hpostStatev⟩
  refine (sameD_bwp hpostState (hpost.mono (by omega))).weaken ?_
  intro _ m _ _ ⟨_, hpostEq⟩
  -- Collect every obligation into EntryValid
  have hc9_1 : V ca.1.id = (mem 9#64).1 := by rw [hca.1, hk9]
  have hc9_2 : V ca.2.id = (mem 9#64).2 := by rw [hca.2, hk9]
  have hr10 : recipient.v V = recAt mem 10#64 := by rw [hrecip, hk10]
  have hs12 : salt.v V = recAt mem 12#64 := by rw [hsalt, hk12]
  have hsd14 : smallDesc.v V = recAt mem 14#64 := by rw [hsmallDesc, hk14]
  have hwd30 : wideDesc.v V = recAt mem 30#64 := by rw [hwideDesc, hk30]
  have hve34 : venue.v V = recAt mem 34#64 := by rw [hvenue, hk34]
  have hse36 : selfDesc.v V = recAt mem 36#64 := by rw [hselfDesc, hk36]
  have hn16_1 : V nn.1.id = (mem 16#64).1 := by rw [hnn.1, hk16]
  have hn16_2 : V nn.2.id = (mem 16#64).2 := by rw [hnn.2, hk16]
  have hd17_1 : V dn.1.id = (mem 17#64).1 := by rw [hdn.1, hk17]
  have hd17_2 : V dn.2.id = (mem 17#64).2 := by rw [hdn.2, hk17]
  have ha18_1 : V ap.1.id = (mem 18#64).1 := by rw [hap.1, hk18]
  have ha18_2 : V ap.2.id = (mem 18#64).2 := by rw [hap.2, hk18]
  have hr19_1 : V res.1.id = (mem 19#64).1 := by rw [hres.1, hk19]
  have hr19_2 : V res.2.id = (mem 19#64).2 := by rw [hres.2, hk19]
  have hrt20 : root.val V = readD50 mem 20#64 := by rw [hrootVal, hk20]
  have hpd24 : pending.val V = readD50 mem 24#64 := by rw [hpendVal, hk24]
  have hvk28 : vk.v V = recAt mem 28#64 := by rw [hvk, hk28]
  refine ⟨by omega, ?_⟩
  refine {
    assetPos := by simpa [hzero, hc9_2] using hassetPos
    smallNeZero := by rwa [← hsd14]
    narrowRoom := fun h0 => by
      have hon : (V noWide.id).getLsbD 0 = true := by
        rw [hnoWide, maskOf_getLsbD_zero]
        exact decide_eq_true (hwd30.trans (h0.trans hzz.symm))
      have h1 := hnarrow (by simp [hon])
      have hk_nat : (BitVec.ofNat 64 (4 ^ initialDepth - 4)).toNat = 4 ^ initialDepth - 4 := by
        unfold initialDepth; decide
      simpa [hknarrow, hn16_1, hk_nat] using h1
    termsCommit := by
      have h := hterms.1.symm.trans (htermsEq rfl)
      simpa [PoolTerms.commit, chain, hzz, hktag, hksd, hkmd, hc9_2, hvk28, hsd14, hwd30, hve34, hse36] using h
    termsChain := by
      simpa [hzz, hktag, hksd, hkmd, hc9_2, hvk28, hsd14, hwd30, hve34, hse36] using hterms.2
    presentBound := by simpa [hone, ha18_2] using hpresBd rfl
    anchorsBound := by simpa [hk256, hn16_2] using hnBd rfl
    anchorIdxLt := by simpa [ha18_1, hn16_2] using hidxLt
    notesRoom := by
      have h1 := hnextBd rfl
      have hcap3_nat : (BitVec.ofNat 64 (pool5Cap - 3)).toNat = pool5Cap - 3 := by
        unfold pool5Cap pool5Depth; decide
      simpa [hkcap3, hn16_1, hcap3_nat] using h1
    preRootCanon := hrt20 ▸ hrootCan
    prePendingCanon := hpd24 ▸ hpendCan
    preViewOk := by
      have hpre := hpreVv.symm.trans (hpreEq rfl)
      have hfr2 : preTree.val V = (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).2 := by
        have := congrArg Prod.snd hfr0v; simpa [hkfront, hn16_1] using this
      simpa [hfr2, hd17_1, hrt20, hd17_2, hkanc, hn16_2, hr19_1, hr19_2, ha18_2, hpd24] using hpre
    opKindLt := by simpa [hk3, eop] using hopLt
    payTokenBound := by simpa [hone, ept] using hptBd rfl
    nonPayZeroToken := fun hne => by
      have hon : (true && (V notPay.id).getLsbD 0) = true := by
        rw [hnotPay, hisPay, maskOf_not_eq, maskOf_getLsbD_zero, hk2, eop]; simp [hne]
      simpa [ept, hzero] using hnonPayZero hon
    exitGuards := fun hex => by
      have hon : (true && (V isExit.id).getLsbD 0) = true := by rw [eext, eop, hex]; rfl
      have hlim_nat : (BitVec.ofNat 64 amountLimit).toNat = amountLimit := by unfold amountLimit; decide
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [eamt, hklim, hlim_nat] using hex1 hon
      · simpa [efee, hklim, hlim_nat] using hex2 hon
      · simpa [hzero, eoex, eamt, efee] using hex3 hon
      · simpa [eoex, eamt, efee, hklim, hlim_nat] using hex4 hon
    payGuards := fun hpy => by
      have hon : (true && (V isPay.id).getLsbD 0) = true := by
        rw [hisPay, maskOf_getLsbD_zero, hk2, eop, hpy]; rfl
      have hlim_nat : (BitVec.ofNat 64 amountLimit).toNat = amountLimit := by unfold amountLimit; decide
      exact ⟨by simpa [hzero, eamt] using hpay1 hon, by simpa [eamt, hklim, hlim_nat] using hpay2 hon⟩
    renewGuards := fun hrn => by
      have hon : (true && (V isRenew.id).getLsbD 0) = true := by rw [eren, eop, hrn]; rfl
      exact ⟨by simpa [eamt, hzero] using hren1 hon, by simpa [efee, hzero] using hren2 hon⟩
    txBinding := fun hor => by
      have hon : (true && (V renOrEx.id).getLsbD 0) = true := by
        rw [hrenOrEx, BitVec.getLsbD_or, eren, eext, eop]
        rcases hor with h0 | h1 <;> simp [h0, h1]
      have h := hexpTx.1.symm.trans (htxEq hon)
      simpa [expectedTxSpec, chain, hzz, hhstx.1, htxDue, eext, eop, hexitDue.1, hhd2.1, hhd1.1,
        hkeight, hs12, hr10, eamt, eacc, etx] using h
    childPos := by simpa [hzero, hc9_1] using hchildPos
    childEven := by simpa [hc9_1] using hchEven
    childLow := by simpa [hc9_1] using hchLow
    childCall := by simpa [hc9_1] using hchCall
    childDescOk := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have hok : (V wide.id).getLsbD 0 = true ∨ (V isSm.id).getLsbD 0 = true := by
        rw [hdescOk, BitVec.getLsbD_or, Bool.or_eq_true] at hdescReq; exact hdescReq
      rcases hok with hw | hs'
      · have hweq : dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 = recAt mem 30#64 := by
          rw [hwide, maskOf_getLsbD_zero] at hw
          have := (of_decide_eq_true hw).symm
          simpa [hwd30, hp5Desc, hout'] using this
        have hge : 4 ^ initialDepth ≤ (mem 16#64).1.toNat := by
          have := hwideGe (by simp [hw])
          have hk_nat : (BitVec.ofNat 64 (4 ^ initialDepth)).toNat = 4 ^ initialDepth := by unfold initialDepth; decide
          simpa [hkinit4, hk_nat, hn16_1] using this
        exact Or.inr ⟨hweq, hge⟩
      · rw [hisSm, maskOf_getLsbD_zero] at hs'
        have := (of_decide_eq_true hs').symm
        exact Or.inl (by simpa [hsd14, hp5Desc, hout'] using this)
    childWordsOk := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have hsc_eq : sc.v V = scopeSpec P (recAt mem 4#64) (recAt mem 2#64) := by
        simpa [scopeSpec, einst, eacc, DW.wires, DW.v, Dg.words] using hvsc
      have hbnd_eq : bnd.v V = bindingSpec P (recAt mem 4#64) (recAt mem 2#64) (recAt mem 10#64) (recAt mem 0#64)
          (mem 7#64).1 (mem 8#64).1 (mem 8#64).2 := by
        have hbr : bRenew.v V = hash32FramedSpec P "solana-squared.shielded-renew/v1" [(32, (sc.v V).words)] := by
          simpa [DW.wires, DW.v, Dg.words] using hvbRenew
        have hbe : bExit.v V = hash32FramedSpec P "solana-squared.shielded-exit/v1"
            [(32, (sc.v V).words), (32, (recAt mem 10#64).words), (8, [(mem 8#64).1]), (8, [(mem 8#64).2])] := by
          simpa [hr10, eamt, efee, DW.wires, DW.v, Dg.words] using hvbExit
        have hbp : bPay.v V = hash32FramedSpec P "solana-squared.shielded-pay/v1"
            [(32, (sc.v V).words), (32, (recAt mem 0#64).words), (8, [(mem 8#64).1])] := by
          simpa [etx, eamt, DW.wires, DW.v, Dg.words] using hvbPay
        simp only [bindingSpec, hbnd, hbEP, eren, eext, eop, hbr, hbe, hbp, hsc_eq]
        split <;> simp
      have hpa_eq : pubAsset.v V = ⟨if (mem 7#64).2 ≠ 0#64 then (mem 9#64).2 else 0#64, 0#64, 0#64, 0#64⟩ := by
        simp only [pubAsset, DW.v, hpubAssetW0, etok, ept, hc9_2, hzero, decide_eq_true_eq]
      have hne_nf : nf0.v V ≠ nf1.v V := by
        rw [hnfNe, hnfEq, maskOf_not_eq, maskOf_getLsbD_zero] at hnfDist
        simpa using hnfDist
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := (hancSame rfl).symm.trans hanchor
        simpa [hancCell, hancPtr, hshIdx, hkanc, ha18_1, hout'] using h.symm
      · have h := (hscSame rfl).symm.trans hsc_eq
        simpa [hscOut, hout'] using h
      · simpa [hnf0, hout'] using hnf0Nz
      · simpa [hnf1, hout'] using hnf1Nz
      · simpa [hnf0, hnf1, hout'] using hne_nf
      · simpa [hcm0, hout'] using hcm0Nz
      · simpa [hcm1, hout'] using hcm1Nz
      · simpa [hcm2, hout'] using hcm2Nz
      · have h := (hpaSame rfl).symm.trans hpa_eq
        simpa [hpaOut, hout'] using h
      · have h := hpoSame.symm.trans (epout.trans (by rw [eop, eamt, efee]))
        simpa [hpoOut, hout'] using h
      · have h := (hb33Same rfl).symm.trans hbnd_eq
        simpa [hb33, hout'] using h
      · have h := (hb37Same rfl).symm.trans hbnd_eq
        simpa [hb37, hout'] using h
    frontierUpdated := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have hl0_eq : Grid.val V left0 = (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).1 := by
        have := congrArg Prod.fst hfr0v; simpa [hkfront, hn16_1] using this
      have hfp1_eq : (V n1W_.id, Grid.val V left1) =
          frontierPushSpec P (mem 16#64).1 (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).1
            (dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) (nameWords + 16)) := by
        simpa [hn16_1, hl0_eq, hcm0, hout'] using hfp1v
      have hfp2_eq : (V n2W_.id, Grid.val V left2) =
          frontierPushSpec P (frontierPushSpec P (mem 16#64).1 (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).1
            (dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) (nameWords + 16))).1
            (frontierPushSpec P (mem 16#64).1 (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).1
              (dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) (nameWords + 16))).2
            (dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) (nameWords + 20)) := by
        simpa [congrArg Prod.fst hfp1_eq, congrArg Prod.snd hfp1_eq, hcm1, hout'] using hfp2v
      have hfp3_eq : (V n3W_.id, Grid.val V left3) =
          frontierPushSpec P (V n2W_.id) (Grid.val V left2) (cm2.v V) := hfp3v
      have hclaimed_eq : Grid.val V claimed = (frontierSpec P mem (BitVec.ofNat 64 postAt) (V n3W_.id)).1 := by
        have := congrArg Prod.fst hfrPostv; simpa [hkpost] using this
      refine ⟨?_, ?_⟩
      · intro p hp' q hq'
        have hzip : (Grid.val V left3).toList.zip (Grid.val V claimed).toList =
            (left3.toList.zip claimed.toList).map (fun r => (r.1.map (DW.v V), r.2.map (DW.v V))) := by
          simp only [Grid.val, Array.toList_map, List.zip_map]
        have hp_raw : p ∈ (Grid.val V left3).toList.zip (Grid.val V claimed).toList := by
          simpa [congrArg Prod.snd hfp3_eq, congrArg Prod.fst hfp3_eq, congrArg Prod.fst hfp2_eq,
            congrArg Prod.snd hfp2_eq, hcm2, hout', hclaimed_eq] using hp'
        rw [hzip, List.mem_map] at hp_raw
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp_raw
        have hqzip : (a.map (DW.v V)).toList.zip (b.map (DW.v V)).toList =
            (a.toList.zip b.toList).map (fun x => (x.1.v V, x.2.v V)) := by
          simp only [Array.toList_map, List.zip_map]
        rw [hqzip, List.mem_map] at hq'
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hq'
        exact hgridEq (a, b) hab (x, y) hxy
      · have hnr := hnewRootv.symm.trans (hnewAncSame rfl)
        simpa [congrArg Prod.fst hfp3_eq, congrArg Prod.snd hfp3_eq, congrArg Prod.fst hfp2_eq,
          congrArg Prod.snd hfp2_eq, hcm2, hnewAncCell, hnewAncPtr, hshN, hkanc, hn16_2, hout'] using hnr
    nullifiersAndPostOk := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have hn3_eq : V n3W_.id = (mem 16#64).1 + 1#64 + 1#64 + 1#64 := by
        have h1 : V n1W_.id = (mem 16#64).1 + 1#64 := by
          have := congrArg Prod.fst hfp1v; simpa [frontierPushSpec, hn16_1] using this
        have h2 : V n2W_.id = V n1W_.id + 1#64 := by
          have := congrArg Prod.fst hfp2v; simpa [frontierPushSpec] using this
        have h3 : V n3W_.id = V n2W_.id + 1#64 := by
          have := congrArg Prod.fst hfp3v; simpa [frontierPushSpec] using this
        rw [h3, h2, h1]
      have hpostTree_eq : postTree.val V = (frontierSpec P mem (BitVec.ofNat 64 postAt) ((mem 16#64).1 + 1#64 + 1#64 + 1#64)).2 := by
        have := congrArg Prod.snd hfrPostv; simpa [hkpost, hn3_eq] using this
      have hfull_eq : (V fullW.id).getLsbD 0 = decide ((mem 16#64).2 = BitVec.ofNat 64 256) := by
        rw [hfullW, maskOf_getLsbD_zero, hn16_2, hk256b]
      have hnb_eq : V newBase.id = if decide ((mem 16#64).2 = BitVec.ofNat 64 256) then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt := by
        rw [hnewBase, hfull_eq, hbase2, hkanc]
      have hcnt_eq : V countW.id = if decide ((mem 16#64).2 = BitVec.ofNat 64 256) then (mem 16#64).2 else (mem 16#64).2 + 1#64 := by
        rw [hcountW, hfull_eq, hn1W, hn16_2]
      refine ⟨first.toV V, last.toV V, ?_, ?_, ?_⟩
      · simpa [Tree.toV, hd17_1, hrt20, hd17_2, hnf0, hout'] using hins1
      · simpa [Tree.toV, hnf1, hout'] using hins2
      · have hpv := hpostStatev.symm.trans ((hpostEq rfl).trans epost)
        have hd_bv : BitVec.ofNat 64 (last.toV V).depth = V last.depth.id := by
          simp [Tree.toV]
        have hn_bv : BitVec.ofNat 64 (last.toV V).next = V last.next.id := by
          simp [Tree.toV]
        simpa [hd_bv, hn_bv, Tree.toV, hpostTree_eq, hnb_eq, hcnt_eq, hr19_1, hr19_2, ha18_2, hpd24] using hpv
  }

set_option maxHeartbeats 6000000 in
theorem entry_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C) (h10 : 10 ≤ n) :
    SemBWP mem sponge C V g true n es entryProg (fun r _ _ =>
      Published mem 0 0 [] (V r.id) ∧ EntryValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold entryProg k
  bstep z hz
  bstep one hone
  bstep txp etxp
  refine (readD_bwp (by omega)).step ?_
  intro tx _ _ _ ⟨_, txlt, etx⟩
  bstep kp ekp
  refine (readD_bwp (by omega)).step ?_
  intro account _ _ _ ⟨_, acclt, ekey⟩
  bstep ip eip
  refine (readD_bwp (by omega)).step ?_
  intro inst _ _ _ ⟨_, instlt, einst⟩
  bstep a6 ha6
  bstep pos hp6
  bstep a7 ha7
  bstep op hop
  bstep a8 ha8
  bstep vals hvals
  bstep sp esp
  refine (readD_bwp (by omega)).step ?_
  intro post _ _ _ ⟨_, postlt, epost⟩
  bstep renew hrenew
  bstep exit hexit
  bstep token htoken
  bstep total htotal
  bstep paid hpaid
  bstep pubOut hout
  bstep neg hneg
  bstep d0 hd0
  bstep d1 hd1
  have txe : tx.v V = recAt mem 0#64 := by rw [etx rfl, etxp]
  have ke : account.v V = recAt mem 2#64 := by rw [ekey rfl, ekp]
  have ie : inst.v V = recAt mem 4#64 := by rw [einst rfl, eip]
  have pe : post.v V = recAt mem 32#64 := by rw [epost rfl, esp]
  dsimp only [W.toConsPtr] at hp6 hop hvals
  rw [ha6] at hp6
  rw [ha7] at hop
  rw [ha8] at hvals
  refine (transitionM_bwp hs hp htbl hpath (by omega)
    (txlt.mono (by omega)) (acclt.mono (by omega)) (instlt.mono (by omega)) (postlt.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    txe ke ie pe hop.1 hop.2 hvals.1 hvals.2 htotal
    (by rw [hout, hpaid, htotal, hrenew, hexit, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hz, hone]; simp)
    (by rw [hrenew, maskOf_getLsbD_zero, hz])
    (by rw [hexit, maskOf_getLsbD_zero, hone])
    (by rw [htoken, maskOf_getLsbD_zero])).step ?_
  intro _ _ _ _ ⟨_, hvalid⟩
  refine (allocD_bwp (postlt.mono (by omega))).step ?_
  intro ptr _ _ _ ⟨_, _, hptr⟩
  refine (publish_bwp _ (by omega) ?_).step ?_
  · obtain ⟨t1, t2, t3, t4⟩ := txlt
    obtain ⟨a1, a2, a3, a4⟩ := acclt
    obtain ⟨i1, i2, i3, i4⟩ := instlt
    intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro tail _ _ _ ⟨_, _, hpub⟩
  bstep ret hret
  refine .pure fun _ _ _ => ⟨?_, hvalid⟩
  unfold Published
  simp only [W.fromConsPtr, hret, W.fromHashPtr, hptr rfl, epost rfl, esp]
  refine ⟨trivial, hpub.trans ?_⟩
  unfold expected
  rw [← txe, ← ke, ← ie]
  simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hd0, hd1,
    hneg, hout, hpaid, htotal, htoken, hrenew, hexit, maskOf_getLsbD_zero, decide_eq_true_eq,
    hz, hone, hp6.1, hp6.2, hop.1, hop.2, hvals.1, hvals.2]
  rfl

set_option maxRecDepth 8192 in
/-- **Whole-book full entry soundness (`book_entry_sound`):**
Any accepted `entryId` activation of `Pool5Leg.book` directly establishes BOTH:
1. `Published` (the settled post-state root `recAt mem 32#64` and all 17 ClosingBook outputs), AND
2. `EntryValid` (terms commitment, `asset ≠ 0`, pre/post `View` openings, operation guards,
   `childM` hiding proof call with descriptor & 37+4 word bindings, 3-note dynamic frontier
   transition with `4^20` carry row, anchor window FIFO shift, and BOTH sequential
   `GlobalNullifiers` `Inserted` transitions) with ZERO `transition_monotone` abstraction
   and ZERO external `InsertCalls` hypothesis. -/
theorem book_entry_sound {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64) :
    Published mem 0 0 [] r.ret ∧
      EntryValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0) := by
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hinst := has_of book 11 (by decide) book_ids entryId
      (SemM.regionC entryId "pool5_entry" 1 8 entryProg) rfl
    have heq : src = SemM.regionC entryId "pool5_entry" 1 8 entryProg :=
      hinst.unique src hsrc (hreg.trans id)
    rw [heq] at hclen hret hst hfilt hlogOk
    obtain ⟨hsrc0, _, _, _⟩ := semRegionC_no_slots entryId "pool5_entry" 1 8 entryProg
    have hnc : (SemM.regionC entryId "pool5_entry" 1 8 entryProg).ncarry = 8 := by rw [hsrc0]
    rw [hnc] at hclen
    have hpath : PathCallsChecked P mem (BookSem book mem sponge) :=
      fun c hc hrid hok => book_path hp hc hrid hok
    have hlogB : ∀ qr ∈ (evalSrc (SemM.regionC entryId "pool5_entry" 1 8 entryProg) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (BookSem book mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c hc => ?_⟩
      have hmem : c ∈ calls := by
        rw [← hfilt]
        exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩
      exact hcalls c hmem
    have hwp := (SemM.evalSrcC_wp entryId "pool5_entry" 1 8 entryProg r.arg0 r.arg1 r.fuelIn r.carry hclen rs
      (fun ret log =>
        (∀ qr ∈ log, EnvLogOk mem sponge (BookSem book mem sponge) qr) →
        Published mem 0 0 [] ret ∧
          EntryValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0))
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hres := (entry_bwp (H := H) (Q := Q) (P := P) (n := 3 + 8) hs hp htbl hpath (by decide)
          (V := V) (g := ⟨2 + 8⟩) (es := es₁)).hold hlen₁ hgLt hgBit hAgF hStF hLogF
        have hargs : (dwAt 6).v V = dgAt r.carry 4 := by
          simp only [dwAt, DW.v, dgAt]
          have c4 := hvc 4 (by decide)
          have c5 := hvc 5 (by decide)
          have c6 := hvc 6 (by decide)
          have c7 := hvc 7 (by decide)
          simp only [c4, c5, c6, c7]; rfl
        have hpre : (dwAt 2).v V = dgAt r.carry 0 := by
          simp only [dwAt, DW.v, dgAt]
          have c0 := hvc 0 (by decide)
          have c1 := hvc 1 (by decide)
          have c2 := hvc 2 (by decide)
          have c3 := hvc 3 (by decide)
          simp only [c0, c1, c2, c3]; rfl
        rw [hargs, hpre] at hres
        exact hres⟩)
      (hst.trans ok)).2 hlogB
    rw [hret] at hwp
    exact hwp

set_option maxRecDepth 8192 in
theorem book_publishes {r : SRec} (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId)
    (ok : r.status = 0#64) :
    recAt mem (mem r.ret).1 = recAt mem 32#64 ∧ outputs mem (mem r.ret).2 17 = expected mem := by
  have bounded : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := by
    intro src h
    have i := List.mem_map_of_mem (f := fun x : SemSrc => x.regionId) h
    rw [book_ids, List.mem_range] at i
    omega
  let entryChecks : BookContracts book :=
    fun r => if r = entryId then Published else fun _ _ _ _ _ => True
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge entryChecks src := by
    intro src h
    by_cases eq : src.regionId = entryId
    · have inst := has_of book 11 (by decide) book_ids entryId (SemM.regionC entryId "pool5_entry" 1 8 entryProg) rfl
      rw [inst.unique src h (by rw [eq])]
      exact regionSatisfiesContract_of_bwp book sponge entryChecks entryId "pool5_entry" 1 8 entryProg
        (fun mem' _ _ _ _ V es₁ _ _ _ => by
          unfold entryProg k
          bstep z hz; bstep one hone; bstep txp etxp
          refine (readD_bwp (by omega)).step ?_; intro tx _ _ _ ⟨_, txlt, etx⟩
          bstep kp ekp
          refine (readD_bwp (by omega)).step ?_; intro account _ _ _ ⟨_, acclt, ekey⟩
          bstep ip eip
          refine (readD_bwp (by omega)).step ?_; intro inst' _ _ _ ⟨_, instlt, einst⟩
          bstep a6 ha6; bstep pos hp6
          bstep a7 ha7; bstep op hop
          bstep a8 ha8; bstep vals hvals
          bstep sp esp
          refine (readD_bwp (by omega)).step ?_; intro post _ _ _ ⟨_, postlt, epost⟩
          bstep renew hrenew; bstep exit hexit; bstep token htoken
          bstep total htotal; bstep paid hpaid; bstep pubOut hout
          bstep neg hneg; bstep d0 hd0; bstep d1 hd1
          refine (SemBWP.mk (P := fun _ _ _ => True) fun _ _ _ _ _ _ => trivial).step ?_
          intro _ _ _ _ _
          refine (allocD_bwp (postlt.mono (by omega))).step ?_; intro ptr _ _ _ ⟨_, _, hptr⟩
          refine (publish_bwp _ (by omega) ?_).step ?_
          · obtain ⟨t1, t2, t3, t4⟩ := txlt; obtain ⟨a1, a2, a3, a4⟩ := acclt; obtain ⟨i1, i2, i3, i4⟩ := instlt
            intro x hx
            simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          intro tail _ _ _ ⟨_, _, hpub⟩
          bstep ret hret
          refine .pure fun _ _ _ => ?_
          show entryChecks entryId mem' _ _ _ (V ret.id)
          simp only [entryChecks, ↓reduceIte, Published, W.fromConsPtr, hret, W.fromHashPtr, hptr rfl, epost rfl, esp]
          refine ⟨trivial, hpub.trans ?_⟩
          have txe : tx.v V = recAt mem' 0#64 := by rw [etx rfl, etxp]
          have ke : account.v V = recAt mem' 2#64 := by rw [ekey rfl, ekp]
          have ie : inst'.v V = recAt mem' 4#64 := by rw [einst rfl, eip]
          dsimp only [W.toConsPtr] at hp6 hop hvals
          rw [ha6] at hp6; rw [ha7] at hop; rw [ha8] at hvals
          unfold expected
          rw [← txe, ← ke, ← ie]
          simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hd0, hd1,
            hneg, hout, hpaid, htotal, htoken, hrenew, hexit, maskOf_getLsbD_zero, decide_eq_true_eq,
            hz, hone, hp6.1, hp6.2, hop.1, hop.2, hvals.1, hvals.2]
          rfl)
    · intro _ _ _ _ _ _ _ _ _
      show entryChecks src.regionId _ _ _ _ _
      simp only [entryChecks, eq, ↓reduceIte]
  have h := prove_sembook_all_records book bounded sponge entryChecks all mem r run ok
  rw [id] at h
  exact h

/-- **Direct `BookSem` -> `GlobalNullifiers` soundness (no external `InsertCalls` hypothesis):**
From an accepted `entryId` activation of `Pool5Leg.book` starting from an honest ghost
`GlobalNullifiers` state `G`, yields EITHER an honest post-state `G'` with BOTH spent
nullifier keys freshly appended to `hist` (proving `hist ++ [k0, k1]` is `Nodup` and
committed into the published post-state `View`) OR an explicit `MerkleCollision`. -/
theorem book_entry_global_nullifiers_sound {r : SRec} {hist : List Nat} {G : GState}
    (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (htbl : EmptyTableValid P)
    (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (hpre : G.toV (gapLeaf P) (pair P 27) = ⟨(mem 17#64).1.toNat, readD50 mem 20#64, (mem 17#64).2.toNat⟩) :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let k0 := d50Val (keySpec P (dgS S (nameWords + 8)))
    let k1 := d50Val (keySpec P (dgS S (nameWords + 12)))
    let n3 := (mem 16#64).1 + 1#64 + 1#64 + 1#64
    let (_, postTree) := frontierSpec P mem (BitVec.ofNat 64 postAt) n3
    let full := decide ((mem 16#64).2 = BitVec.ofNat 64 256)
    let newBase := if full then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt
    let count := if full then (mem 16#64).2 else (mem 16#64).2 + 1#64
    (∃ G' : GState,
      Inv MAX_400 startDepth maxDepth (hist ++ [k0, k1]) G' ∧
      viewSpec P mem postTree (BitVec.ofNat 64 (G'.toV (gapLeaf P) (pair P 27)).depth)
        (G'.toV (gapLeaf P) (pair P 27)).root (BitVec.ofNat 64 (G'.toV (gapLeaf P) (pair P 27)).next)
        newBase count (mem 19#64).1 (mem 19#64).2 (mem 18#64).2 (readD50 mem 24#64) = recAt mem 32#64)
      ∨ Nonempty (MerkleCollision (gapLeaf P) (pair P 27)) := by
  classical
  have ⟨_, hv⟩ := book_entry_sound hs hp htbl run id ok
  obtain ⟨mid, last, hins1, hins2, hpost⟩ := hv.nullifiersAndPostOk
  rw [← hpre] at hins1
  rcases pair_sound_or_collision inv hins1 hins2 with ⟨G', inv', hG'⟩ | coll
  · exact .inl ⟨G', inv', by rw [hG']; exact hpost⟩
  · exact .inr coll

end Entry

/-! ## 8. Hiding child verification and direct entry corollary -/

/-- **Applying `TransparentMachine` + `TransparentHidingSound` to the `Pool5Spend` hiding child of
`Pool5Leg.book`**: any status-0 `childM` call inside `BookSem Pool5Leg.book mem (realSponge 12 dom)`
whose out record returns the pinned `pool5/verifier.desc` digest yields EITHER a `TurboSHAKE12`
descriptor hash collision OR `IsProof child S ∧ HidingVerified c p stmt S`. -/
theorem pool5_child_hiding_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-- **Direct `BookSem` -> `HidingVerified` child proof extraction from `entryId`:**
Given an accepted `entryId` record of `Pool5Leg.book` over `realSponge 12 dom` and the pinned
descriptor `D` (matching either `smallDesc` at cell 14 or `wideDesc` at cell 30, with the latter
additionally proving `4 ^ initialDepth ≤ next`), directly yields EITHER a `TurboSHAKE12` descriptor
collision OR a genuine `IsProof child S ∧ HidingVerified c p stmt S` on the exact returned
`Pool5Spend` statement words. -/
theorem book_entry_hiding_child_sound {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap}
    {dom : UInt8} {r : SRec} {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom)) (htbl : EmptyTableValid P)
    (run : BookSem book mem (realSponge 12 dom) r) (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (hpin : dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 =
      dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    let base := (mem 9#64).1
    let out := (mem (base + 4#64)).2
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  have ⟨_, hv⟩ := book_entry_sound hs hp htbl run id ok
  exact pool5_child_hiding_sound hv.childEven hv.childLow hv.childCall hpin hD hc hwf hsh

/-- **Applying `TransparentMachine` + `TransparentHidingSound` to the `UniformBlindVC` hiding child
of `CredentialLeg.book`**. -/
theorem credential_child_hiding_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem CredentialLeg.book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof CredentialLeg.installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-! ## 9. Additional negative `#tooth` refutations -/

/-- A value evicted from the ordered list is unusable unless the same
value occurs again in the retained window. -/
#tooth tooth_stale_anchor :
    ∀ (old new : Dg) (rest : List Dg), old ∉ rest → old ≠ new →
      ∀ i : Nat, (rest ++ [new])[i]? ≠ some old := by
  intro old new rest gone ne i e
  have h := List.mem_of_getElem? e
  simp [gone, ne] at h

/-- Without the `4^20` carry row (i.e., evaluating `frontierRootLoopSpec` alone),
a full tree at `next = 4^20` has zero in every base-4 digit `0..19` and collapses
to the exact same root as an empty tree (`next = 0`), regardless of note history. -/
#tooth tooth_frontier_without_carry_collides_with_empty :
    ∀ (P : Permutation) (left : Array (Array Dg)),
      (frontierRootLoopSpec P left (List.range pool5Depth) Dg.zero Dg.zero (BitVec.ofNat 64 pool5Cap)).1 =
      (frontierRootLoopSpec P #[] (List.range pool5Depth) Dg.zero Dg.zero 0#64).1 := by
  intro P left
  have hloop : ∀ (ls : List Nat) (acc early : Dg) (cur : Word),
      (∀ k < ls.length, (cur >>> (2 * k)) &&& 3#64 = 0#64) →
      (frontierRootLoopSpec P left ls acc early cur).1 =
      (frontierRootLoopSpec P #[] ls acc early 0#64).1 := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _; rfl
    | cons l rest ih =>
      intro acc early cur hzero
      have h0 : cur &&& 3#64 = 0#64 := by simpa using hzero 0 (by simp)
      unfold frontierRootLoopSpec
      simp only [h0, BitVec.zero_and, decide_true, ↓reduceIte,
        show (0#64 : Word) = 1#64 ↔ False by decide,
        show (0#64 : Word) = 3#64 ↔ False by decide, decide_false, Bool.true_or, Bool.false_eq_true]
      apply ih
      intro k hk
      have h1 := hzero (k + 1) (by simp; omega)
      have hsh : ((cur >>> (2 : UInt8).toNat) >>> (2 * k)) = cur >>> (2 * (k + 1)) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [BitVec.getLsbD_ushiftRight]
        congr 1
        have : (2 : UInt8).toNat = 2 := rfl
        omega
      rw [hsh]
      exact h1
  apply hloop
  intro k hk
  simp only [List.length_range, pool5Depth] at hk
  apply BitVec.eq_of_toNat_eq
  have hcap : (BitVec.ofNat 64 pool5Cap).toNat = 2 ^ 40 := by unfold pool5Cap pool5Depth; decide
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hcap]
  have hdiv : 2 ^ 40 / 2 ^ (2 * k) = 2 ^ (40 - 2 * k) := Nat.pow_div (by omega) (by decide)
  rw [Nat.shiftRight_eq_div_pow, hdiv]
  have hmod4 : 2 ^ (40 - 2 * k) % 4 = 0 := by
    have hge : 2 ≤ 40 - 2 * k := by omega
    have hsplit : 2 ^ (40 - 2 * k) = 4 * 2 ^ (40 - 2 * k - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
    rw [hsplit]; omega
  have hand3 : ∀ m : Nat, m &&& 3 = m % 4 := fun m => by
    have := Nat.and_two_pow_sub_one_eq_mod m 2
    simpa using this
  simpa [hand3] using hmod4

/-- Before the note tree reaches `4^initialDepth = 4^12`, `EntryValid` refuses
any depth-20 (`wideDesc`) spend whenever `wideDesc ≠ smallDesc`. -/
#tooth tooth_wide_desc_rejected_before_growth :
    ∀ {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg},
      EntryValid H Q P C mem args pre →
      (mem 16#64).1.toNat < 4 ^ initialDepth →
      recAt mem 30#64 ≠ recAt mem 14#64 →
      dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 ≠ recAt mem 30#64 := by
  intro _ _ _ _ _ _ _ hv hlt hne hwide
  rcases hv.childDescOk with hsm | ⟨_, hge⟩
  · exact hne (hwide.symm.trans hsm)
  · exact Nat.not_lt_of_le hge hlt

/-- An account whose terms name no depth-20 circuit (a zero descriptor in cell 30) is checked by the depth-12 circuit alone,
and its note tree ends below `4^12`: what its way out reads. -/
theorem entry_without_wide_stays_at_depth_12
    {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg}
    (hv : EntryValid H Q P C mem args pre) (h0 : recAt mem 30#64 = Dg.zero) :
    dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 = recAt mem 14#64 ∧
      (mem 16#64).1.toNat + 3 < 4 ^ initialDepth := by
  have hroom := hv.narrowRoom h0
  have h4 : 4 ≤ 4 ^ initialDepth := by unfold initialDepth; decide
  refine ⟨?_, by omega⟩
  rcases hv.childDescOk with hsm | ⟨_, hge⟩
  · exact hsm
  · exact absurd hge (by omega)

/-- With a zero `wideDesc`, `EntryValid` refuses a tree that three more notes would fill to `4^12`. -/
#tooth tooth_no_wide_refuses_growth :
    ∀ {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg},
      EntryValid H Q P C mem args pre →
      recAt mem 30#64 = Dg.zero →
      (mem 16#64).1.toNat ≠ 4 ^ initialDepth - 3 := by
  intro _ _ _ _ _ _ _ hv h0 heq
  have := hv.narrowRoom h0
  have h4 : 4 ≤ 4 ^ initialDepth := by unfold initialDepth; decide
  omega

#assert_std_axioms book_ids installed terms_inj d50OfNat_d50Val d50Val_le_max400
  gapLeaf_of_d50 ltWordsSpec_iff ltNode_spec_iff keySpec_canonical
  path_up path_validator validator_of_path
  readNode_bwp ascendM_bwp sameNode_bwp path_region book_path
  Split.accepts Ready.preserves Inserted.step pair_sound_or_collision
  PathCall.paths InsertCalls.inserted book_pair_sound_or_collision
  constDg_bwp eqDM'_bwp neZeroD_bwp constWordsM_bwp literalPart_bwp xorL_bwp take50_bwp
  packOnePartM_bwp packPartsLoop_bwp packParts_bwp framedLoop_bwp framed_bwp
  absorbBlockM_bwp absorbLoop_bwp absorbM_bwp rawM_bwp hash32FramedM_bwp
  chunksWordLoop_bwp chunksLoop_bwp chunksM_bwp quadBlkLoop_bwp quadNodeM_bwp
  ltLimbsM_bwp ltNode_bwp keyM_bwp emptyM_bwp growLookupM_bwp growM_bwp
  updateM_bwp insertM_bwp treeCommitM_bwp
  frontierRowReadM_bwp frontierRowsM_bwp frontierM_bwp viewM_bwp
  frontierPushLoop_bwp frontierPushM_bwp frontierRootLoop_bwp frontierRootM_bwp
  sameRowM_bwp sameGridM_bwp
  publish_bwp expected_length transitionM_bwp entry_bwp book_entry_sound book_publishes
  book_entry_global_nullifiers_sound pool5_child_hiding_sound book_entry_hiding_child_sound
  credential_child_hiding_sound
  tooth_wrong_right_half tooth_slot_past_next tooth_duplicate tooth_stale_anchor
  tooth_frontier_without_carry_collides_with_empty tooth_wide_desc_rejected_before_growth
  entry_without_wide_stays_at_depth_12 tooth_no_wide_refuses_growth

end PanZk.Zkvm.SolanaSquared.Pool5Leg
