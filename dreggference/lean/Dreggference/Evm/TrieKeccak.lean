-- SPDX-License-Identifier: Apache-2.0 OR MIT
import PanZk.Keccak.Keccak256Slab
import Dsig.Tactics.StdAxioms

/-!
# Keccak-256 of a message laid out from constants and witness words

A Merkle-Patricia node's RLP encoding has any byte length and carries its variable parts
(32-byte child digests, value bytes) at byte offsets between constant bytes (RLP headers,
hex-prefix paths, `0x80`, `0xa0`). `Lay` describes such a message: constant bytes `cs`, and
witness words placed at byte offsets, `(o, x)` putting the 8 little-endian bytes of word `x` at
bytes `o ..< o + 8`, XORed into what is there.

`keccakLayW len L` hashes the first `len` bytes of the layout. Its rate limbs are linear forms:
the constant bytes with the `pad10*1` bytes of a `len`-byte message folded in, XOR each placed
word shifted into the one or two limbs it meets (`SlabKeccak.wordTerms`). It allocates
`k256Blocks len` permutation slots (625 words and 600 rows each) and emits 25 absorb rows per
block; the digest is 4 words of the last slot. `keccakLayW_sound`: the digest words are
`keccak256Words msg` for the message the layout spells, which is Jaune's Keccak-256
(`KeccakBridge.keccak256Words_eq_jaune`). Bytes of the layout at and past `len` must be zero,
so a placed word whose upper bytes are zero may hang past the message or overlap a neighbour.
-/

namespace Dreggference.Evm.TrieKeccak
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak PanZk.Keccak.Keccak256Slab
set_option autoImplicit false

structure Lay where
  cs : List UInt8
  pl : List (Nat × Nat)
  deriving Repr, Inhabited

/-- The bytes a list of placed words adds at byte `p`. -/
def placed (w : Nat → BitVec 64) (pl : List (Nat × Nat)) (p : Nat) : UInt8 :=
  pl.foldl (fun b (o, x) => b ^^^ (if o ≤ p ∧ p < o + 8 then byteOf (w x) (p - o) else 0)) 0

/-- Byte `p` of a layout under witness `w`. -/
def Lay.byte (L : Lay) (w : Nat → BitVec 64) (p : Nat) : UInt8 := byteAt L.cs p ^^^ placed w L.pl p

/-- Bit `n` that the placed words add, as `wordTerms` places them. -/
def placedBit (w : Nat → BitVec 64) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (o, x) :: pl, n => (decide (8 * o ≤ n ∧ n < 8 * o + 64) && (w x).getLsbD (n - 8 * o)) ^^ placedBit w pl n

theorem foldl_xor_u8 (f : Nat × Nat → UInt8) :
    ∀ (pl : List (Nat × Nat)) (b : UInt8),
      pl.foldl (fun b q => b ^^^ f q) b = b ^^^ pl.foldl (fun b q => b ^^^ f q) 0
  | [], b => by simp
  | q :: pl, b => by
    simp only [List.foldl_cons]
    rw [foldl_xor_u8 f pl (b ^^^ f q), foldl_xor_u8 f pl (0 ^^^ f q)]
    simp [UInt8.xor_assoc]

theorem placed_bit (w : Nat → BitVec 64) (u : Nat) (hu : u < 8) :
    ∀ (pl : List (Nat × Nat)) (p : Nat), (placed w pl p).toNat.testBit u = placedBit w pl (8 * p + u)
  | [], p => by simp [placed, placedBit]
  | (o, x) :: pl, p => by
    have ih := placed_bit w u hu pl p
    unfold placed at ih ⊢
    rw [List.foldl_cons]
    rw [foldl_xor_u8 (fun q => if q.1 ≤ p ∧ p < q.1 + 8 then byteOf (w q.2) (p - q.1) else 0)] at ih ⊢
    simp only [UInt8.toNat_xor, Nat.testBit_xor, placedBit, UInt8.zero_xor] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : o ≤ p ∧ p < o + 8
    · rw [ite_eq_left h, byteOf_bit _ _ _ hu, decide_eq_true (by omega)]
      simp only [Bool.true_and]
      congr 1; omega
    · rw [ite_eq_right h, decide_eq_false (by omega)]
      simp

theorem termsXor_flatMap_bit (w : Nat → BitVec 64) (g i : Nat) (hi : i < 64) :
    ∀ pl : List (Nat × Nat),
      (termsXor w (pl.flatMap fun q => wordTerms g q.1 q.2)).getLsbD i = placedBit w pl (64 * g + i)
  | [] => by simp [termsXor_nil, placedBit]
  | (o, x) :: pl => by
    rw [List.flatMap_cons, termsXor_append, BitVec.getLsbD_xor, wordTerms_bit w g o x i hi,
      termsXor_flatMap_bit w g i hi pl]
    rfl

/-- The padded `len`-byte message's bytes that do not come from placed words. -/
def padConst (L : Lay) (len p : Nat) : UInt8 :=
  byteAt L.cs p ^^^ (if p = len then 0x01 else 0) ^^^ (if p = k256Last len then 0x80 else 0)

/-- `padConst` with the constant bytes from byte `o` on (`cs`): limb `g` reads bytes
`8 g ..< 8 g + 8` alone (`limbOfBytes_congr`), so its walk starts there (`limbOfBytes_from`). -/
def padConstFrom (cs : List UInt8) (o len p : Nat) : UInt8 :=
  byteAt cs (p - o) ^^^ (if p = len then 0x01 else 0) ^^^ (if p = k256Last len then 0x80 else 0)

/-- Rate limb `g` of the padded message as a linear form. -/
def limbLin (L : Lay) (len g : Nat) : SlabLin :=
  ⟨limbOfBytes (padConstFrom (L.cs.drop (8 * g)) (8 * g) len) g, L.pl.flatMap fun q => wordTerms g q.1 q.2⟩

theorem byteAt_eq_getD : ∀ (l : List UInt8) (p : Nat), byteAt l p = l.getD p 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, p + 1 => byteAt_eq_getD l p

theorem byteAt_drop (l : List UInt8) {n p : Nat} (h : n ≤ p) : byteAt (l.drop n) (p - n) = byteAt l p := by
  simp only [byteAt_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2; omega

/-- Limb `g` reads bytes `8 g ..< 8 g + 8` alone. -/
theorem limbOfBytes_congr {blk blk' : Nat → UInt8} {g : Nat}
    (h : ∀ p, 8 * g ≤ p → p < 8 * g + 8 → blk p = blk' p) : limbOfBytes blk g = limbOfBytes blk' g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi]
  unfold blockBit
  rw [h _ (by omega) (by omega)]

theorem limbOfBytes_from (L : Lay) (len g : Nat) :
    limbOfBytes (padConstFrom (L.cs.drop (8 * g)) (8 * g) len) g = limbOfBytes (padConst L len) g :=
  limbOfBytes_congr fun p hp _ => by unfold padConstFrom padConst; rw [byteAt_drop _ hp]

theorem limbLin_eval (w : Nat → BitVec 64) (L : Lay) (msg : List UInt8)
    (hm : ∀ p, L.byte w p = msg.getD p 0) (g : Nat) :
    (limbLin L msg.length g).eval w = limbOfBytes (k256Pad msg) g := by
  unfold limbLin
  rw [limbOfBytes_from, eval_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (limbOfBytes (padConst L msg.length) g ^^^
    termsXor w (L.pl.flatMap fun q => wordTerms g q.1 q.2)).getLsbD i = _
  rw [BitVec.getLsbD_xor, limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi,
    termsXor_flatMap_bit w g i hi]
  have hu : (64 * g + i) % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : 8 * ((64 * g + i) / 8) + (64 * g + i) % 8 = 64 * g + i := by omega
  rw [← e, ← placed_bit w _ hu L.pl]
  simp only [blockBit, k256Pad, padAt, padConst]
  rw [show (8 * ((64 * g + i) / 8) + (64 * g + i) % 8) / 8 = (64 * g + i) / 8 by omega,
    show (8 * ((64 * g + i) / 8) + (64 * g + i) % 8) % 8 = (64 * g + i) % 8 by omega,
    byteAt_eq_getD msg, ← hm, Lay.byte]
  simp only [UInt8.toNat_xor, Nat.testBit_xor, byteAt_eq_getD]
  cases (L.cs.getD ((64 * g + i) / 8) 0).toNat.testBit ((64 * g + i) % 8) <;>
    cases (placed w L.pl ((64 * g + i) / 8)).toNat.testBit ((64 * g + i) % 8) <;> simp

/-! ## Absorbing linear limbs through permutation slots -/

/-- Row `j` of absorbing block `k` into the slot at `base`, chaining from `prev`. -/
def layRow (lin : Nat → SlabLin) (k : Nat) (prev : Option Nat) (base j : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (base + j))
    (if j < 17 then (prevLin prev j).xor (lin (17 * k + j)) else prevLin prev j)

def layRows (lin : Nat → SlabLin) : Nat → Option Nat → List Nat → List SlabAndRow
  | _, _, [] => []
  | k, prev, b :: bs => (List.range 25).map (layRow lin k prev b) ++ layRows lin (k + 1) (some b) bs

theorem layRows_sound (w : Nat → BitVec 64) (lin : Nat → SlabLin) (P : Nat → UInt8)
    (hlin : ∀ g, (lin g).eval w = limbOfBytes P g) :
    ∀ (bs : List Nat) (k : Nat) (prev : Option Nat),
      (∀ j, j < 25 → prevVal w prev j = spongeState P k j) →
      (∀ b ∈ bs, PortOk w b) →
      (∀ r ∈ layRows lin k prev bs, r.Sat w) →
      ∀ j, j < 25 → prevVal w (lastSlot prev bs) j = spongeState P (k + bs.length) j
  | [], k, prev, hprev, _, _ => fun j hj => by simpa [lastSlot] using hprev j hj
  | b :: bs, k, prev, hprev, hperm, hrows => by
    simp only [layRows] at hrows
    rw [forall_mem_append', forall_mem_map_range] at hrows
    obtain ⟨hb, hrest⟩ := hrows
    have hin : ∀ j, j < 25 → w (b + j) = absorbLimbs (spongeState P k) P k j := by
      intro j hj
      have h := hb j hj
      unfold layRow at h
      rw [eqLin_sat_iff, eval_word] at h
      unfold absorbLimbs
      by_cases hj17 : j < 17
      · rw [ite_eq_left hj17, eval_xor, prevLin_eval, hlin] at h
        rw [ite_eq_left hj17, h, hprev j hj]
      · rw [ite_eq_right hj17, prevLin_eval] at h
        rw [ite_eq_right hj17, h, hprev j hj]
    have hout : ∀ j, j < 25 → prevVal w (some b) j = spongeState P (k + 1) j := by
      intro j hj
      show w (b + 600 + j) = _
      rw [hperm b List.mem_cons_self j hj]
      exact keccakFRounds_congr hin 24 j hj
    have ih := layRows_sound w lin P hlin bs (k + 1) (some b) hout
      (fun b' hb' => hperm b' (List.mem_cons_of_mem _ hb')) hrest
    intro j hj
    rw [show k + (b :: bs).length = k + 1 + bs.length by simp; omega]
    exact ih j hj

/-- Absorb the limbs `lin` through the slots `bases`; the digest is limbs `0 ..< 4` of the last
slot's output. -/
def laySlotsW (bases : List Nat) (lin : Nat → SlabLin) : SlabM (WVec 4) :=
  ⟨fun s =>
    let rows := layRows lin 0 none bases
    let out : WVec 4 := ⟨allocRangeWords (outBase bases) 4, allocRangeWords_length _ 4⟩
    (out, { s with rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem laySlotsW_pubIoRev (bases : List Nat) (lin : Nat → SlabLin) (s : SlabSt) :
    ((laySlotsW bases lin).run s).2.pubIoRev = s.pubIoRev := rfl

theorem laySlotsW_sound (w : Nat → BitVec 64) (bases : List Nat) (lin : Nat → SlabLin)
    (msg : List UInt8) (hlin : ∀ g, (lin g).eval w = limbOfBytes (k256Pad msg) g)
    (hlen : bases.length = k256Blocks msg.length) (hperm : ∀ b ∈ bases, PortOk w b) :
    SlabSound w (laySlotsW bases lin) (fun out => out.vals w = keccak256Words msg) := ⟨by
  intro s hsat
  have hrows : ∀ r ∈ layRows lin 0 none bases, r.Sat w :=
    fun r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))
  have hsp := layRows_sound w lin (k256Pad msg) hlin bases 0 none (fun j _ => rfl) hperm hrows
  obtain ⟨b, bs, rfl⟩ : ∃ b bs, bases = b :: bs := by
    cases bases with
    | nil => simp [k256Blocks] at hlen
    | cons b bs => exact ⟨b, bs, rfl⟩
  have hlast := lastSlot_cons_ne b bs none
  have hob : outBase (b :: bs) = (b :: bs).getLast (List.cons_ne_nil b bs) + 600 := by
    simp [outBase, List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
  have e : ∀ j, j < 4 → w (outBase (b :: bs) + j) =
      spongeState (k256Pad msg) (k256Blocks msg.length) j := by
    intro j hj
    have h := hsp j (by omega)
    rw [hlast] at h
    simp only [prevVal] at h
    rw [hob, h, Nat.zero_add, hlen]
  show [w (outBase (b :: bs) + 0), w (outBase (b :: bs) + 1), w (outBase (b :: bs) + 2),
    w (outBase (b :: bs) + 3)] = keccak256Words _
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  rfl⟩

/-- Keccak-256 of the first `len` bytes of the layout `L`. -/
def keccakLayW (len : Nat) (L : Lay) : SlabM (WVec 4) := do
  let bases ← allocKeccakFSlots (k256Blocks len)
  laySlotsW bases (limbLin L len)

@[simp] theorem keccakLayW_pubIoRev (len : Nat) (L : Lay) (s : SlabSt) :
    ((keccakLayW len L).run s).2.pubIoRev = s.pubIoRev := by
  simp [keccakLayW]

theorem keccakLayW_sound (w : Nat → BitVec 64) (len : Nat) (L : Lay) :
    SlabSound w (keccakLayW len L) (fun out => ∀ msg : List UInt8, msg.length = len →
      (∀ p, L.byte w p = msg.getD p 0) → out.vals w = keccak256Words msg) := by
  unfold keccakLayW
  apply (allocKeccakFSlots_sound w _).step; intro bases ⟨hlen, hperm⟩
  refine ⟨fun s hsat msg hml hm => ?_⟩
  subst hml
  exact (laySlotsW_sound w bases (limbLin L msg.length) msg (limbLin_eval w L msg hm) hlen
    (fun b hb => (hperm b hb).out)).hold s hsat

#assert_std_axioms keccakLayW_sound

end Dreggference.Evm.TrieKeccak
