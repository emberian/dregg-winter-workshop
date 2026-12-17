import PanZk.Solana.FoldTail

/-!
# The Step part that absorbs one chunk: its rows and its BLAKE3 chunk hash

The chunk is held in 256 private data words (four bytes per word, little-endian, low halves) and a
length word `Lc`, `1 ≤ Lc ≤ 1024`; the chunk is the first `Lc` bytes (`chunkBytes`), and every
data byte from `Lc` on is zero (`maskRows`: the words past the last byte's word are zero, the
bytes past the last byte in its word are zero, by one-hot tests of `(Lc - 1) / 4` and a prefix XOR
of them). Sixteen compression slots chain the blocks: slot `j` compresses data block `j` from the
chaining value slot `j - 1` wrote (the IV at slot 0) with counter `chunks`, `CHUNK_START` at slot
0, and, at the last block `m - 1 = (Lc - 1) / 64` selected by a one-hot test, `CHUNK_END` and the
last block's length; the other slots compress full blocks. The chunk's node (chaining value and
block of slot `m - 1`) and its chaining value (slot `m - 1`'s output) are read through one-hot
products.

`chunk_node`: the node and the chaining value the rows hold are `Blake3.chunkOutput` of the chunk
and its `.chain`.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3 PanZk.Solana.Fold
open PanZk.Passkey.Sha256Slab (addRow sumLin addRow_sum andRow_eq)
open PanZk.Solana.LatticeSlab (Consts constCount imageOf)

set_option autoImplicit false

local notation "W" => SlabLin.word

/-! ## Layout (offsets from the part's base `b`) -/

/-- Data word `g < 256`. -/
def dataW (b g : Nat) : Nat := b + 2 + g
def lcW (b : Nat) : Nat := b + 258
def lm1W (b : Nat) : Nat := b + 260
def llW (b : Nat) : Nat := b + 280
def nfW (b : Nat) : Nat := b + 355
def slotBase (b j : Nat) : Nat := b + 400 + compWords * j

/-- `CHUNK_START` on slot 0. -/
def st (j : Nat) : Nat := if j = 0 then 1 else 0

/-- Where slot `j` reads its chaining value. -/
def cvLoc (cb b j i : Nat) : Nat := if j = 0 then cb + constCount + i else compOut (slotBase b (j - 1)) i

def slotIn (cb B b j : Nat) : Blake3Slab.Inputs where
  cv := fun i => cvLoc cb b j i.val
  msg := fun i => dataW b (16 * j + i.val)
  param := fun k => match k with | 0 => B + chunksAt | 1 => b + 313 | 2 => b + 281 + j | 3 => b + 297 + j
  iv := fun k => cb + constCount + k.val

/-- The block's one-hot test: set when `j` is the last block `(Lc - 1) / 64`. -/
def lastM (b j : Nat) : SlabLin := (msk (b + 262 + j)).not

def lenRows (cb B b : Nat) : List SlabAndRow :=
  [nzRow (W (lcW b)) (b + 259),
   SlabAndRow.eqLin (sr63 (b + 259)) (SlabLin.const 1#64),
   SlabAndRow.eqLin (W (lm1W b)) (decLin (W (lcW b)) (b + 259)),
   hiRow (W (lm1W b)) 10 (b + 261),
   SlabAndRow.eqLin (W (b + 261)) SlabLin.zero,
   ⟨W (lm1W b), SlabLin.const 63#64, W (b + 278)⟩,
   addRow (W (b + 278)) (SlabLin.const 1#64) (b + 279),
   SlabAndRow.eqLin (W (llW b)) (sumLin (W (b + 278)) (SlabLin.const 1#64) (b + 279)),
   SlabAndRow.eqLin (W (b + 313)) (SlabLin.shift (B + chunksAt) (.srl 32)),
   selRow (lastM b 0) (W (cb + 3)) (cb + 2) (nfW b)] ++
  (List.range 16).map (fun j =>
    nzRow ((SlabLin.shift (lm1W b) (.srl 6)).xor (SlabLin.const (BitVec.ofNat 64 j))) (b + 262 + j)) ++
  (List.range 16).map (fun j => selRow (lastM b j) (W (llW b)) (cb + 64) (b + 281 + j)) ++
  (List.range 16).map (fun j => selRow (lastM b j) (W (cb + st j + 2)) (cb + st j) (b + 297 + j))

def slotRows (cb B b : Nat) : List SlabAndRow :=
  (List.range 16).flatMap fun j => comp (slotIn cb B b j) (slotBase b j)

/-- The high mask of the last data word: the bytes past the chunk's last byte. -/
def hiMask (k : Nat) : BitVec 64 := ~~~(BitVec.ofNat 64 (2 ^ (8 * (k + 1)) - 1))

def hLin (b : Nat) : SlabLin := xorAll ((List.range 3).map fun k => W (b + 373 + k))

def maskRows (b : Nat) : List SlabAndRow :=
  (List.range 256).map (fun g =>
    nzRow ((SlabLin.shift (lm1W b) (.srl 2)).xor (SlabLin.const (BitVec.ofNat 64 g))) (b + 13200 + g)) ++
  [SlabAndRow.eqLin (W (b + 13456)) SlabLin.zero, ⟨W (lm1W b), SlabLin.const 3#64, W (b + 369)⟩] ++
  (List.range 256).map (fun g =>
    SlabAndRow.eqLin (W (b + 13457 + g)) ((W (b + 13456 + g)).xor (msk (b + 13200 + g)).not)) ++
  (List.range 3).map (fun k => nzRow ((W (b + 369)).xor (SlabLin.const (BitVec.ofNat 64 k))) (b + 370 + k)) ++
  (List.range 3).map (fun k => ⟨(msk (b + 370 + k)).not, SlabLin.const (hiMask k), W (b + 373 + k)⟩) ++
  (List.range 256).map (fun g => ⟨(msk (b + 13200 + g)).not, hLin b, W (b + 13713 + g)⟩) ++
  (List.range 256).map (fun g =>
    ⟨W (dataW b g), (W (b + 13456 + g)).xor (W (b + 13713 + g)), SlabLin.zero⟩)

def nodeRows (cb b : Nat) : List SlabAndRow :=
  (List.range 16).flatMap (fun j => (List.range 8).map fun i =>
    ⟨lastM b j, W (cvLoc cb b j i), W (b + 14000 + 8 * j + i)⟩) ++
  (List.range 16).flatMap (fun j => (List.range 16).map fun i =>
    ⟨lastM b j, W (dataW b (16 * j + i)), W (b + 14128 + 16 * j + i)⟩) ++
  (List.range 16).flatMap (fun j => (List.range 8).map fun i =>
    ⟨lastM b j, W (compOut (slotBase b j) i), W (b + 14384 + 8 * j + i)⟩)

def nodeCv (b i : Nat) : SlabLin := xorAll ((List.range 16).map fun j => W (b + 14000 + 8 * j + i))
def nodeBlock (b i : Nat) : SlabLin := xorAll ((List.range 16).map fun j => W (b + 14128 + 16 * j + i))
def chainLin (b i : Nat) : SlabLin := xorAll ((List.range 16).map fun j => W (b + 14384 + 8 * j + i))

/-! ## The chunk's bytes -/

/-- The chunk: the first `Lc` data bytes. -/
def chunkBytes (w : Nat → BitVec 64) (b : Nat) : Bytes := imageOf w (dataW b 0) (w (lcW b)).toNat

/-- What the length rows and the data mask say. -/
structure LenFacts (w : Nat → BitVec 64) (b : Nat) : Prop where
  pos : 1 ≤ (w (lcW b)).toNat
  le : (w (lcW b)).toNat ≤ 1024
  lm1 : (w (lm1W b)).toNat = (w (lcW b)).toNat - 1
  /-- Data words wholly past the chunk are zero. -/
  zero : ∀ g, g < 256 → (w (lcW b)).toNat ≤ 4 * g → w (dataW b g) = 0#64
  /-- The word holding the last byte has no bytes past it. -/
  part : ∀ g, g < 256 → 4 * g < (w (lcW b)).toNat → (w (lcW b)).toNat < 4 * g + 4 →
    (lo32 (w (dataW b g))).toNat < 256 ^ ((w (lcW b)).toNat - 4 * g)

/-! ## Tests and masks -/

/-- A one-hot test: the mask of `nzRow (x ⊕ j)`, inverted, is set exactly when `x = j`. -/
theorem eqTest_mask {w : Nat → BitVec 64} {x : SlabLin} {j c : Nat} (hj : j < 2 ^ 64)
    (h : (nzRow (x.xor (SlabLin.const (BitVec.ofNat 64 j))) c).Sat w) :
    Mask ((msk c).not.eval w) (decide ((x.eval w).toNat = j)) := by
  have m := (msk_mask w c).not_lin
  rw [nzRow_sound h, eval_xor, eval_const] at m
  have hb : (!decide (x.eval w ^^^ BitVec.ofNat 64 j ≠ 0#64)) = decide ((x.eval w).toNat = j) := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 e)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at this
      exact this
    · intro e
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, e, Nat.xor_self]
      rfl
  rw [hb] at m
  exact m

theorem prod_onehot' {w : Nat → BitVec 64} {m x : SlabLin} {p : Nat} {c : Bool}
    (h : (SlabAndRow.mk m x (W p)).Sat w) (hm : Mask (m.eval w) c) :
    w p = if c then x.eval w else 0#64 := by
  have e := andRow_eq h
  rw [eval_word, hm] at e
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.allOnes_and, BitVec.zero_and] at e ⊢ <;>
    exact e

theorem lt_of_and_not {x : Word} {k : Nat} (h : x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1)) = 0#64) :
    x.toNat < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [BitVec.testBit_toNat]
  by_cases i64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, i64, decide_true, Bool.true_and,
      show ¬ i < k by omega, decide_false, Bool.not_false, Bool.and_true, BitVec.getLsbD_zero,
      Nat.zero_testBit] at this
    exact this
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem srl_toNat (w : Nat → BitVec 64) (x : Nat) (s : Nat) (hs : s < 64) :
    ((SlabLin.shift x (.srl (UInt8.ofNat s))).eval w).toNat = (w x).toNat / 2 ^ s := by
  rw [eval_shift, eval_srl _ _ (by rw [PanZk.Passkey.Sha256Slab.u8_toNat s (by omega)]; omega),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, PanZk.Passkey.Sha256Slab.u8_toNat s (by omega)]

theorem len_facts {w : Nat → BitVec 64} {cb B b : Nat} (hl : ∀ r ∈ lenRows cb B b, r.Sat w)
    (hm : ∀ r ∈ maskRows b, r.Sat w) : LenFacts w b := by
  have nz := nzRow_sound (hl (nzRow (W (lcW b)) (b + 259)) (by simp [lenRows]))
  have one := (eqLin_sat_iff w _ _).1 (hl (SlabAndRow.eqLin (sr63 (b + 259)) (SlabLin.const 1#64))
    (by simp [lenRows]))
  rw [eval_sr63, eval_const] at one
  have t : top (w (b + 259)) = true := by
    have := top_shr (w (b + 259)); rw [one] at this
    cases e : top (w (b + 259)) <;> simp_all
  rw [t, eval_word] at nz
  have pos : (w (lcW b)).toNat ≠ 0 := by
    intro z; rw [toNat_eq_zero.1 z] at nz; simp at nz
  have lm := (eqLin_sat_iff w _ _).1 (hl (SlabAndRow.eqLin (W (lm1W b)) (decLin (W (lcW b)) (b + 259)))
    (by simp [lenRows]))
  rw [eval_word] at lm
  have lm1 : (w (lm1W b)).toNat = (w (lcW b)).toNat - 1 := by
    rw [lm, decLin_toNat (hl (nzRow (W (lcW b)) (b + 259)) (by simp [lenRows])) (by rw [eval_word]; exact pos),
      eval_word]
  have hi := hiRow_sound (hl (hiRow (W (lm1W b)) 10 (b + 261)) (by simp [lenRows]))
    (by have := (eqLin_sat_iff w _ _).1 (hl (SlabAndRow.eqLin (W (b + 261)) SlabLin.zero) (by simp [lenRows]))
        rwa [eval_word, eval_zero] at this)
  rw [eval_word] at hi
  have hlc := (w (lcW b)).isLt
  -- the one-hot word test, the prefix and the high mask
  have p4 : ((SlabLin.shift (lm1W b) (.srl 2)).eval w).toNat = (w (lm1W b)).toNat / 4 :=
    srl_toNat w (lm1W b) 2 (by decide)
  have eqg : ∀ g, g < 256 → Mask ((msk (b + 13200 + g)).not.eval w) (decide ((w (lm1W b)).toNat / 4 = g)) := by
    intro g hg
    have := eqTest_mask (by omega) (hm (nzRow ((SlabLin.shift (lm1W b) (.srl 2)).xor
      (SlabLin.const (BitVec.ofNat 64 g))) (b + 13200 + g)) (by
        simp only [maskRows, List.mem_append, List.mem_map, List.mem_range]
        exact .inl (.inl (.inl (.inl (.inl (.inl ⟨g, hg, rfl⟩)))))))
    rwa [p4] at this
  have pre : ∀ g, g ≤ 256 → w (b + 13456 + g) =
      if (w (lm1W b)).toNat / 4 < g then BitVec.allOnes 64 else 0#64 := by
    intro g hg
    induction g with
    | zero =>
      have := (eqLin_sat_iff w _ _).1 (hm (SlabAndRow.eqLin (W (b + 13456)) SlabLin.zero) (by simp [maskRows]))
      rw [eval_word, eval_zero] at this
      simp [this]
    | succ g ih =>
      have e := (eqLin_sat_iff w _ _).1 (hm (SlabAndRow.eqLin (W (b + 13457 + g))
        ((W (b + 13456 + g)).xor (msk (b + 13200 + g)).not)) (by
          simp only [maskRows, List.mem_append, List.mem_map, List.mem_range]
          exact .inl (.inl (.inl (.inl (.inr ⟨g, by omega, rfl⟩))))))
      rw [eval_word, eval_xor, eval_word, ih (by omega), eqg g (by omega)] at e
      rw [show b + 13456 + (g + 1) = b + 13457 + g by omega, e]
      by_cases a : (w (lm1W b)).toNat / 4 < g
      · simp [a, show (w (lm1W b)).toNat / 4 < g + 1 by omega, show (w (lm1W b)).toNat / 4 ≠ g by omega]
      · by_cases c : (w (lm1W b)).toNat / 4 = g
        · simp [a, c]
        · simp [a, c, show ¬ (w (lm1W b)).toNat / 4 < g + 1 by omega]
  have r4 := andRow_eq (hm ⟨W (lm1W b), SlabLin.const 3#64, W (b + 369)⟩ (by simp [maskRows]))
  rw [eval_word, eval_word, eval_const] at r4
  have r4n : (w (b + 369)).toNat = (w (lm1W b)).toNat % 4 := by
    rw [r4, BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hp : ∀ k, k < 3 → w (b + 373 + k) = if (w (lm1W b)).toNat % 4 = k then hiMask k else 0#64 := by
    intro k hk
    have m := eqTest_mask (by omega) (hm (nzRow ((W (b + 369)).xor (SlabLin.const (BitVec.ofNat 64 k)))
      (b + 370 + k)) (by
        simp only [maskRows, List.mem_append, List.mem_map, List.mem_range]
        exact .inl (.inl (.inl (.inr ⟨k, hk, rfl⟩)))))
    rw [eval_word, r4n] at m
    have e := andRow_eq (hm ⟨(msk (b + 370 + k)).not, SlabLin.const (hiMask k), W (b + 373 + k)⟩ (by
      simp only [maskRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inl (.inr ⟨k, hk, rfl⟩))))
    rw [eval_word, eval_const, m] at e
    rw [e]
    by_cases c : (w (lm1W b)).toNat % 4 = k <;> simp only [c, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, BitVec.allOnes_and, BitVec.zero_and]
  have hH : (w (lm1W b)).toNat % 4 < 3 → (hLin b).eval w = hiMask ((w (lm1W b)).toNat % 4) := by
    intro h3
    exact xorAll_onehot w (fun k => b + 373 + k) 3 _ _ h3 fun k hk => by
      rw [hp k hk]
      by_cases c : (w (lm1W b)).toNat % 4 = k
      · simp [c]
      · simp [c, show k ≠ (w (lm1W b)).toNat % 4 from fun e => c e.symm]
  have q : ∀ g, g < 256 → w (b + 13713 + g) =
      if (w (lm1W b)).toNat / 4 = g then (hLin b).eval w else 0#64 := by
    intro g hg
    have := prod_onehot' (hm ⟨(msk (b + 13200 + g)).not, hLin b, W (b + 13713 + g)⟩ (by
      simp only [maskRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inr ⟨g, hg, rfl⟩))) (eqg g hg)
    rw [this]; simp only [decide_eq_true_eq]
  have chk : ∀ g, g < 256 → w (dataW b g) &&& (w (b + 13456 + g) ^^^ w (b + 13713 + g)) = 0#64 := by
    intro g hg
    have := andRow_eq (hm ⟨W (dataW b g), (W (b + 13456 + g)).xor (W (b + 13713 + g)), SlabLin.zero⟩ (by
      simp only [maskRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨g, hg, rfl⟩))
    rw [eval_zero, eval_word, eval_xor, eval_word, eval_word] at this
    exact this.symm
  refine ⟨by omega, by omega, lm1, ?_, ?_⟩
  · intro g hg hz
    have c := chk g hg
    rw [pre g (by omega), q g hg, ite_eq_left (by omega), ite_eq_right (by omega), BitVec.xor_zero,
      BitVec.and_allOnes] at c
    exact c
  · intro g hg h1 h2
    have c := chk g hg
    have pg : (w (lm1W b)).toNat / 4 = g := by omega
    rw [pre g (by omega), q g hg, ite_eq_right (by omega), if_pos pg, BitVec.zero_xor,
      hH (by omega), hiMask] at c
    have := lt_of_and_not c
    rw [lo32_toNat]
    have e : (w (lcW b)).toNat - 4 * g = (w (lm1W b)).toNat % 4 + 1 := by omega
    rw [e, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    have := Nat.mod_le (w (dataW b g)).toNat (2 ^ 32)
    omega

/-! ## The chunk's blocks are the data words -/

theorem imageOf_length' (w : Nat → BitVec 64) (b : Nat) : (chunkBytes w b).length = (w (lcW b)).toNat := by
  simp [chunkBytes, imageOf]

/-- Data word `g` is the little-endian word of chunk bytes `4 g .. 4 g + 3`, zero padded. -/
theorem data_le32 {w : Nat → BitVec 64} {b : Nat} (F : LenFacts w b) (g : Nat) (hg : g < 256) :
    lo32 (w (dataW b g)) = le32 (((chunkBytes w b).drop (4 * g)).take 4) := by
  let len := (w (lcW b)).toNat
  have ib : dataW b 0 + g = dataW b g := by simp [dataW]
  have take_eq : ((chunkBytes w b).drop (4 * g)).take 4 =
      (List.range' (4 * g) (min 4 (len - 4 * g))).map
        (fun q => UInt8.ofNat ((lo32 (w (dataW b g))).toNat / 256 ^ (q % 4) % 256)) := by
    apply List.ext_getElem?
    intro r
    simp only [chunkBytes, imageOf, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
    by_cases hr : r < 4
    · by_cases hl : 4 * g + r < len
      · simp [hr, hl, show r < min 4 (len - 4 * g) by omega, show (4 * g + r) / 4 = g by omega, len, ib,
          u_eq_lo32]
      · simp [hr, hl, show ¬ r < min 4 (len - 4 * g) by omega, len]
    · simp [hr, show ¬ r < min 4 (len - 4 * g) by omega]
  rw [take_eq]
  by_cases full : 4 * g + 4 ≤ len
  · rw [show min 4 (len - 4 * g) = 4 by omega, LatticeSlab.le32_word]
  · by_cases part : 4 * g < len
    · rw [show min 4 (len - 4 * g) = len - 4 * g by omega]
      exact (LatticeSlab.le32_partial _ g _ (by omega) (by omega) (F.part g hg part (by omega))).symm
    · rw [show min 4 (len - 4 * g) = 0 by omega, F.zero g hg (by omega)]
      rfl

/-- Block `j` of the chunk, as BLAKE3 reads it. -/
def piece (w : Nat → BitVec 64) (b j : Nat) : Bytes := ((chunkBytes w b).drop (64 * j)).take 64

theorem block_words {w : Nat → BitVec 64} {b : Nat} (F : LenFacts w b) (j : Nat) (hj : j < 16) (i : Fin 16) :
    lo32 (w (dataW b (16 * j + i.val))) = (blockWords (piece w b j))[i] := by
  rw [data_le32 F _ (by omega)]
  simp only [piece, blockWords, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [List.drop_take, List.drop_drop, List.take_take, show 64 * j + 4 * i.val = 4 * (16 * j + i.val) by omega,
    show min 4 (64 - 4 * i.val) = 4 by omega]

/-! ## The slots -/

/-- The last block: `(Lc - 1) / 64`. -/
def lastB (w : Nat → BitVec 64) (b : Nat) : Nat := (w (lm1W b)).toNat / 64

/-- The chaining value slot `j` reads. -/
def cvv (w : Nat → BitVec 64) (cb b j : Nat) : W8 := Vector.ofFn fun i => lo32 (w (cvLoc cb b j i.val))

/-- What the length rows say about the slots' parameters and the node's length and flags. -/
structure SlotFacts (w : Nat → BitVec 64) (cb B b : Nat) : Prop where
  last : ∀ j, j < 16 → Mask ((lastM b j).eval w) (decide (lastB w b = j))
  len : ∀ j, j < 16 → lo32 (w (b + 281 + j)) = if lastB w b = j then lo32 (w (llW b)) else 64
  flags : ∀ j, j < 16 → lo32 (w (b + 297 + j)) =
    LatticeSlab.startFlag (decide (j = 0)) ||| (if lastB w b = j then chunkEnd else 0)
  ll : (lo32 (w (llW b))).toNat = (w (lm1W b)).toNat % 64 + 1
  th : lo32 (w (b + 313)) = UInt32.ofNat ((w (B + chunksAt)).toNat / 2 ^ 32)
  nf : lo32 (w (nfW b)) = LatticeSlab.startFlag (decide (lastB w b = 0)) ||| chunkEnd

theorem slot_facts {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb) (hl : ∀ r ∈ lenRows cb B b, r.Sat w) :
    SlotFacts w cb B b := by
  have last : ∀ j, j < 16 → Mask ((lastM b j).eval w) (decide (lastB w b = j)) := by
    intro j hj
    have := eqTest_mask (by omega) (hl (nzRow ((SlabLin.shift (lm1W b) (.srl 6)).xor
      (SlabLin.const (BitVec.ofNat 64 j))) (b + 262 + j)) (by
        simp only [lenRows, List.mem_append, List.mem_map, List.mem_range]
        exact .inl (.inl (.inr ⟨j, hj, rfl⟩))))
    have p6 : ((SlabLin.shift (lm1W b) (.srl 6)).eval w).toNat = (w (lm1W b)).toNat / 2 ^ 6 :=
      srl_toNat w _ 6 (by decide)
    rw [p6] at this
    exact this
  have sel : ∀ m x o t, selRow m x o t ∈ lenRows cb B b → (selRow m x o t).Sat w := fun _ _ _ _ hm => hl _ hm
  refine ⟨last, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have mem : selRow (lastM b j) (W (llW b)) (cb + 64) (b + 281 + j) ∈ lenRows cb B b := by
      simp only [lenRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inr ⟨j, hj, rfl⟩)
    rw [selRow_sound (sel _ _ _ _ mem) (last j hj), eval_word]
    by_cases e : lastB w b = j
    · simp [e]
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]; exact consts_lo k (by decide)
  · intro j hj
    have mem : selRow (lastM b j) (W (cb + st j + 2)) (cb + st j) (b + 297 + j) ∈ lenRows cb B b := by
      simp only [lenRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j, hj, rfl⟩
    rw [selRow_sound (sel _ _ _ _ mem) (last j hj), eval_word]
    by_cases z : j = 0
    · subst z
      by_cases e : lastB w b = 0
      · simp only [e, decide_true, ↓reduceIte, st]
        rw [show cb + 1 + 2 = cb + 3 by omega, consts_lo k (v := 3) (by decide)]; decide
      · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, st]
        rw [consts_lo k (v := 1) (by decide)]; decide
    · by_cases e : lastB w b = j
      · simp only [e, decide_true, ↓reduceIte, st, z]
        rw [show cb + 0 + 2 = cb + 2 by omega, consts_lo k (v := 2) (by decide)]; decide
      · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, st, z]
        rw [consts_lo k (v := 0) (by decide)]; decide
  · have r := andRow_eq (hl ⟨W (lm1W b), SlabLin.const 63#64, W (b + 278)⟩ (by simp [lenRows]))
    rw [eval_word, eval_word, eval_const] at r
    have e := (eqLin_sat_iff w _ _).1 (hl (SlabAndRow.eqLin (W (llW b))
      (sumLin (W (b + 278)) (SlabLin.const 1#64) (b + 279))) (by simp [lenRows]))
    have r63 : (w (b + 278)).toNat = (w (lm1W b)).toNat % 64 := by
      rw [r, BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have a := add_toNat (hl (addRow (W (b + 278)) (SlabLin.const 1#64) (b + 279)) (by simp [lenRows]))
      (by rw [eval_word, eval_const, r63]; have : (1#64).toNat = 1 := rfl; omega)
    rw [eval_word] at e
    rw [lo32_toNat, e, a, eval_word, eval_const, r63]
    have : (1#64).toNat = 1 := rfl
    omega
  · have e := (eqLin_sat_iff w _ _).1 (hl (SlabAndRow.eqLin (W (b + 313))
      (SlabLin.shift (B + chunksAt) (.srl 32))) (by simp [lenRows]))
    rw [eval_word] at e
    have p32 : ((SlabLin.shift (B + chunksAt) (.srl 32)).eval w).toNat = (w (B + chunksAt)).toNat / 2 ^ 32 :=
      srl_toNat w _ 32 (by decide)
    show UInt32.ofNat (w (b + 313)).toNat = _
    rw [e, p32]
  · rw [selRow_sound (sel (lastM b 0) (W (cb + 3)) (cb + 2) (nfW b) (by simp [lenRows])) (last 0 (by decide)),
      eval_word]
    by_cases e : lastB w b = 0
    · simp only [e, decide_true, ↓reduceIte]; rw [consts_lo k (by decide)]; decide
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [consts_lo k (by decide)]; decide

theorem slot_out {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb) (F : LenFacts w b)
    (S : SlotFacts w cb B b) (hs : ∀ r ∈ slotRows cb B b, r.Sat w) (j : Nat) (hj : j < 16) :
    ∀ i : Fin 16, lo32 (w (compOut (slotBase b j) i.val)) =
      (compress (cvv w cb b j) (blockWords (piece w b j)) (w (B + chunksAt)).toNat
        (if lastB w b = j then lo32 (w (llW b)) else 64)
        (LatticeSlab.startFlag (decide (j = 0)) ||| (if lastB w b = j then chunkEnd else 0)))[i] :=
  comp_sound (slotIn cb B b j) _ w _ _ _ _ _ (fun r hr => hs r (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hr⟩))
    (fun i => by simp [slotIn, cvv]) (fun i => block_words F j hj i)
    (fun i => by rw [← u_eq_lo32]; exact k.ivFull ⟨i.val, by omega⟩) rfl S.th (S.len j hj) (S.flags j hj)

/-! ## The chunk hash -/

theorem ll_eq {w : Nat → BitVec 64} {cb B b : Nat} (F : LenFacts w b) (S : SlotFacts w cb B b) :
    lo32 (w (llW b)) = UInt32.ofNat ((w (lcW b)).toNat - 64 * lastB w b) := by
  apply UInt32.toNat_inj.1
  rw [S.ll, UInt32.toNat_ofNat', lastB, F.lm1]
  have := F.pos; have := F.le
  omega

/-- **The chunk's node.** The rows chain the chunk's blocks as `Blake3.chunkOut` does: the node
of the chunk at counter `chunks` is the chaining value slot `lastB` reads, the last block, its
length and `CHUNK_END` (with `CHUNK_START` for a one-block chunk). -/
theorem chunk_output {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb) (F : LenFacts w b)
    (S : SlotFacts w cb B b) (hs : ∀ r ∈ slotRows cb B b, r.Sat w) :
    chunkOutput (chunkBytes w b) (w (B + chunksAt)).toNat =
      ⟨cvv w cb b (lastB w b), blockWords (piece w b (lastB w b)), (w (B + chunksAt)).toNat,
        lo32 (w (llW b)), LatticeSlab.startFlag (decide (lastB w b = 0)) ||| chunkEnd⟩ := by
  have hlen := imageOf_length' w b
  have pos := F.pos; have le := F.le; have lm1 := F.lm1
  let q := lastB w b
  have hq : q = ((w (lcW b)).toNat - 1) / 64 := by simp only [q, lastB, lm1]
  have q16 : q < 16 := by omega
  have pc : pieces 63 (chunkBytes w b) = (List.range (q + 1)).map (piece w b) := by
    rw [LatticeSlab.pieces_eq 63 _ (by omega), hlen, show ((w (lcW b)).toNat + 63) / (63 + 1) = q + 1 by omega]
    rfl
  have chain : ∀ j, j ≤ q → chunkOut iv true (w (B + chunksAt)).toNat ((List.range (q + 1)).map (piece w b)) =
      chunkOut (cvv w cb b j) (decide (j = 0)) (w (B + chunksAt)).toNat
        (((List.range (q + 1)).map (piece w b)).drop j) := by
    intro j hj
    induction j with
    | zero =>
      have : cvv w cb b 0 = iv := by
        apply Vector.ext; intro i hi
        simp only [cvv, cvLoc, ↓reduceIte, Vector.getElem_ofFn]
        rw [← u_eq_lo32]; exact k.ivFull ⟨i, hi⟩
      rw [this]; rfl
    | succ j ih =>
      let L := (List.range (q + 1)).map (piece w b)
      have e1 : L.drop j = piece w b j :: L.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [L]; omega)]; simp [L]
      have e2 : L.drop (j + 1) = piece w b (j + 1) :: L.drop (j + 2) := by
        rw [List.drop_eq_getElem_cons (by simp [L]; omega)]; simp [L]
      have hcv : first8 (compress (cvv w cb b j) (blockWords (piece w b j)) (w (B + chunksAt)).toNat 64
          (if decide (j = 0) = true then chunkStart else 0)) = cvv w cb b (j + 1) := by
        apply Vector.ext; intro i hi
        have o := slot_out k F S hs j (by omega) ⟨i, by omega⟩
        simp only [show lastB w b ≠ j by omega, ↓reduceIte, UInt32.or_zero, Fin.getElem_fin] at o
        have r : (cvv w cb b (j + 1))[i] = lo32 (w (compOut (slotBase b j) i)) := by
          simp [cvv, cvLoc]
        rw [r, o]
        simp [first8, LatticeSlab.startFlag]
      show chunkOut iv true _ L = chunkOut _ _ _ (L.drop (j + 1))
      rw [ih (by omega), e1, e2, chunkOut.eq_3, hcv]
      rfl
  have eq3 : ((List.range (q + 1)).map (piece w b)).drop q = [piece w b q] := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [chunkOutput, pc, chain q (Nat.le_refl _), eq3, chunkOut.eq_2, ll_eq F S]
  simp only [LatticeSlab.startFlag]
  have pl : (piece w b q).length = (w (lcW b)).toNat - 64 * lastB w b := by
    simp only [piece, List.length_take, List.length_drop, hlen]
    omega
  rw [pl]

theorem chunk_chain {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb) (F : LenFacts w b)
    (S : SlotFacts w cb B b) (hs : ∀ r ∈ slotRows cb B b, r.Sat w) (i : Fin 8) :
    (chunkOutput (chunkBytes w b) (w (B + chunksAt)).toNat).chain[i] =
      lo32 (w (compOut (slotBase b (lastB w b)) i.val)) := by
  have q16 : lastB w b < 16 := by have := F.lm1; have := F.le; have := F.pos; unfold lastB; omega
  rw [chunk_output k F S hs, slot_out k F S hs _ q16 ⟨i.val, by omega⟩]
  simp [Output.chain, first8]

/-- The one-hot products read slot `lastB`'s chaining value input, block and output. -/
theorem node_mux {w : Nat → BitVec 64} {cb B b : Nat} (F : LenFacts w b) (S : SlotFacts w cb B b)
    (hn : ∀ r ∈ nodeRows cb b, r.Sat w) :
    (∀ i, i < 8 → (nodeCv b i).eval w = w (cvLoc cb b (lastB w b) i)) ∧
    (∀ i, i < 16 → (nodeBlock b i).eval w = w (dataW b (16 * lastB w b + i))) ∧
    (∀ i, i < 8 → (chainLin b i).eval w = w (compOut (slotBase b (lastB w b)) i)) := by
  have q16 : lastB w b < 16 := by have := F.lm1; have := F.le; have := F.pos; unfold lastB; omega
  have one : ∀ (x : Nat → Nat) (P : Nat → Nat), (∀ j, j < 16 → ⟨lastM b j, W (x j), W (P j)⟩ ∈ nodeRows cb b) →
      (xorAll ((List.range 16).map fun j => W (P j))).eval w = w (x (lastB w b)) := by
    intro x P hmem
    apply xorAll_onehot w P 16 _ _ q16
    intro j hj
    rw [prod_onehot (hn _ (hmem j hj)) (S.last j hj)]
    by_cases e : lastB w b = j
    · subst e; simp
    · simp [e, Ne.symm e]
  refine ⟨fun i hi => one (fun j => cvLoc cb b j i) (fun j => b + 14000 + 8 * j + i) fun j hj => ?_,
    fun i hi => one (fun j => dataW b (16 * j + i)) (fun j => b + 14128 + 16 * j + i) fun j hj => ?_,
    fun i hi => one (fun j => compOut (slotBase b j) i) (fun j => b + 14384 + 8 * j + i) fun j hj => ?_⟩
  · simp only [nodeRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact .inl (.inl ⟨j, hj, i, hi, rfl⟩)
  · simp only [nodeRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨j, hj, i, hi, rfl⟩)
  · simp only [nodeRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact .inr ⟨j, hj, i, hi, rfl⟩

end PanZk.Solana.FoldStep
