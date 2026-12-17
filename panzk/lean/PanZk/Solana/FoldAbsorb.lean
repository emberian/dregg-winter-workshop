import PanZk.Solana.FoldChunk

/-!
# The Step part that absorbs a chunk: `Act.chunkPush` or `Act.chunkRoot`

`FoldChunk` proves what the chunk's rows hash. This module adds the rows that update the image
registers (`Fold.St.absorb`): the counts (`chunks + 1`, `len + Lc`, without wrap), `ended`, the
first 8 bytes on the first chunk, and the last 65 bytes. The last 65 bytes are read from the byte
stream `pad(3) ++ old tail(65) ++ data(1024)` at byte offset `Lc + 3`: the stream's words are the
old tail moved by one byte (`ylin`) and the data words; the word offset `(Lc + 3) / 4` is
selected by `FoldTail.barrel` and the byte offset `(Lc + 3) % 4` by two `shiftLin` stages.

With the push flag the chunk's chaining value and count 1 are written at stack slot `depth`
(one-hot tests of `depth`); with the root flag the chunk's node is kept as the root.

`tail_bytes`: the 65 tail bytes the rows write are `lastN 65 (tail ++ chunk)`.
`absorb_acts`: every satisfying trace performs `Act.chunkPush` or `Act.chunkRoot` with the chunk
the data words hold, or, with both flags clear, leaves the state as it was.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3 PanZk.Solana.Fold
open PanZk.Passkey.Sha256Slab (addRow sumLin addRow_sum andRow_eq)
open PanZk.Solana.LatticeSlab (Consts constCount imageOf)

set_option autoImplicit false

local notation "W" => SlabLin.word

/-! ## The tail stream -/

/-- Stream word `j`: the old tail moved by one byte (`j < 17`), a data word, then zero. -/
def ylin (B j : Nat) : SlabLin :=
  if j = 0 then SlabLin.shift (B + tailAt) (.sll32 (UInt8.ofNat 24)) else shiftLin (B + tailAt + (j - 1)) (B + tailAt + j) 1

def yW (cb b j : Nat) : Nat := if j < 17 then b + 376 + j else if j < 273 then dataW b (j - 17) else cb

/-- Bit `k + 2` of `Lc + 3` in bit 63. -/
def sbw (b n : Nat) : Nat := b + 358 + (n + 2)

def finW (cb b : Nat) : Nat → Nat := (barrel (sbw b) 9 (yW cb b) (b + 14512)).2

def tailRows (cb B b : Nat) : List SlabAndRow :=
  (List.range 17).map (fun j => SlabAndRow.eqLin (W (b + 376 + j)) (ylin B j)) ++
  [addRow (W (lcW b)) (SlabLin.const 3#64) (b + 356),
   SlabAndRow.eqLin (W (b + 357)) (sumLin (W (lcW b)) (SlabLin.const 3#64) (b + 356))] ++
  (List.range 11).map (fun k => SlabAndRow.eqLin (W (b + 358 + k))
    (SlabLin.shift (b + 357) (.sll (UInt8.ofNat (63 - k))))) ++
  (barrel (sbw b) 9 (yW cb b) (b + 14512)).1 ++
  (List.range 18).map (fun i =>
    selRow (msk (b + 359)) (shiftLin (finW cb b i) (finW cb b (i + 1)) 2) (finW cb b i) (b + 15194 + i)) ++
  (List.range 17).map (fun i =>
    selRow (msk (b + 358)) (shiftLin (b + 15194 + i) (b + 15195 + i) 1) (b + 15194 + i) (b + 15212 + i))

/-- Byte `p` of the data words. -/
def dbyte (w : Nat → BitVec 64) (b p : Nat) : UInt8 := byteOf (lo32 (w (dataW b (p / 4)))) (p % 4)

/-- Byte `n` of the stream: three zero bytes, the old tail, the data. -/
def ys (w : Nat → BitVec 64) (B b n : Nat) : UInt8 :=
  if n < 3 then 0 else if n < 68 then byteOf (lo32 (w (B + tailAt + (n - 3) / 4))) ((n - 3) % 4)
  else dbyte w b (n - 68)

theorem stream_byte {w : Nat → BitVec 64} {cb B b : Nat} (hy : ∀ r ∈ tailRows cb B b, r.Sat w)
    (n : Nat) (hn : n < 4 * 273) :
    byteOf (lo32 (w (yW cb b (n / 4)))) (n % 4) = ys w B b n := by
  unfold ys yW
  by_cases j17 : n / 4 < 17
  · have e := (eqLin_sat_iff w _ _).1 (hy (SlabAndRow.eqLin (W (b + 376 + n / 4)) (ylin B (n / 4)))
      (by simp only [tailRows, List.mem_append, List.mem_map, List.mem_range]
          exact .inl (.inl (.inl (.inl (.inl ⟨n / 4, j17, rfl⟩))))))
    rw [eval_word] at e
    simp only [j17, ↓reduceIte, e]
    by_cases j0 : n / 4 = 0
    · simp only [ylin, j0, ↓reduceIte]
      rw [sll24_byte w _ _ (Nat.mod_lt _ (by decide))]
      by_cases n3 : n < 3
      · simp [n3, show n % 4 ≠ 3 by omega]
      · simp [n3, show n % 4 = 3 by omega, show n < 68 by omega, show (n - 3) / 4 = 0 by omega,
          show (n - 3) % 4 = 0 by omega]
    · simp only [ylin, j0, ↓reduceIte]
      rw [shift_byte w _ _ 1 _ (by decide) (Nat.mod_lt _ (by decide))]
      simp only [show ¬ n < 3 by omega, show n < 68 by omega, ↓reduceIte]
      by_cases t : n % 4 + 1 < 4
      · simp only [t, ↓reduceIte]
        rw [show B + tailAt + (n / 4 - 1) = B + tailAt + (n - 3) / 4 by omega,
          show n % 4 + 1 = (n - 3) % 4 by omega]
      · simp only [t, ↓reduceIte]
        rw [show B + tailAt + n / 4 = B + tailAt + (n - 3) / 4 by omega,
          show n % 4 + 1 - 4 = (n - 3) % 4 by omega]
  · simp only [j17, ↓reduceIte, show n / 4 < 273 by omega, show ¬ n < 3 by omega,
      show ¬ n < 68 by omega, dbyte]
    rw [show n / 4 - 17 = (n - 68) / 4 by omega, show n % 4 = (n - 68) % 4 by omega]

/-- Byte `n` of the stream read through its words. -/
def yb (w : Nat → BitVec 64) (cb b n : Nat) : UInt8 := byteOf (lo32 (w (yW cb b (n / 4)))) (n % 4)

theorem sb_top {w : Nat → BitVec 64} {cb B b : Nat} (hy : ∀ r ∈ tailRows cb B b, r.Sat w) (k : Nat)
    (hk : k < 11) : top (w (b + 358 + k)) = (w (b + 357)).toNat.testBit k := by
  have e := (eqLin_sat_iff w _ _).1 (hy (SlabAndRow.eqLin (W (b + 358 + k))
    (SlabLin.shift (b + 357) (.sll (UInt8.ofNat (63 - k))))) (by
      simp only [tailRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inl (.inl (.inr ⟨k, hk, rfl⟩)))))
  rw [eval_word, eval_shift, eval_sll _ _ (by rw [PanZk.Passkey.Sha256Slab.u8_toNat _ (by omega)]; omega),
    PanZk.Passkey.Sha256Slab.u8_toNat _ (by omega)] at e
  rw [top, e, BitVec.getLsbD_shiftLeft, BitVec.testBit_toNat]
  simp [show ¬ 63 < 63 - k by omega, show 63 - (63 - k) = k by omega]

/-- The tail words the rows write hold the stream from byte `Lc + 3`. -/
theorem tail_words {w : Nat → BitVec 64} {cb B b : Nat} (hy : ∀ r ∈ tailRows cb B b, r.Sat w)
    (hS : (w (b + 357)).toNat < 2048) :
    ∀ i, i < 17 → ∀ t, t < 4 → byteOf (lo32 (w (b + 15212 + i))) t = yb w cb b ((w (b + 357)).toNat + 4 * i + t) := by
  let S := (w (b + 357)).toNat
  let q := S / 4
  have fin : ∀ j, j < 19 → w (finW cb b j) = w (yW cb b (q + j)) := by
    intro j hj
    have := barrel_sound w (sbw b) (fun j => w (yW cb b j)) q 9 (yW cb b) (b + 14512) 0
      (fun k hk => by
        rw [show sbw b k = b + 358 + (k + 2) from rfl, sb_top hy _ (by omega)]
        show S.testBit (k + 2) = (S / 2 ^ 2).testBit k
        rw [Nat.testBit_div_two_pow])
      (fun j _ => by simp)
      (fun r hr => hy r (by simp only [tailRows, List.mem_append]; exact .inl (.inl (.inr hr)))) j hj
    rw [finW, this]
    simp only [Nat.zero_add, show q % 2 ^ 9 = q by omega]
  have b1 := sb_top hy 1 (by decide)
  have b0 := sb_top hy 0 (by decide)
  have t1 := Nat.toNat_testBit S 1
  have t0 := Nat.toNat_testBit S 0
  have yq : ∀ n j t, n = 4 * j + t → t < 4 → yb w cb b n = byteOf (lo32 (w (yW cb b j))) t := by
    intro n j t e ht; subst e; simp only [yb]; congr 4 <;> omega
  have cw : ∀ i, i < 18 → ∀ t, t < 4 → byteOf (lo32 (w (b + 15194 + i))) t =
      yb w cb b (4 * (q + i) + 2 * (S / 2 ^ 1 % 2) + t) := by
    intro i hi t ht
    have r := selRow_sound (hy _ (by
      simp only [tailRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inr ⟨i, hi, rfl⟩))) (msk_mask w (b + 359))
    rw [r, show b + 359 = b + 358 + 1 from rfl, b1]
    cases e1 : S.testBit 1
    · rw [e1] at t1
      simp only [Bool.false_eq_true, ↓reduceIte, fin i (by omega)]
      rw [yq _ (q + i) t (by simp at t1; omega) ht]
    · rw [e1] at t1
      simp only [↓reduceIte]
      rw [shift_byte w _ _ 2 _ (by decide) ht]
      split
      · rw [fin i (by omega), yq _ (q + i) (t + 2) (by simp at t1; omega) (by omega)]
      · rw [fin (i + 1) (by omega), yq _ (q + (i + 1)) (t + 2 - 4) (by simp at t1; omega) (by omega)]
  intro i hi t ht
  have r := selRow_sound (hy _ (by
    simp only [tailRows, List.mem_append, List.mem_map, List.mem_range]
    exact .inr ⟨i, hi, rfl⟩)) (msk_mask w (b + 358))
  rw [r, show b + 358 = b + 358 + 0 from rfl, b0]
  cases e0 : S.testBit 0
  · rw [e0] at t0
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cw i (by omega) t ht]
    congr 1; simp at t0; omega
  · rw [e0] at t0
    simp only [↓reduceIte]
    rw [shift_byte w _ _ 1 _ (by decide) ht]
    split
    · rw [cw i (by omega) _ (by omega)]; congr 1; simp at t0; omega
    · rw [show b + 15195 + i = b + 15194 + (i + 1) by omega, cw (i + 1) (by omega) _ (by omega)]
      congr 1; simp at t0; omega

theorem lastN_get {α : Type} (k : Nat) (l : List α) (p : Nat) :
    (lastN k l)[p]? = l[l.length - k + p]? := by
  simp [lastN, List.getElem?_drop]

/-- **The last 65 bytes.** The tail words the rows write hold `lastN 65 (tail ++ chunk)`. -/
theorem tail_bytes {w : Nat → BitVec 64} {cb B b : Nat} (F : LenFacts w b)
    (hy : ∀ r ∈ tailRows cb B b, r.Sat w) :
    (leF (view w (b + 15212)) 0 17).take 65 =
      lastN 65 ((leF (view w B) tailAt 17).take 65 ++ chunkBytes w b) := by
  have pos := F.pos; have le := F.le
  have hS : (w (b + 357)).toNat = (w (lcW b)).toNat + 3 := by
    have e := (eqLin_sat_iff w _ _).1 (hy (SlabAndRow.eqLin (W (b + 357))
      (sumLin (W (lcW b)) (SlabLin.const 3#64) (b + 356))) (by simp [tailRows]))
    rw [eval_word] at e
    rw [e, add_toNat (hy (addRow (W (lcW b)) (SlabLin.const 3#64) (b + 356)) (by simp [tailRows]))
      (by rw [eval_word, eval_const]; have : (3#64).toNat = 3 := rfl; omega), eval_word, eval_const]
    rfl
  have tw := tail_words hy (by omega)
  have hc := imageOf_length' w b
  apply List.ext_getElem?
  intro p
  by_cases hp : p < 65
  · rw [lastN_get 65 _ p]
    have l1 : ((leF (view w B) tailAt 17).take 65 ++ chunkBytes w b).length = 65 + (w (lcW b)).toNat := by
      simp [leF_length, hc]
    rw [l1, show 65 + (w (lcW b)).toNat - 65 + p = (w (lcW b)).toNat + p by omega]
    rw [List.getElem?_take, if_pos hp, List.getElem?_eq_getElem (by rw [leF_length]; omega), leF_getElem]
    have byt := tw (p / 4) (by omega) (p % 4) (by omega)
    simp only [view, Nat.zero_add] at byt ⊢
    rw [byt, show (w (b + 357)).toNat + 4 * (p / 4) + p % 4 = (w (lcW b)).toNat + 3 + p by omega]
    have sb := stream_byte hy ((w (lcW b)).toNat + 3 + p) (by omega)
    simp only [yb]
    rw [sb]
    by_cases lo : (w (lcW b)).toNat + p < 65
    · rw [List.getElem?_append_left (by simp [leF_length]; omega), List.getElem?_take, if_pos lo,
        List.getElem?_eq_getElem (by rw [leF_length]; omega), leF_getElem]
      simp only [ys, show ¬ (w (lcW b)).toNat + 3 + p < 3 by omega, show (w (lcW b)).toNat + 3 + p < 68 by omega,
        ↓reduceIte, view, Option.some.injEq]
      rw [show (w (lcW b)).toNat + 3 + p - 3 = (w (lcW b)).toNat + p by omega, Nat.add_assoc]
    · rw [List.getElem?_append_right (by simp [leF_length]; omega)]
      simp only [List.length_take, leF_length, show min 65 (4 * 17) = 65 by decide]
      rw [List.getElem?_eq_getElem (by rw [hc]; omega)]
      simp only [ys, show ¬ (w (lcW b)).toNat + 3 + p < 3 by omega, show ¬ (w (lcW b)).toNat + 3 + p < 68 by omega,
        ↓reduceIte, Option.some.injEq, chunkBytes, imageOf, List.getElem_map, List.getElem_range, dbyte,
        byteOf, u_eq_lo32]
      rw [show (w (lcW b)).toNat + 3 + p - 68 = (w (lcW b)).toNat + p - 65 by omega]
      simp [dataW, Nat.add_assoc]
  · simp [List.getElem?_take, hp, lastN]
    omega

/-! ## The rows of the part -/

def absorbChecks (B b : Nat) : List SlabAndRow :=
  [⟨msk b, msk (b + 1), SlabLin.zero⟩,
   gzRow (eitherLin b) (bit0 (B + tagAt)),
   gzRow (eitherLin b) (bit1 (B + activeAt)),
   gzRow (eitherLin b) (bit0 (B + rootSetAt)),
   hiRow (W (B + chunksAt)) 32 (b + 317),
   gzRow (eitherLin b) (W (b + 317)),
   hiRow (W (B + lenAt)) 32 (b + 318),
   gzRow (eitherLin b) (W (b + 318)),
   gzRow (msk b) (bit0 (B + endedAt)),
   hiRow (W (B + depthAt)) 4 (b + 319),
   gzRow (msk b) (W (b + 319)),
   gzRow (msk (b + 1)) (W (B + chunksAt)),
   addRow (W (B + chunksAt)) (SlabLin.const 1#64) (b + 314),
   addRow (W (B + lenAt)) (W (lcW b)) (b + 315),
   addRow (W (B + depthAt)) (SlabLin.const 1#64) (b + 316),
   nzRow (W (B + chunksAt)) (b + 320),
   selRow (msk (b + 320)).not (W (dataW b 0)) (B + headAt) (b + 321),
   selRow (msk (b + 320)).not (W (dataW b 1)) (B + headAt + 1) (b + 322)] ++
  (List.range 16).map (fun j => nzRow ((W (B + depthAt)).xor (SlabLin.const (BitVec.ofNat 64 j))) (b + 323 + j)) ++
  (List.range 16).map (fun j => ⟨msk b, (msk (b + 323 + j)).not, W (b + 339 + j)⟩)

def absorbMask (b : Nat) : Reg → Nat → SlabLin
  | .chunks, _ | .len, _ | .ended, _ | .head, _ | .tail, _ => eitherLin b
  | .depth, _ => msk b
  | .stack, i => if slotOf i < 16 then W (b + 339 + slotOf i) else SlabLin.zero
  | .rootSet, _ | .root, _ => msk (b + 1)
  | _, _ => SlabLin.zero

def rootNw (b k : Nat) : SlabLin :=
  if k < 8 then nodeCv b k else if k < 24 then nodeBlock b (k - 8) else if k = 24 then SlabLin.zero
  else if k = 25 then W (llW b) else W (nfW b)

def absorbNw (B b : Nat) : Reg → Nat → SlabLin
  | .chunks, _ => sumLin (W (B + chunksAt)) (SlabLin.const 1#64) (b + 314)
  | .len, _ => sumLin (W (B + lenAt)) (W (lcW b)) (b + 315)
  | .ended, _ => (SlabLin.shift (lcW b) (.srl 10)).xor (SlabLin.const 1#64)
  | .head, i => W (b + 321 + (i - headAt))
  | .tail, i => W (b + 15212 + (i - tailAt))
  | .depth, _ => sumLin (W (B + depthAt)) (SlabLin.const 1#64) (b + 316)
  | .stack, i => if (i - stackAt) % 9 < 8 then chainLin b ((i - stackAt) % 9) else SlabLin.const 1#64
  | .rootSet, _ => SlabLin.const 1#64
  | .root, i => rootNw b (i - rootAt)
  | _, _ => SlabLin.zero

/-- Words from `b` (`FoldChunk` and this module): flags, data, length and slots, the data mask,
the node products, the barrel and the tail words; the last is `b + 15228`. -/
def absorbWords : Nat := 15229

def absorbRows (cb B B' b : Nat) : List SlabAndRow :=
  lenRows cb B b ++ slotRows cb B b ++ maskRows b ++ nodeRows cb b ++ absorbChecks B b ++ tailRows cb B b ++
    stageRows (absorbMask b) (absorbNw B b) B B'

/-! ## Bytes of the chunk and the first 8 bytes -/

theorem dbyte_zero {w : Nat → BitVec 64} {b : Nat} (F : LenFacts w b) (p : Nat) (h1 : (w (lcW b)).toNat ≤ p)
    (h2 : p < 1024) : dbyte w b p = 0 := by
  unfold dbyte
  by_cases z : (w (lcW b)).toNat ≤ 4 * (p / 4)
  · rw [F.zero _ (by omega) z]
    apply UInt8.toNat_inj.1
    simp [byteOf_toNat, lo32]
  · have lt := F.part (p / 4) (by omega) (by omega) (by omega)
    apply UInt8.toNat_inj.1
    rw [byteOf_toNat]
    have : 256 ^ ((w (lcW b)).toNat - 4 * (p / 4)) ≤ 256 ^ (p % 4) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]
    rfl

theorem chunk_get {w : Nat → BitVec 64} {b p : Nat} (hp : p < (chunkBytes w b).length) :
    (chunkBytes w b)[p] = dbyte w b p := by
  simp [chunkBytes, imageOf, dbyte, byteOf, u_eq_lo32, dataW, Nat.add_assoc]

theorem head8 {w : Nat → BitVec 64} {b : Nat} (F : LenFacts w b) :
    ((chunkBytes w b ++ zeros 8).take 8) = leF (view w (dataW b 0)) 0 2 := by
  apply List.ext_getElem (by simp [leF_length, zeros])
  intro p h1 h2
  have p8 : p < 8 := by simpa [leF_length] using h2
  rw [List.getElem_take, leF_getElem]
  have e : byteOf (lo32 (view w (dataW b 0) (0 + p / 4))) (p % 4) = dbyte w b p := by
    simp [view, dbyte, dataW, Nat.add_assoc]
  rw [e]
  by_cases lo : p < (chunkBytes w b).length
  · rw [List.getElem_append_left lo, chunk_get]
  · rw [List.getElem_append_right (by omega)]
    simp only [zeros, List.getElem_replicate]
    exact (dbyte_zero F p (by rw [imageOf_length'] at lo; omega) (by omega)).symm

/-! ## The image registers under either flag -/

structure AbsorbFacts (w : Nat → BitVec 64) (B b : Nat) : Prop where
  banks : (w (B + tagAt)).getLsbD 0 = false
  active : (w (B + activeAt)).getLsbD 0 = true
  noRoot : (w (B + rootSetAt)).getLsbD 0 = false
  chunks : ((sumLin (W (B + chunksAt)) (SlabLin.const 1#64) (b + 314)).eval w).toNat = (w (B + chunksAt)).toNat + 1
  len : ((sumLin (W (B + lenAt)) (W (lcW b)) (b + 315)).eval w).toNat = (w (B + lenAt)).toNat + (chunkBytes w b).length
  ended : (((SlabLin.shift (lcW b) (.srl 10)).xor (SlabLin.const 1#64)).eval w).getLsbD 0 =
    decide ((chunkBytes w b).length < 1024)
  head : leF (view w (b + 321)) 0 2 = if (w (B + chunksAt)).toNat = 0 then (chunkBytes w b ++ zeros 8).take 8
    else leF (view w B) headAt 2

theorem absorb_facts {w : Nat → BitVec 64} {B b : Nat} (F : LenFacts w b) (hc : ∀ r ∈ absorbChecks B b, r.Sat w)
    (hE : Mask ((eitherLin b).eval w) true) : AbsorbFacts w B b := by
  have g : ∀ L, gzRow (eitherLin b) L ∈ absorbChecks B b → L.eval w = 0#64 :=
    fun L hL => gzRow_sound (hc _ hL) hE
  have hcl := imageOf_length' w b
  have one : (1#64).toNat = 1 := rfl
  have cl := hiRow_sound (hc (hiRow (W (B + chunksAt)) 32 (b + 317)) (by simp [absorbChecks]))
    (by have := g (W (b + 317)) (by simp [absorbChecks]); rwa [eval_word] at this)
  have ll := hiRow_sound (hc (hiRow (W (B + lenAt)) 32 (b + 318)) (by simp [absorbChecks]))
    (by have := g (W (b + 318)) (by simp [absorbChecks]); rwa [eval_word] at this)
  rw [eval_word] at cl ll
  have pos := F.pos; have le := F.le
  refine ⟨bit0_zero (g (bit0 (B + tagAt)) (by simp [absorbChecks])),
    bit1_one (g (bit1 (B + activeAt)) (by simp [absorbChecks])),
    bit0_zero (g (bit0 (B + rootSetAt)) (by simp [absorbChecks])), ?_, ?_, ?_, ?_⟩
  · rw [add_toNat (hc (addRow (W (B + chunksAt)) (SlabLin.const 1#64) (b + 314)) (by simp [absorbChecks]))
      (by rw [eval_word, eval_const, one]; omega), eval_word, eval_const, one]
  · rw [add_toNat (hc (addRow (W (B + lenAt)) (W (lcW b)) (b + 315)) (by simp [absorbChecks]))
      (by rw [eval_word, eval_word]; omega), eval_word, eval_word, hcl]
  · rw [eval_xor, eval_shift, eval_srl _ _ (by decide), eval_const, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      hcl, ← BitVec.testBit_toNat]
    simp only [show (10 : UInt8).toNat = 10 from rfl, Nat.add_zero]
    have := Nat.toNat_testBit (w (lcW b)).toNat 10
    have o1 : (1#64).getLsbD 0 = true := by decide
    rw [o1]
    cases e : (w (lcW b)).toNat.testBit 10
    · rw [e] at this
      simp only [Bool.toNat_false] at this
      simp only [Bool.false_xor]; exact (decide_eq_true (by omega)).symm
    · rw [e] at this
      simp only [Bool.toNat_true] at this
      simp only [Bool.true_xor, Bool.not_true]; exact (decide_eq_false (by omega)).symm
  · have nz := nzRow_sound (hc (nzRow (W (B + chunksAt)) (b + 320)) (by simp [absorbChecks]))
    rw [eval_word] at nz
    have s0 := selRow_sound (hc (selRow (msk (b + 320)).not (W (dataW b 0)) (B + headAt) (b + 321))
      (by simp [absorbChecks])) (msk_mask w (b + 320)).not_lin
    have s1 := selRow_sound (hc (selRow (msk (b + 320)).not (W (dataW b 1)) (B + headAt + 1) (b + 322))
      (by simp [absorbChecks])) (msk_mask w (b + 320)).not_lin
    rw [eval_word, nz] at s0 s1
    by_cases z : (w (B + chunksAt)).toNat = 0
    · simp only [z, ↓reduceIte]
      rw [head8 F]
      have z' : w (B + chunksAt) = 0#64 := toNat_eq_zero.1 z
      simp only [z', ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte] at s0 s1
      exact leF_shift fun j hj => by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simpa [view] using s0
        · simpa [view, dataW] using s1
    · simp only [z, ↓reduceIte]
      have z' : w (B + chunksAt) ≠ 0#64 := fun e => z (toNat_eq_zero.2 e)
      simp only [z', ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at s0 s1
      exact leF_shift fun j hj => by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simpa [view] using s0
        · simpa [view, Nat.add_assoc] using s1

/-! ## The part -/

def absorbM (fp fr : Bool) (d : Nat) : Reg → Nat → Bool
  | .chunks, _ | .len, _ | .ended, _ | .head, _ | .tail, _ => fp || fr
  | .depth, _ => fp
  | .stack, i => decide (slotOf i < 16) && (fp && decide (d = slotOf i))
  | .rootSet, _ | .root, _ => fr
  | _, _ => false

theorem absorb_acts {w : Nat → BitVec 64} {cb B B' b : Nat} (k : Consts w cb)
    (h : ∀ r ∈ absorbRows cb B B' b, r.Sat w) : Acts (decF (view w B)) (decF (view w B')) := by
  simp only [absorbRows, List.mem_append] at h
  have hl : ∀ r ∈ lenRows cb B b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inl (.inl hr))))))
  have hs : ∀ r ∈ slotRows cb B b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inl (.inr hr))))))
  have hm : ∀ r ∈ maskRows b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inr hr)))))
  have hn : ∀ r ∈ nodeRows cb b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inr hr))))
  have hc : ∀ r ∈ absorbChecks B b, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have hy : ∀ r ∈ tailRows cb B b, r.Sat w := fun r hr => h r (.inl (.inr hr))
  have hst : ∀ r ∈ stageRows (absorbMask b) (absorbNw B b) B B', r.Sat w := fun r hr => h r (.inr hr)
  have F := len_facts hl hm
  have S := slot_facts k hl
  have NM := node_mux F S hn
  have excl : (top (w b) && top (w (b + 1))) = false :=
    Mask.of_zero ((msk_mask w b).and (msk_mask w (b + 1))) (by
      have := andRow_eq (hc ⟨msk b, msk (b + 1), SlabLin.zero⟩ (by simp [absorbChecks]))
      rw [eval_zero] at this; exact this.symm)
  have hE : Mask ((eitherLin b).eval w) (top (w b) || top (w (b + 1))) := by
    rw [eitherLin, eval_xor]; exact (msk_mask w b).xor (msk_mask w (b + 1)) (by rw [excl]; rfl)
  have dm : ∀ j, j < 16 → Mask ((msk (b + 323 + j)).not.eval w) (decide ((w (B + depthAt)).toNat = j)) := by
    intro j hj
    have := eqTest_mask (by omega) (hc (nzRow ((W (B + depthAt)).xor (SlabLin.const (BitVec.ofNat 64 j)))
      (b + 323 + j)) (by
        simp only [absorbChecks, List.mem_append, List.mem_map, List.mem_range]
        exact .inl (.inr ⟨j, hj, rfl⟩)))
    rwa [eval_word] at this
  have spj : ∀ j, j < 16 → Mask (w (b + 339 + j)) (top (w b) && decide ((w (B + depthAt)).toNat = j)) := by
    intro j hj
    have e := andRow_eq (hc ⟨msk b, (msk (b + 323 + j)).not, W (b + 339 + j)⟩ (by
      simp only [absorbChecks, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j, hj, rfl⟩))
    rw [eval_word] at e; rw [e]; exact (msk_mask w b).and (dm j hj)
  have hM : ∀ i, i < stateWords → Mask ((absorbMask b (reg i) i).eval w)
      (absorbM (top (w b)) (top (w (b + 1))) (w (B + depthAt)).toNat (reg i) i) := by
    intro i _
    generalize reg i = r
    cases r <;> simp only [absorbMask, absorbM]
    all_goals first | exact mask_zero w | exact hE | exact msk_mask w b | exact msk_mask w (b + 1) | skip
    split
    · rename_i hs'
      rw [eval_word]
      simp only [hs', decide_true, Bool.true_and]
      have := spj _ hs'
      simp only [eq_comm (a := (w (B + depthAt)).toNat)] at this ⊢
      exact this
    · rename_i hs'
      simp only [hs', decide_false, Bool.false_and]
      exact mask_zero w
  rw [stage_sound hst _ hM]
  have hcl := imageOf_length' w b
  have tail : (leF (fun i => (W (b + 15212 + (i - tailAt))).eval w) tailAt 17).take 65 =
      lastN 65 ((decF (view w B)).tail ++ chunkBytes w b) := by
    rw [leF_shift (g := view w (b + 15212)) (i := 0) fun j _ => by simp [view, eval_word]]
    exact tail_bytes F hy
  cases efp : top (w b) <;> cases efr : top (w (b + 1))
  · -- neither flag
    have e : (fun r i => bif absorbM false false (w (B + depthAt)).toNat r i then (absorbNw B b r i).eval w
        else view w B i) = fun _ => view w B := by
      funext r i; cases r <;> simp [absorbM]
    rw [e]; exact Acts.refl _
  · -- the root
    have A := absorb_facts F hc (by rw [efp, efr] at hE; exact hE)
    have c0 : (w (B + chunksAt)).toNat = 0 := by
      rw [toNat_eq_zero]
      have := gzRow_sound (hc (gzRow (msk (b + 1)) (W (B + chunksAt))) (by simp [absorbChecks]))
        (efr ▸ msk_mask w (b + 1))
      rwa [eval_word] at this
    have node : chunkOutput (chunkBytes w b) 0 =
        outF (fun i => (rootNw b (i - rootAt)).eval w) rootAt := by
      rw [← c0, chunk_output k F S hs]
      have q16 : lastB w b < 16 := by have := F.lm1; have := F.le; have := F.pos; unfold lastB; omega
      simp only [outF, Output.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply Vector.ext; intro i hi
        simp only [cvv, w8F, Vector.getElem_ofFn, rootNw, show rootAt + i - rootAt = i by omega, hi, ↓reduceIte,
          NM.1 i hi]
      · apply Vector.ext; intro i hi
        simp only [w16F, Vector.getElem_ofFn, rootNw, show rootAt + 8 + i - rootAt = 8 + i by omega,
          show ¬ 8 + i < 8 by omega, show 8 + i < 24 by omega, ↓reduceIte, show 8 + i - 8 = i by omega,
          NM.2.1 i hi]
        exact (block_words F _ q16 ⟨i, hi⟩).symm
      · simp [rootNw, eval_zero, c0]
      · simp [rootNw, eval_word]
      · simp [rootNw, eval_word, S.nf]
    have target : (decR fun r i => bif absorbM false true (w (B + depthAt)).toNat r i then
        (absorbNw B b r i).eval w else view w B i) =
        { (decF (view w B)).absorb (chunkBytes w b) with root := some (chunkOutput (chunkBytes w b) 0) } := by
      simp only [decR, decF, St.absorb, St.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
        ?_, tail⟩
      · simp only [absorbM, Bool.false_or, Bool.cond_true, absorbNw]; rw [A.chunks]; rfl
      · simp only [absorbM, Bool.false_or, Bool.cond_true, absorbNw]; rw [A.len]; rfl
      · simp only [absorbM, Bool.false_or, Bool.cond_true, absorbNw]; rw [A.ended]
      · simp only [absorbM, Bool.false_and, Bool.and_false, Bool.cond_false]
      · simp only [absorbM, Bool.cond_true, absorbNw, eval_const, show (1#64).getLsbD 0 = true by decide,
          ↓reduceIte, node]
      · simp only [absorbM, Bool.false_or, Bool.cond_true, absorbNw]
        rw [leF_shift (g := view w (b + 321)) (i := 0) fun j _ => by simp [view, eval_word], A.head]
        rfl
    rw [target]
    apply Acts.one
    exact Act.chunkRoot (decF (view w B)) (chunkBytes w b) A.banks A.active
      (by simp only [decF, decR, view, A.noRoot, Bool.false_eq_true, ↓reduceIte]) c0
      (by rw [hcl]; exact F.pos) (by rw [hcl]; exact F.le)
  · -- a push
    have A := absorb_facts F hc (by rw [efp, efr] at hE; exact hE)
    have gp : ∀ L, gzRow (msk b) L ∈ absorbChecks B b → L.eval w = 0#64 :=
      fun L hL => gzRow_sound (hc _ hL) (efp ▸ msk_mask w b)
    have notEnded := bit0_zero (gp (bit0 (B + endedAt)) (by simp [absorbChecks]))
    have d16 := hiRow_sound (hc (hiRow (W (B + depthAt)) 4 (b + 319)) (by simp [absorbChecks]))
      (by have := gp (W (b + 319)) (by simp [absorbChecks]); rwa [eval_word] at this)
    rw [eval_word] at d16
    have dd := add_toNat (hc (addRow (W (B + depthAt)) (SlabLin.const 1#64) (b + 316)) (by simp [absorbChecks]))
      (by rw [eval_word, eval_const]; have : (1#64).toNat = 1 := rfl; omega)
    rw [eval_word, eval_const, show (1#64).toNat = 1 from rfl] at dd
    generalize hd : (w (B + depthAt)).toNat = d at *
    let G := fun i => bif absorbM true false d .stack i then (absorbNw B b .stack i).eval w else view w B i
    have newStack : (List.range (min (bif absorbM true false d .depth depthAt then
          (absorbNw B b .depth depthAt).eval w else view w B depthAt).toNat depthMax)).map (entF G) =
        (List.range (min d depthMax)).map (entF (view w B)) ++
          [⟨(chunkOutput (chunkBytes w b) (w (B + chunksAt)).toNat).chain, 1⟩] := by
      simp only [absorbM, Bool.cond_true, absorbNw, dd]
      rw [show min (d + 1) depthMax = d + 1 by unfold depthMax; omega,
        show min d depthMax = d by unfold depthMax; omega, List.range_succ, List.map_append, List.map_singleton]
      have Aeq : (List.range d).map (entF G) = (List.range d).map (entF (view w B)) := by
        apply List.map_congr_left
        intro j hj
        have hj := List.mem_range.1 hj
        exact entF_congr fun k' hk => by
          simp only [G, absorbM, slotOf_at hk, show decide (d = j) = false by simp; omega, Bool.and_false,
            Bool.cond_false]
      rw [Aeq]
      apply congrArg (List.map (entF (view w B)) (List.range d) ++ ·)
      apply congrArg (· :: [])
      show (⟨w8F G (stackAt + 9 * d), (G (stackAt + 9 * d + 8)).toNat⟩ : Entry) = _
      refine Entry.mk.injEq _ _ _ _ ▸ ⟨?_, ?_⟩
      · apply Vector.ext; intro i hi
        simp only [w8F, Vector.getElem_ofFn, G, absorbM, slotOf_at (show i < 9 by omega),
          show d < 16 from d16, decide_true, Bool.true_and, Bool.cond_true, absorbNw,
          kOf_at (show i < 9 by omega), hi, ↓reduceIte, NM.2.2 i hi]
        exact (chunk_chain k F S hs ⟨i, hi⟩).symm
      · simp only [G, absorbM, slotOf_at (show 8 < 9 by omega), show d < 16 from d16, decide_true,
          Bool.true_and, Bool.cond_true, absorbNw, kOf_at (show 8 < 9 by omega), Nat.lt_irrefl,
          ↓reduceIte, eval_const]
        rfl
    have target : (decR fun r i => bif absorbM true false d r i then (absorbNw B b r i).eval w else view w B i) =
        { (decF (view w B)).absorb (chunkBytes w b) with
          stack := (decF (view w B)).stack ++
            [⟨(chunkOutput (chunkBytes w b) (decF (view w B)).chunks).chain, 1⟩] } := by
      simp only [decR, decF, St.absorb, St.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl,
        ?_, tail⟩
      · simp only [absorbM, Bool.true_or, Bool.cond_true, absorbNw]; rw [A.chunks]; rfl
      · simp only [absorbM, Bool.true_or, Bool.cond_true, absorbNw]; rw [A.len]; rfl
      · simp only [absorbM, Bool.true_or, Bool.cond_true, absorbNw]; rw [A.ended]
      · simp only [view, hd] at newStack ⊢
        exact newStack
      · simp only [absorbM, Bool.true_or, Bool.cond_true, absorbNw]
        rw [leF_shift (g := view w (b + 321)) (i := 0) fun j _ => by simp [view, eval_word], A.head]
        rfl
    rw [target]
    apply Acts.one
    exact Act.chunkPush (decF (view w B)) (chunkBytes w b) A.banks A.active
      (by simp only [decF, decR, view, A.noRoot, Bool.false_eq_true, ↓reduceIte]) notEnded
      (by rw [hcl]; exact F.pos) (by rw [hcl]; exact F.le)
  · rw [efp, efr] at excl; exact absurd excl (by decide)

end PanZk.Solana.FoldStep
