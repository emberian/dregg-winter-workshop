import SolanaLift.Rows
import PanZk.Solana.LatticeSlab

/-!
# An account image as the message words of the lattice hash

The lattice-term rows of `PanZk.Solana.LatticeSlab` read an image of `len`
bytes as 32-bit little-endian message words, word `j` holding bytes `4j` to
`4j + 3` (`imageOf`). A Transfer step holds each token account as 31 64-bit
words (`SolanaLift.Transfer.imageAccount`), and in the 238-byte image the
owner starts at byte 174, which is not a multiple of four. `packRows` builds
the 61 message words from the 31 image words with linear rows (shifts and
XORs only), and `pack_image` proves that the bytes they hold are
`PanZk.Solana.image` of the decoded account.
-/

namespace SolanaLift.Transfer
open PanZk.Zkvm.WordCompile PanZk.Solana

set_option autoImplicit false

/-- Byte `k` of a word. -/
def byteOf (x : Word) (k : Nat) : UInt8 := UInt8.ofNat (x.toNat / 256 ^ k % 256)

theorem byteOf_congr {x y : Word} {k k' : Nat}
    (h : ∀ b, b < 8 → x.getLsbD (8 * k + b) = y.getLsbD (8 * k' + b)) : byteOf x k = byteOf y k' := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have small : ∀ (z : Word) (q : Nat), (UInt8.ofNat (z.toNat / 256 ^ q % 256)).toBitVec.toNat =
      z.toNat / 256 ^ q % 256 := fun z q => by
    show (UInt8.ofNat _).toNat = _
    rw [UInt8.toNat_ofNat', Nat.mod_mod]
  simp only [byteOf, BitVec.getLsbD, small]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  simp only [hb, decide_true, Bool.true_and]
  have := h b hb
  simp only [BitVec.getLsbD] at this
  rw [show b + 8 * k = 8 * k + b by omega, show b + 8 * k' = 8 * k' + b by omega]
  exact this

/-! ## The message words -/

private def wd (i : Nat) : WordLin := WordLin.word i
private def sh (i : Nat) (op : ShiftOp) : WordLin := WordLin.shift i op

/-- Message word `j` of the image held at words `o ..< o + 31` (`j = 60` is the
    free word the lattice rows mask down to the last two bytes). -/
def msgLin (o j : Nat) : WordLin :=
  if j < 42 then
    let k := j / 2
    if j % 2 = 0 then wd (o + k) else sh (o + k) (.srl 32)
  else if j = 42 then wd (o + 21)
  else if j = 43 then ((sh (o + 21) (.srl 32)).xor (sh (o + 22) (.sll 8))).xor (sh (o + 23) (.sll 16))
  else if j < 59 then
    let s := 4 * j - 174
    let t := o + 23 + s / 8
    if s % 8 = 2 then sh t (.srl 16) else (sh t (.srl 48)).xor (sh (t + 1) (.sll 16))
  else sh (o + 30) (.srl 48)

/-- The message words of the lattice rows at base `b` from the image at `o`. -/
def packRows (b o : Nat) : List WordAndRow :=
  ((List.range 59).map id ++ [60]).map fun j =>
    WordAndRow.eqLin (wd (LatticeSlab.imageBase b + j)) (msgLin o j)

/-- Image byte `p` of the account held at `o`, as a byte of one of its words. -/
def imgByte (w : Nat → Word) (o p : Nat) : UInt8 :=
  if p < 8 then byteOf (w o) p
  else if p < 173 then byteOf (w (o + 1 + (p - 8) / 8)) ((p - 8) % 8)
  else if p = 173 then byteOf (w (o + 22)) 0
  else byteOf (w (o + 23 + (p - 174) / 8)) ((p - 174) % 8)

/-! ## The decoded image is the byte stream -/

theorem leBytes_eq_map (k n : Nat) :
    leBytes k n = (List.range k).map fun i => UInt8.ofNat (n / 256 ^ i % 256) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [leBytes, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem leBytes_map (k : Nat) (x : Word) : leBytes k x.toNat = (List.range k).map (byteOf x) :=
  leBytes_eq_map k x.toNat

theorem wordsBytes_map (w : Nat → Word) (a n : Nat) :
    wordsBytes w a n = (List.range (8 * n)).map fun d => byteOf (w (a + d / 8)) (d % 8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordsBytes, List.range_succ, List.flatMap_append, ← wordsBytes, ih,
      show 8 * (n + 1) = 8 * n + 8 by omega, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wordBytes, leBytes_map,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro d hd
    have := List.mem_range.1 hd
    simp only [Function.comp]
    rw [show (8 * n + d) / 8 = n by omega, show (8 * n + d) % 8 = d by omega]

private theorem range_split (a b : Nat) (f : Nat → UInt8) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- **The image of a decoded account is its byte stream**, when the
    executable word is zero. -/
theorem image_stream (w : Nat → Word) (o : Nat) (exec : w (o + 22) = 0#64) :
    image (imageKey w o) (imageAccount w o) = (List.range 238).map (imgByte w o) := by
  let g : Nat → UInt8 := fun d => byteOf (w (o + 1 + d / 8)) (d % 8)
  have A : wordsBytes w (o + 1) 8 = (List.range 64).map g := wordsBytes_map w (o + 1) 8
  have B : wordBytes (w (o + 9)) = (List.range 8).map (fun i => g (64 + i)) := by
    rw [wordBytes, leBytes_map]
    apply List.map_congr_left; intro d hd; have := List.mem_range.1 hd
    show _ = byteOf _ _
    rw [show o + 1 + (64 + d) / 8 = o + 9 by omega, show (64 + d) % 8 = d by omega]
  have C : wordsBytes w (o + 10) 11 = (List.range 88).map (fun i => g (64 + (8 + i))) := by
    rw [wordsBytes_map]
    apply List.map_congr_left; intro d hd; have := List.mem_range.1 hd
    show _ = byteOf _ _
    rw [show o + 1 + (64 + (8 + d)) / 8 = o + 10 + d / 8 by omega, show (64 + (8 + d)) % 8 = d % 8 by omega]
  have D : leBytes 5 (w (o + 21)).toNat = (List.range 5).map (fun i => g (64 + (8 + (88 + i)))) := by
    rw [leBytes_map]
    apply List.map_congr_left; intro d hd; have := List.mem_range.1 hd
    show _ = byteOf _ _
    rw [show o + 1 + (64 + (8 + (88 + d))) / 8 = o + 21 by omega, show (64 + (8 + (88 + d))) % 8 = d by omega]
  have split165 : (List.range 165).map g = (List.range 64).map g ++
      ((List.range 8).map (fun i => g (64 + i)) ++ ((List.range 88).map (fun i => g (64 + (8 + i))) ++
        (List.range 5).map (fun i => g (64 + (8 + (88 + i)))))) := by
    rw [show (165 : Nat) = 64 + (8 + (88 + 5)) from rfl, range_split, range_split, range_split]
  have data : imageData w o = (List.range 165).map g := by
    rw [imageData, A, B, C, D, split165]
    simp only [List.append_assoc]
  let h := imgByte w o
  have L : leBytes 8 (w o).toNat = (List.range 8).map h := by
    rw [leBytes_map]
    apply List.map_congr_left; intro p hp; have := List.mem_range.1 hp
    show _ = imgByte w o p
    rw [imgByte, ite_eq_left this]
  have Dt : (List.range 165).map g = (List.range 165).map (fun i => h (8 + i)) := by
    apply List.map_congr_left; intro d hd; have := List.mem_range.1 hd
    show _ = imgByte w o (8 + d)
    rw [imgByte, ite_eq_right (by omega), ite_eq_left (by omega), show 8 + d - 8 = d by omega]
  have F : flagByte (w (o + 22) != 0#64) = h (8 + 165) := by
    show _ = imgByte w o 173
    rw [imgByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, exec]
    rfl
  have O : wordsBytes w (o + 23) 4 = (List.range 32).map (fun i => h (8 + (165 + (1 + i)))) := by
    rw [wordsBytes_map]
    apply List.map_congr_left; intro d hd; have := List.mem_range.1 hd
    show _ = imgByte w o (8 + (165 + (1 + d)))
    rw [imgByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show o + 23 + (8 + (165 + (1 + d)) - 174) / 8 = o + 23 + d / 8 by omega,
      show (8 + (165 + (1 + d)) - 174) % 8 = d % 8 by omega]
  have K : wordsBytes w (o + 27) 4 = (List.range 32).map (fun i => h (8 + (165 + (1 + (32 + i))))) := by
    rw [wordsBytes_map]
    apply List.map_congr_left; intro d hd; have := List.mem_range.1 hd
    show _ = imgByte w o (8 + (165 + (1 + (32 + d))))
    rw [imgByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show o + 23 + (8 + (165 + (1 + (32 + d))) - 174) / 8 = o + 27 + d / 8 by omega,
      show (8 + (165 + (1 + (32 + d))) - 174) % 8 = d % 8 by omega]
  have split238 : (List.range 238).map h = (List.range 8).map h ++
      ((List.range 165).map (fun i => h (8 + i)) ++ ([h 173] ++
        ((List.range 32).map (fun i => h (8 + (165 + (1 + i)))) ++ (List.range 32).map (fun i => h (8 + (165 + (1 + (32 + i)))))))) := by
    rw [show (238 : Nat) = 8 + (165 + (1 + (32 + 32))) from rfl, range_split, range_split,
      range_split, range_split]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
  unfold image
  rw [show (imageAccount w o).data = imageData w o from rfl, data, Dt,
    show (imageAccount w o).lamports.toNat = (w o).toNat from rfl, L,
    show (imageAccount w o).executable = (w (o + 22) != 0#64) from rfl, F,
    show (imageAccount w o).owner = wordsBytes w (o + 23) 4 from rfl, O, imageKey, K, split238]
  simp only [List.append_assoc, List.cons_append]

/-! ## The message words hold the stream -/

theorem imageOf_bytes (w : Nat → Word) (ib len : Nat) :
    LatticeSlab.imageOf w ib len = (List.range len).map fun p => byteOf (w (ib + p / 4)) (p % 4) := by
  unfold LatticeSlab.imageOf
  apply List.map_congr_left
  intro p _
  unfold byteOf
  rw [LatticeSlab.u_toNat]
  congr 1
  have q : p % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with e | e | e | e <;>
    simp only [e, Nat.reducePow] <;> omega

theorem forall_lt_succ {P : Nat → Prop} {n : Nat} :
    (∀ m, m < n + 1 → P m) ↔ (∀ m, m < n → P m) ∧ P n := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · intro ⟨h, last⟩ m hm
    by_cases e : m = n
    · exact e ▸ last
    · exact h m (by omega)

theorem forall_lt_zero {P : Nat → Prop} : (∀ m, m < 0 → P m) ↔ True :=
  ⟨fun _ => trivial, fun _ m hm => absurd hm (Nat.not_lt_zero m)⟩

private theorem e_srl32 (v : Word) : (ShiftOp.srl 32).eval v = v >>> 32 := rfl
private theorem e_srl16 (v : Word) : (ShiftOp.srl 16).eval v = v >>> 16 := rfl
private theorem e_srl48 (v : Word) : (ShiftOp.srl 48).eval v = v >>> 48 := rfl
private theorem e_sll8 (v : Word) : (ShiftOp.sll 8).eval v = v <<< 8 := rfl
private theorem e_sll16 (v : Word) : (ShiftOp.sll 16).eval v = v <<< 16 := rfl

/-- The value of message word `j`, with the lattice rows' mask on word 59. -/
def msgVal (w : Nat → Word) (o j : Nat) : Word :=
  if j = 59 then (msgLin o 60).eval w &&& 0xffff#64 else (msgLin o j).eval w

-- A byte shifted into place from the same word.
private theorem byteOf_srl (x : Word) (s k k' : Nat) (hs : s + 8 * k = 8 * k') :
    byteOf (x >>> s) k = byteOf x k' := by
  apply byteOf_congr
  intro i _
  rw [BitVec.getLsbD_ushiftRight, ← Nat.add_assoc, hs]

-- Through byte 171 the message words are just the two halves of each input word.
private theorem msgVal_prefix (w : Nat → Word) (o p : Nat) (hp : p < 172) :
    byteOf (msgVal w o (p / 4)) (p % 4) = imgByte w o p := by
  have pos : imgByte w o p = byteOf (w (o + p / 8)) (p % 8) := by
    by_cases h : p < 8
    · rw [imgByte, ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_zero]
    rw [imgByte, ite_eq_right h, ite_eq_left (by omega),
      show o + 1 + (p - 8) / 8 = o + p / 8 by omega, show (p - 8) % 8 = p % 8 by omega]
  rw [pos, msgVal, ite_eq_right (by omega), msgLin]
  by_cases hj : p / 4 < 42
  · rw [ite_eq_left hj]
    by_cases h : p / 4 % 2 = 0
    · simp only [h, ↓reduceIte, wd, WordLin.eval_word, show p / 4 / 2 = p / 8 by omega,
        show p % 4 = p % 8 by omega]
    · simp only [h, ↓reduceIte, sh, WordLin.eval_shift, e_srl32, show p / 4 / 2 = p / 8 by omega]
      exact byteOf_srl _ _ _ _ (by omega)
  rw [ite_eq_right hj, ite_eq_left (by omega), wd, WordLin.eval_word,
    show p / 8 = 21 by omega, show p % 4 = p % 8 by omega]

-- A message word straddling two input words takes two bytes from each.
private theorem byteOf_join (x y : Word) (k : Nat) (hk : k < 4) :
    byteOf ((x >>> 48) ^^^ (y <<< 16)) k =
      if k < 2 then byteOf x (6 + k) else byteOf y (k - 2) := by
  split <;> apply byteOf_congr <;> intro i hi <;>
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      decide_eq_true (show 8 * k + i < 64 by omega), Bool.true_and]
  · rw [decide_eq_true (show 8 * k + i < 16 by omega), Bool.not_true, Bool.false_and,
      Bool.xor_false, show 48 + (8 * k + i) = 8 * (6 + k) + i by omega]
  · rw [decide_eq_false (show ¬ 8 * k + i < 16 by omega), Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge x _ (by omega), Bool.false_xor,
      show 8 * k + i - 16 = 8 * (k - 2) + i by omega]

-- The remaining full words of the owner and key alternate between a shift and a join.
private theorem msgVal_suffix (w : Nat → Word) (o p : Nat) (lo : 176 ≤ p) (hi : p < 236) :
    byteOf (msgVal w o (p / 4)) (p % 4) = imgByte w o p := by
  rw [imgByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    msgVal, ite_eq_right (by omega), msgLin, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h : (4 * (p / 4) - 174) % 8 = 2
  · simp only [h, ↓reduceIte, sh, WordLin.eval_shift, e_srl16]
    rw [show (4 * (p / 4) - 174) / 8 = (p - 174) / 8 by omega]
    exact byteOf_srl _ _ _ _ (by omega)
  · simp only [h, ↓reduceIte, sh, WordLin.eval_xor, WordLin.eval_shift, e_srl48, e_sll16]
    rw [byteOf_join _ _ _ (by omega)]
    split
    · rw [show (4 * (p / 4) - 174) / 8 = (p - 174) / 8 by omega,
        show 6 + p % 4 = (p - 174) % 8 by omega]
    · rw [show o + 23 + (4 * (p / 4) - 174) / 8 + 1 = o + 23 + (p - 174) / 8 by omega,
        show p % 4 - 2 = (p - 174) % 8 by omega]

/-- **The packed message words hold the image's bytes.** For every trace
    satisfying the packing rows and the lattice rows' mask row, the 238
    bytes the lattice rows read are the byte stream of the 31 image words at
    `o`, when the executable word is zero and the last data word holds only
    five bytes (both are rows of `imageRows`). -/
theorem pack_stream (w : Nat → Word) (b o : Nat) (hp : ∀ r ∈ packRows b o, r.Sat w)
    (hm : ∀ r ∈ LatticeSlab.maskRows (LatticeSlab.imageBase b) 238, r.Sat w)
    (exec : w (o + 22) = 0#64) (tail : w (o + 21) &&& 0xffffff0000000000#64 = 0#64) :
    LatticeSlab.imageOf w (LatticeSlab.imageBase b) 238 = (List.range 238).map (imgByte w o) := by
  rw [imageOf_bytes]
  have msg : ∀ j, (j < 59 ∨ j = 60) → w (LatticeSlab.imageBase b + j) = (msgLin o j).eval w := by
    intro j hj
    have := hp _ (List.mem_map.2 ⟨j, by
      rcases hj with hj | hj
      · exact List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
      · exact List.mem_append_right _ (by simp [hj]), rfl⟩)
    simpa only [wd, WordLin.eval_word] using (WordAndRow.sat_eqLin_iff _ _ _).1 this
  have mask : w (LatticeSlab.imageBase b + 59) = w (LatticeSlab.imageBase b + 60) &&& 0xffff#64 := by
    have h1 := hm
    simp [LatticeSlab.maskRows] at h1
    have e := PanZk.Passkey.Sha256Slab.andRow_eq h1
    simpa only [PanZk.Passkey.Sha256Slab.wd, Dsig.Compiler.SlabGadgets.eval_word,
      Dsig.Compiler.SlabGadgets.eval_const] using e
  have img : ∀ j, j < 61 → w (LatticeSlab.imageBase b + j) = msgVal w o j := by
    intro j hj
    unfold msgVal
    by_cases e : j = 59
    · subst e
      rw [ite_eq_left rfl, mask, msg 60 (.inr rfl)]
    · rw [ite_eq_right e]
      exact msg j (by omega)
  have tailBit : ∀ i, 40 ≤ i → (w (o + 21)).getLsbD i = false := by
    intro i hi
    by_cases big : i < 64
    · have := congrArg (fun z : Word => z.getLsbD i) tail
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      have m : (0xffffff0000000000#64).getLsbD i = true := by
        have : ∀ k, k < 24 → (0xffffff0000000000#64).getLsbD (40 + k) = true := by decide
        simpa [show 40 + (i - 40) = i by omega] using this (i - 40) (by omega)
      simpa [m] using this
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  have execBit : ∀ i, (w (o + 22)).getLsbD i = false := fun i => by rw [exec]; simp
  have tailEl : ∀ i (h : i < 64), 40 ≤ i → (w (o + 21))[i] = false := fun i h hi => by
    rw [← BitVec.getLsbD_eq_getElem]; exact tailBit i hi
  have execEl : ∀ i (h : i < 64), (w (o + 22))[i] = false := fun i h => by
    rw [← BitVec.getLsbD_eq_getElem]; exact execBit i
  have key : ∀ p, p < 238 → byteOf (msgVal w o (p / 4)) (p % 4) = imgByte w o p := by
    intro p h
    by_cases pre : p < 172
    · exact msgVal_prefix w o p pre
    by_cases mid : 176 ≤ p ∧ p < 236
    · exact msgVal_suffix w o p mid.1 mid.2
    -- Only the word crossing the executable flag and the final masked word are special.
    rcases (show p = 172 ∨ p = 173 ∨ p = 174 ∨ p = 175 ∨ p = 236 ∨ p = 237 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (config := {decide := true}) only [msgVal, msgLin, imgByte, Nat.reduceDiv, Nat.reduceMod,
        Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, sh, WordLin.eval_xor,
        WordLin.eval_shift, e_srl32, e_srl48, e_sll8, e_sll16,
        Nat.add_assoc]
    all_goals apply byteOf_congr
    all_goals simp only [forall_lt_succ, forall_lt_zero, true_and]
    repeat' apply And.intro
    all_goals simp (config := {decide := true}) [tailEl, execEl]
  apply List.map_congr_left
  intro p hp'
  rw [img (p / 4) (by have := List.mem_range.1 hp'; omega)]
  exact key p (List.mem_range.1 hp')

/-- **The lattice rows read the account's image.** -/
theorem pack_image (w : Nat → Word) (b o : Nat) (hp : ∀ r ∈ packRows b o, r.Sat w)
    (hm : ∀ r ∈ LatticeSlab.maskRows (LatticeSlab.imageBase b) 238, r.Sat w)
    (exec : w (o + 22) = 0#64) (tail : w (o + 21) &&& 0xffffff0000000000#64 = 0#64) :
    LatticeSlab.imageOf w (LatticeSlab.imageBase b) 238 = image (imageKey w o) (imageAccount w o) := by
  rw [pack_stream w b o hp hm exec tail, image_stream w o exec]

#assert_std_axioms image_stream pack_stream pack_image

end SolanaLift.Transfer
