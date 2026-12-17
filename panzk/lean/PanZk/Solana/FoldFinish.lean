import PanZk.Solana.FoldMerge

/-!
# The Step part that finishes an image: its lattice hash leaves or enters the accumulator

`finishRows` checks what `Fold.Finishable` asks of the image in progress (a single complete tree,
73 bytes to `maxImage`, positive lamports, an executable byte `0` or `1`, the change's address as
its last 32 bytes), compresses the root node 32 times with the `ROOT` flag and output counters
`0 .. 31` (the 2048-byte extended output), and adds the 1024 `u16` coordinates to the accumulator
(`Act.finishNew`) or subtracts them (`Act.finishOld`): `acc + (x ⊕ N) + N₀` with `N` all ones for
a subtraction. For a new image after an old one it also checks that the two root nodes differ: the
OR of their word differences (low halves) is not zero.

`finish_acts`: every satisfying trace performs one of the two actions or, with both flags clear,
leaves the state as it was.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3 PanZk.Solana.Fold
open PanZk.Passkey.Sha256Slab (addRow sumLin addRow_sum andRow_eq)
open PanZk.Solana.LatticeSlab (Consts constCount)

set_option autoImplicit false

local notation "W" => SlabLin.word

/-! ## Layout -/

/-- Output word `k` of root compression `t`. -/
def xofOut (b t k : Nat) : Nat := compOut (b + 200 + compWords * t) k

/-- Coordinate `i` of the extended output: the low or high half of its 32-bit output word. -/
def coordW (b i : Nat) : SlabLin :=
  if i % 2 = 0 then W (xofOut b (i / 32) ((i % 32) / 2))
  else SlabLin.shift (xofOut b (i / 32) ((i % 32) / 2)) (.srl 16)

/-- Root compression `t`: the root node's words, the counter `t`, the `ROOT` flag. -/
def xofIn (cb B b t : Nat) : Blake3Slab.Inputs where
  cv := fun i => B + rootAt + i.val
  msg := fun i => B + rootAt + 8 + i.val
  param := fun k => match k with | 0 => cb + t | 1 => cb | 2 => B + rootAt + 25 | 3 => b + 65
  iv := fun k => cb + constCount + k.val

/-- The word difference `k` of the two root nodes, in the high half. -/
def diffLin (B k : Nat) : SlabLin :=
  (SlabLin.shift (B + rootAt + k) (.sll 32)).xor (SlabLin.shift (B + oldRootAt + k) (.sll 32))

/-- The OR of the first `k + 1` differences is word `b + 10 + k`. -/
def orRows (B b : Nat) : List SlabAndRow :=
  SlabAndRow.eqLin (W (b + 10)) (diffLin B 0) ::
  (List.range 26).flatMap fun j =>
    [⟨W (b + 10 + j), diffLin B (j + 1), W (b + 37 + j)⟩,
     SlabAndRow.eqLin (W (b + 11 + j)) (((W (b + 10 + j)).xor (diffLin B (j + 1))).xor (W (b + 37 + j)))]

/-- `acc ± coordinate`: `acc + (x ⊕ N) + N₀`, `N` the old flag's mask. -/
def accLin (B b i : Nat) : SlabLin :=
  ((W (B + accAt + i)).xor ((coordW b i).xor (msk b))).xor ((sl1 (b + 25800 + i)).xor (sr63 b))

def accRow (B b i : Nat) : SlabAndRow :=
  carryRow (W (B + accAt + i)) ((coordW b i).xor (msk b)) (sr63 b) (b + 25800 + i)

def finishChecks (B b : Nat) : List SlabAndRow :=
  [⟨msk b, msk (b + 1), SlabLin.zero⟩,
   gzRow (eitherLin b) (bit0 (B + tagAt)),
   gzRow (eitherLin b) (bit1 (B + activeAt)),
   gzRow (eitherLin b) (bit1 (B + rootSetAt)),
   gzRow (eitherLin b) (W (B + depthAt)),
   geRow (W (B + lenAt)) (SlabLin.const 73#64) (b + 2),
   gzRow (eitherLin b) (msk (b + 2)).not,
   geRow (SlabLin.const (BitVec.ofNat 64 maxImage)) (W (B + lenAt)) (b + 3),
   gzRow (eitherLin b) (msk (b + 3)).not,
   ⟨W (B + headAt), SlabLin.const 0xffffffff#64, W (b + 4)⟩,
   ⟨W (B + headAt + 1), SlabLin.const 0xffffffff#64, W (b + 5)⟩,
   addRow (W (b + 4)) (W (b + 5)) (b + 6),
   nzRow (sumLin (W (b + 4)) (W (b + 5)) (b + 6)) (b + 7),
   gzRow (eitherLin b) (msk (b + 7)).not,
   BankStep.byteRow (B + tailAt) 0 (b + 8),
   gzRow (eitherLin b) (SlabLin.shift (b + 8) (.srl 1)),
   gzRow (msk b) (bit1 (B + hasOldAt)),
   gzRow (msk b) (bit0 (B + oldDoneAt)),
   gzRow (msk (b + 1)) (bit1 (B + hasNewAt)),
   gzRow (msk (b + 1)) (bit0 (B + newDoneAt)),
   ⟨msk (b + 1), bit0 (B + hasOldAt), W (b + 9)⟩,
   gzRow (msk (b + 9)) (bit1 (B + oldDoneAt)),
   nzRow (W (b + 36)) (b + 63),
   gzRow (msk (b + 9)) (msk (b + 63)).not,
   ⟨W (B + rootAt + 26), SlabLin.const 8#64, W (b + 64)⟩,
   SlabAndRow.eqLin (W (b + 65)) (((W (B + rootAt + 26)).xor (SlabLin.const 8#64)).xor (W (b + 64)))]

/-- The address is the image's last 32 bytes: tail bytes `33 .. 64`. -/
def keyCheckRows (B b : Nat) : List SlabAndRow :=
  (List.range 32).flatMap fun p =>
    [BankStep.byteRow (B + keyAt) p (b + 70 + p), BankStep.byteRow (B + tailAt) (33 + p) (b + 102 + p),
     gzRow (eitherLin b) ((W (b + 70 + p)).xor (W (b + 102 + p)))]

def xofRows (cb B b : Nat) : List SlabAndRow :=
  (List.range 32).flatMap fun t => comp (xofIn cb B b t) (b + 200 + compWords * t)

def finishRegs : Reg → Bool
  | .acc | .chunks | .len | .ended | .depth | .rootSet | .head | .tail | .oldRoot | .oldDone
  | .newDone => true
  | _ => false

def finishMask (b : Nat) : Reg → Nat → SlabLin
  | .acc, _ | .chunks, _ | .len, _ | .ended, _ | .depth, _ | .rootSet, _ | .head, _ | .tail, _ =>
    eitherLin b
  | .oldRoot, _ | .oldDone, _ => msk b
  | .newDone, _ => msk (b + 1)
  | _, _ => SlabLin.zero

def finishNw (B b : Nat) : Reg → Nat → SlabLin
  | .acc, i => accLin B b (i - accAt)
  | .oldRoot, i => W (B + rootAt + (i - oldRootAt))
  | .oldDone, _ => SlabLin.const 1#64
  | .newDone, _ => SlabLin.const 1#64
  | _, _ => SlabLin.zero

/-- Words from `b`: the two flags (old, new); the length bounds (2); the lamport words (4); the
executable byte; `new ∧ hasOld`; the OR chain of the root differences (27 + 26) and its zero
test; `flags | ROOT` (2); the address and tail bytes (64); the 32 root compressions from
`b + 200`; the 1024 carry words of the accumulator from `b + 25800`. -/
def finishWords : Nat := 26824

def finishRows (cb B B' b : Nat) : List SlabAndRow :=
  finishChecks B b ++ keyCheckRows B b ++ orRows B b ++ xofRows cb B b ++
    (List.range 1024).map (accRow B b) ++ stageRows (finishMask b) (finishNw B b) B B'

/-! ## Bytes and numbers -/

theorem lo32_toNat (x : Word) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by simp [lo32]

theorem leNat_append (a c : Bytes) : leNat (a ++ c) = leNat a + 256 ^ a.length * leNat c := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih =>
    simp only [List.cons_append, leNat, List.foldr_cons] at ih ⊢
    rw [ih, List.length_cons, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ _),
      Nat.add_assoc]

theorem leNat_leBytes32 (x : UInt32) : leNat (leBytes32 x) = x.toNat := by
  rw [leBytes32_eq, show List.range 4 = [0, 1, 2, 3] by simp [List.range_succ]]
  simp only [List.map, leNat, List.foldr, byteOf_toNat]
  have := x.toNat_lt
  omega

theorem leF_two (g : View) (i : Nat) :
    leF g i 2 = leBytes32 (lo32 (g i)) ++ leBytes32 (lo32 (g (i + 1))) := by
  simp [leF, List.range_succ]

theorem leF_two_leNat (g : View) (i : Nat) :
    leNat (leF g i 2) = (g i).toNat % 2 ^ 32 + 2 ^ 32 * ((g (i + 1)).toNat % 2 ^ 32) := by
  rw [leF_two, leNat_append, leNat_leBytes32, leNat_leBytes32, lo32_toNat, lo32_toNat]
  simp [leBytes32, wordBytes]

theorem byteRow_view {w : Nat → BitVec 64} {B i p t n : Nat} (h : (BankStep.byteRow (B + i) p t).Sat w)
    (hp : p < (leF (view w B) i n).length) : (w t).toNat = (leF (view w B) i n)[p].toNat := by
  rw [BankStep.byteRow_sound h, leF_getElem_toNat, BankStep.imgByte, u_eq_lo32]
  simp [view, Nat.add_assoc]

theorem outF_shift {g g' : View} {i i' : Nat} (h : ∀ j, j < 27 → g' (i' + j) = g (i + j)) :
    outF g' i' = outF g i := by
  unfold outF
  have e8 : w8F g' i' = w8F g i := by
    apply Vector.ext; intro j hj; simp [w8F, h j (by omega)]
  have e16 : w16F g' (i' + 8) = w16F g (i + 8) := by
    apply Vector.ext; intro j hj
    simp only [w16F, Vector.getElem_ofFn, Nat.add_assoc, h (8 + j) (by omega)]
  rw [e8, e16, h 24 (by omega), h 25 (by omega), h 26 (by omega)]

/-! ## What the checks say -/

theorem finish_finishable {w : Nat → BitVec 64} {B b : Nat} (hc : ∀ r ∈ finishChecks B b, r.Sat w)
    (hk : ∀ r ∈ keyCheckRows B b, r.Sat w) (hE : Mask ((eitherLin b).eval w) true) :
    Finishable (decF (view w B)) (outF (view w B) rootAt) := by
  have g : ∀ L, gzRow (eitherLin b) L ∈ finishChecks B b → L.eval w = 0#64 :=
    fun L hL => gzRow_sound (hc _ hL) hE
  have rs := bit1_one (g (bit1 (B + rootSetAt)) (by simp [finishChecks]))
  have dz := g (W (B + depthAt)) (by simp [finishChecks])
  rw [eval_word] at dz
  have lo := Mask.of_zero (msk_mask w (b + 2)).not_lin (g (msk (b + 2)).not (by simp [finishChecks]))
  rw [geRow_sound (hc (geRow (W (B + lenAt)) (SlabLin.const 73#64) (b + 2)) (by simp [finishChecks])),
    eval_word, eval_const] at lo
  have hi := Mask.of_zero (msk_mask w (b + 3)).not_lin (g (msk (b + 3)).not (by simp [finishChecks]))
  rw [geRow_sound (hc (geRow (SlabLin.const (BitVec.ofNat 64 maxImage)) (W (B + lenAt)) (b + 3))
    (by simp [finishChecks])), eval_word, eval_const] at hi
  have m0 := andRow_eq (hc ⟨W (B + headAt), SlabLin.const 0xffffffff#64, W (b + 4)⟩ (by simp [finishChecks]))
  have m1 := andRow_eq (hc ⟨W (B + headAt + 1), SlabLin.const 0xffffffff#64, W (b + 5)⟩ (by simp [finishChecks]))
  rw [eval_word, eval_word, eval_const] at m0 m1
  have t0 : (w (b + 4)).toNat = (w (B + headAt)).toNat % 2 ^ 32 := by
    rw [m0, BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have t1 : (w (b + 5)).toNat = (w (B + headAt + 1)).toNat % 2 ^ 32 := by
    rw [m1, BitVec.toNat_and, show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have sum := add_toNat (hc (addRow (W (b + 4)) (W (b + 5)) (b + 6)) (by simp [finishChecks]))
    (by rw [eval_word, eval_word, t0, t1]; omega)
  have nz := Mask.of_zero (msk_mask w (b + 7)).not_lin (g (msk (b + 7)).not (by simp [finishChecks]))
  rw [nzRow_sound (hc (nzRow (sumLin (W (b + 4)) (W (b + 5)) (b + 6)) (b + 7)) (by simp [finishChecks]))] at nz
  have pos : 0 < (w (b + 4)).toNat + (w (b + 5)).toNat := by
    rw [eval_word, eval_word] at sum
    have : (sumLin (W (b + 4)) (W (b + 5)) (b + 6)).eval w ≠ 0#64 := by simpa using nz
    rw [Ne, ← toNat_eq_zero, sum] at this
    omega
  have fb := BankStep.byteRow_sound (hc (BankStep.byteRow (B + tailAt) 0 (b + 8)) (by simp [finishChecks]))
  have f2 := g (SlabLin.shift (b + 8) (.srl 1)) (by simp [finishChecks])
  rw [eval_shift, eval_srl _ _ (by decide)] at f2
  have f2' : (w (b + 8)).toNat < 2 := by
    have := congrArg BitVec.toNat f2
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    simp at this; omega
  refine ⟨bit0_zero (g (bit0 (B + tagAt)) (by simp [finishChecks])),
    bit1_one (g (bit1 (B + activeAt)) (by simp [finishChecks])), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [decF, decR, view, rs, ↓reduceIte]
  · simp [decF, decR, view, dz]
  · simpa [decF, decR, view] using lo
  · have : (BitVec.ofNat 64 maxImage).toNat = maxImage := by decide
    simpa [decF, decR, view, this] using hi
  · show 0 < leNat (leF (view w B) headAt 2)
    rw [leF_two_leNat]
    simp only [view]
    rw [t0, t1, Nat.add_assoc] at pos
    omega
  · show (List.take 65 (leF (view w B) tailAt 17)).head? = some 0 ∨
      (List.take 65 (leF (view w B) tailAt 17)).head? = some 1
    rw [List.head?_take, ite_eq_right (by decide), List.head?_eq_getElem?]
    have hl : 0 < (leF (view w B) tailAt 17).length := by rw [leF_length]; decide
    rw [List.getElem?_eq_getElem hl]
    have e := byteRow_view (n := 17) (hc (BankStep.byteRow (B + tailAt) 0 (b + 8)) (by simp [finishChecks])) hl
    have : (leF (view w B) tailAt 17)[0].toNat < 2 := by rw [← e]; exact f2'
    rcases (by omega : (leF (view w B) tailAt 17)[0].toNat = 0 ∨ (leF (view w B) tailAt 17)[0].toNat = 1)
      with z | z
    · left; congr 1; exact UInt8.toNat_inj.1 (by rw [z]; rfl)
    · right; congr 1; exact UInt8.toNat_inj.1 (by rw [z]; rfl)
  · show (List.take 65 (leF (view w B) tailAt 17)).drop 33 = leF (view w B) keyAt 8
    apply List.ext_getElem (by simp [leF_length])
    intro p h1 h2
    have hp : p < 32 := by simpa [leF_length] using h2
    rw [List.getElem_drop, List.getElem_take]
    apply UInt8.toNat_inj.1
    have mem : ∀ r, r ∈ [BankStep.byteRow (B + keyAt) p (b + 70 + p),
        BankStep.byteRow (B + tailAt) (33 + p) (b + 102 + p),
        gzRow (eitherLin b) ((W (b + 70 + p)).xor (W (b + 102 + p)))] → r ∈ keyCheckRows B b :=
      fun r hr => List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, hr⟩
    have ek := byteRow_view (n := 8) (hk (BankStep.byteRow (B + keyAt) p (b + 70 + p)) (mem _ (by simp)))
      (by rw [leF_length]; omega)
    have et := byteRow_view (n := 17) (hk (BankStep.byteRow (B + tailAt) (33 + p) (b + 102 + p))
      (mem _ (by simp))) (by rw [leF_length]; omega)
    have z := gzRow_sound (hk (gzRow (eitherLin b) ((W (b + 70 + p)).xor (W (b + 102 + p))))
      (mem _ (by simp))) hE
    rw [eval_xor, eval_word, eval_word, BitVec.xor_eq_zero_iff] at z
    rw [← ek, ← et, z]

/-! ## The extended output and the accumulator -/

theorem lo32_xor_and (x : Word) (c : UInt32) :
    lo32 (x ^^^ BitVec.ofNat 64 c.toNat ^^^ (x &&& BitVec.ofNat 64 c.toNat)) = lo32 x ||| c := by
  rw [← u_eq_lo32, ← u_eq_lo32, PanZk.Passkey.Sha256Slab.u_xor, PanZk.Passkey.Sha256Slab.u_xor,
    PanZk.Passkey.Sha256Slab.u_and, PanZk.Passkey.Sha256Slab.u_ofNat, UInt32.ofNat_toNat]
  apply UInt32.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases (PanZk.Passkey.Sha256Slab.u x).toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

theorem rootFlags_word {w : Nat → BitVec 64} {B b : Nat} (hc : ∀ r ∈ finishChecks B b, r.Sat w) :
    lo32 (w (b + 65)) = (outF (view w B) rootAt).flags ||| rootFlag := by
  have z := andRow_eq (hc ⟨W (B + rootAt + 26), SlabLin.const 8#64, W (b + 64)⟩ (by simp [finishChecks]))
  have e := (eqLin_sat_iff w _ _).1 (hc (SlabAndRow.eqLin (W (b + 65))
    (((W (B + rootAt + 26)).xor (SlabLin.const 8#64)).xor (W (b + 64)))) (by simp [finishChecks]))
  rw [eval_word, eval_word, eval_const] at z
  rw [eval_word, eval_xor, eval_xor, eval_word, eval_const, eval_word, z] at e
  rw [e]
  have := lo32_xor_and (w (B + rootAt + 26)) rootFlag
  simp only [show rootFlag.toNat = 8 from rfl] at this
  rw [this]
  simp [outF, view, Nat.add_assoc]

theorem xof_sound {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb)
    (hx : ∀ r ∈ xofRows cb B b, r.Sat w) (hrf : lo32 (w (b + 65)) = (outF (view w B) rootAt).flags ||| rootFlag) :
    ∀ t, t < 32 → ∀ j : Fin 16, lo32 (w (xofOut b t j.val)) = ((outF (view w B) rootAt).root t)[j] := by
  intro t ht j
  have rows : ∀ r ∈ comp (xofIn cb B b t) (b + 200 + compWords * t), r.Sat w :=
    fun r hr => hx r (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)
  exact comp_sound (xofIn cb B b t) _ w _ _ t _ _ rows
    (fun i => by simp [xofIn, outF, w8F, view, Nat.add_assoc])
    (fun i => by simp [xofIn, outF, w16F, view, Nat.add_assoc])
    (fun i => by rw [← u_eq_lo32]; exact k.ivFull ⟨i.val, by omega⟩)
    (by simpa [xofIn] using consts_lo k (v := t) (by unfold constCount; omega))
    (by rw [Nat.div_eq_of_lt (by omega)]; simpa [xofIn] using consts_lo k (v := 0) (by decide))
    (by simp [xofIn, outF, view, Nat.add_assoc]) hrf j

theorem coord_sound {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb)
    (hx : ∀ r ∈ xofRows cb B b, r.Sat w) (hrf : lo32 (w (b + 65)) = (outF (view w B) rootAt).flags ||| rootFlag)
    (i : Fin 1024) : ((coordW b i.val).eval w).toNat % 65536 = (latticeOut (outF (view w B) rootAt) i).val := by
  have x := xof_sound k hx hrf (i.val / 32) (by omega) ⟨(i.val % 32) / 2, by omega⟩
  have xn := congrArg UInt32.toNat x
  rw [lo32_toNat] at xn
  simp only [Fin.getElem_fin] at xn
  simp only [latticeOut]
  rw [← xn]
  unfold coordW
  by_cases ev : i.val % 2 = 0
  · simp only [ev, ↓reduceIte, eval_word, Nat.mul_zero, Nat.shiftRight_zero]
    omega
  · simp only [ev, ↓reduceIte, eval_shift]
    rw [eval_srl _ _ (by decide), BitVec.toNat_ushiftRight, show i.val % 2 = 1 by omega,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show UInt8.toNat 16 = 16 from rfl]
    omega

theorem acc_sound {w : Nat → BitVec 64} {B b i : Nat} (h : (accRow B b i).Sat w) :
    ((accLin B b i).eval w).toNat % 65536 =
      if top (w b) then ((w (B + accAt + i)).toNat % 65536 + (65536 - ((coordW b i).eval w).toNat % 65536)) % 65536
      else ((w (B + accAt + i)).toNat % 65536 + ((coordW b i).eval w).toNat % 65536) % 65536 := by
  have s := (carryRow_spec (BankStep.sr63_bits w b) h).2
  have cin : ((sr63 b).eval w).getLsbD 0 = top (w b) := by
    rw [eval_sr63, BitVec.getLsbD_ushiftRight]; rfl
  rw [cin] at s
  have e : (accLin B b i).eval w = (W (B + accAt + i)).eval w ^^^ ((coordW b i).xor (msk b)).eval w ^^^
      ((w (b + 25800 + i) <<< 1) ^^^ (sr63 b).eval w) := by
    simp only [accLin, eval_xor, eval_sl1]
  rw [e, s, eval_word, eval_xor, msk_mask w b]
  have hx := ((coordW b i).eval w).isLt
  have ha := (w (B + accAt + i)).isLt
  cases top (w b)
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, Bool.toNat_false, Nat.add_zero]
    omega
  · simp only [↓reduceIte, Bool.toNat_true]
    rw [BitVec.toNat_xor, BitVec.toNat_allOnes]
    have : ((coordW b i).eval w).toNat ^^^ (2 ^ 64 - 1) = 2 ^ 64 - 1 - ((coordW b i).eval w).toNat := by
      rw [← BitVec.toNat_allOnes (v := 64), ← BitVec.toNat_xor, BitVec.xor_allOnes, BitVec.toNat_not,
        BitVec.toNat_allOnes]
    rw [this]
    omega

/-- Equal root nodes have equal low halves word by word. -/
theorem lo32_out {g : View} {i i' : Nat} (e : outF g i = outF g i') (k : Nat) (hk : k < 27) :
    lo32 (g (i + k)) = lo32 (g (i' + k)) := by
  by_cases a : k < 8
  · have := congrArg (fun o : Output => o.cv[k]'a) e
    simpa [outF, w8F] using this
  by_cases b : k < 24
  · have := congrArg (fun o : Output => o.block[k - 8]'(by omega)) e
    simp only [outF, w16F, Vector.getElem_ofFn] at this
    rwa [Nat.add_assoc, Nat.add_assoc, show 8 + (k - 8) = k by omega] at this
  by_cases c : k = 24
  · subst c
    have := congrArg Output.counter e
    simp only [outF] at this
    rw [BitVec.eq_of_toNat_eq this]
  by_cases d : k = 25
  · subst d; exact congrArg Output.len e
  · have : k = 26 := by omega
    subst this; exact congrArg Output.flags e

theorem finish_differ {w : Nat → BitVec 64} {B b : Nat} (hc : ∀ r ∈ finishChecks B b, r.Sat w)
    (ho : ∀ r ∈ orRows B b, r.Sat w) (hG : Mask ((msk (b + 9)).eval w) true) :
    outF (view w B) rootAt ≠ outF (view w B) oldRootAt := by
  intro e
  have d : ∀ k, k < 27 → (diffLin B k).eval w = 0#64 := by
    intro k hk
    have l := lo32_out e k hk
    simp only [view] at l
    rw [diffLin, eval_xor, eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide)]
    have l' : PanZk.Passkey.Sha256Slab.u (w (B + rootAt + k)) = PanZk.Passkey.Sha256Slab.u (w (B + oldRootAt + k)) := by
      rw [u_eq_lo32, u_eq_lo32, Nat.add_assoc, Nat.add_assoc]; exact l
    have := BankStep.shl32_eq l'
    simp only [show (32 : UInt8).toNat = 32 from rfl, this, BitVec.xor_self]
  have chain : ∀ j, j < 27 → w (b + 10 + j) = 0#64 := by
    intro j hj
    induction j with
    | zero =>
      have := (eqLin_sat_iff w _ _).1 (ho (SlabAndRow.eqLin (W (b + 10)) (diffLin B 0)) (by simp [orRows]))
      rw [eval_word] at this; rw [Nat.add_zero, this, d 0 (by omega)]
    | succ j ih =>
      have mem : ∀ r, r ∈ [⟨W (b + 10 + j), diffLin B (j + 1), W (b + 37 + j)⟩,
          SlabAndRow.eqLin (W (b + 11 + j)) (((W (b + 10 + j)).xor (diffLin B (j + 1))).xor (W (b + 37 + j)))]
          → r ∈ orRows B b :=
        fun r hr => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), hr⟩)
      have a := andRow_eq (ho _ (mem ⟨W (b + 10 + j), diffLin B (j + 1), W (b + 37 + j)⟩ (by simp)))
      have o := (eqLin_sat_iff w _ _).1 (ho _ (mem (SlabAndRow.eqLin (W (b + 11 + j))
        (((W (b + 10 + j)).xor (diffLin B (j + 1))).xor (W (b + 37 + j)))) (by simp)))
      rw [eval_word, eval_word, ih (by omega), d (j + 1) (by omega)] at a
      rw [eval_word, eval_xor, eval_xor, eval_word, eval_word, ih (by omega), d (j + 1) (by omega), a] at o
      rw [show b + 10 + (j + 1) = b + 11 + j by omega, o]
      simp
  have nz := nzRow_sound (hc (nzRow (W (b + 36)) (b + 63)) (by simp [finishChecks]))
  rw [eval_word, show b + 36 = b + 10 + 26 by omega, chain 26 (by omega)] at nz
  have t := Mask.of_zero (msk_mask w (b + 63)).not_lin
    (gzRow_sound (hc (gzRow (msk (b + 9)) (msk (b + 63)).not) (by simp [finishChecks])) hG)
  rw [nz] at t
  simp at t

/-! ## The finish -/

def finishM (mo mn : Bool) : Reg → Nat → Bool
  | .acc, _ | .chunks, _ | .len, _ | .ended, _ | .depth, _ | .rootSet, _ | .head, _ | .tail, _ => mo || mn
  | .oldRoot, _ | .oldDone, _ => mo
  | .newDone, _ => mn
  | _, _ => false

theorem finish_acts {w : Nat → BitVec 64} {cb B B' b : Nat} (k : Consts w cb)
    (h : ∀ r ∈ finishRows cb B B' b, r.Sat w) : Acts (decF (view w B)) (decF (view w B')) := by
  simp only [finishRows, List.mem_append] at h
  have hc : ∀ r ∈ finishChecks B b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inl hr)))))
  have hk : ∀ r ∈ keyCheckRows B b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inl (.inr hr)))))
  have ho : ∀ r ∈ orRows B b, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inr hr))))
  have hx : ∀ r ∈ xofRows cb B b, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have ha : ∀ r ∈ (List.range 1024).map (accRow B b), r.Sat w := fun r hr => h r (.inl (.inr hr))
  have hs : ∀ r ∈ stageRows (finishMask b) (finishNw B b) B B', r.Sat w := fun r hr => h r (.inr hr)
  have excl : (top (w b) && top (w (b + 1))) = false :=
    Mask.of_zero ((msk_mask w b).and (msk_mask w (b + 1))) (by
      have := andRow_eq (hc ⟨msk b, msk (b + 1), SlabLin.zero⟩ (by simp [finishChecks]))
      rw [eval_zero] at this; exact this.symm)
  have hE : Mask ((eitherLin b).eval w) (top (w b) || top (w (b + 1))) := by
    rw [eitherLin, eval_xor]; exact (msk_mask w b).xor (msk_mask w (b + 1)) (by rw [excl]; rfl)
  have hM : ∀ i, i < stateWords → Mask ((finishMask b (reg i) i).eval w)
      (finishM (top (w b)) (top (w (b + 1))) (reg i) i) := by
    intro i _
    generalize reg i = r
    cases r <;> simp only [finishMask, finishM]
    all_goals first | exact mask_zero w | exact hE | exact msk_mask w b | exact msk_mask w (b + 1)
  rw [stage_sound hs _ hM]
  have hrf := rootFlags_word hc
  have accEq : ∀ i : Fin 1024, ((accLin B b i.val).eval w).toNat % 65536 =
      if top (w b) then ((w (B + accAt + i.val)).toNat % 65536 +
        (65536 - (latticeOut (outF (view w B) rootAt) i).val)) % 65536
      else ((w (B + accAt + i.val)).toNat % 65536 + (latticeOut (outF (view w B) rootAt) i).val) % 65536 := by
    intro i
    rw [acc_sound (ha (accRow B b i.val) (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩)),
      coord_sound k hx hrf i]
  cases emo : top (w b) <;> cases emn : top (w (b + 1))
  · -- neither flag
    have e : (fun r i => bif finishM false false r i then (finishNw B b r i).eval w else view w B i) =
        fun _ => view w B := by
      funext r i; cases r <;> simp [finishM]
    rw [e]; exact Acts.refl _
  · -- a new image
    have F := finish_finishable hc hk (by rw [emo, emn] at hE; exact hE)
    have gn : ∀ L, gzRow (msk (b + 1)) L ∈ finishChecks B b → L.eval w = 0#64 :=
      fun L hL => gzRow_sound (hc _ hL) (emn ▸ msk_mask w (b + 1))
    have hasNew := bit1_one (gn (bit1 (B + hasNewAt)) (by simp [finishChecks]))
    have notDone := bit0_zero (gn (bit0 (B + newDoneAt)) (by simp [finishChecks]))
    have old : (decF (view w B)).hasOld = true →
        (decF (view w B)).oldDone = true ∧ outF (view w B) rootAt ≠ (decF (view w B)).oldRoot := by
      intro ho'
      have gw := andRow_eq (hc ⟨msk (b + 1), bit0 (B + hasOldAt), W (b + 9)⟩ (by simp [finishChecks]))
      have m1 : (msk (b + 1)).eval w = BitVec.allOnes 64 := (emn ▸ msk_mask w (b + 1) : Mask _ true).ones
      rw [eval_word, m1, BitVec.allOnes_and, bit0, eval_shift,
        eval_sll _ _ (by decide)] at gw
      have tg : top (w (b + 9)) = true := by
        show (w (b + 9)).getLsbD 63 = true
        rw [gw]; simp only [show (63 : UInt8).toNat = 63 from rfl, BitVec.getLsbD_shiftLeft]
        have ho'' : (w (B + hasOldAt)).getLsbD 0 = true := ho'
        simpa using ho''
      have hG : Mask ((msk (b + 9)).eval w) true := tg ▸ msk_mask w (b + 9)
      have od : (w (B + oldDoneAt)).getLsbD 0 = true := bit1_one (w := w) (i := B + oldDoneAt)
        (gzRow_sound (hc (gzRow (msk (b + 9)) (bit1 (B + oldDoneAt))) (by simp [finishChecks])) hG)
      exact ⟨od, finish_differ hc ho hG⟩
    have target : (decR fun r i => bif finishM false true r i then (finishNw B b r i).eval w else view w B i) =
        St.resetImage { decF (view w B) with
          acc := fun i => (decF (view w B)).acc i + latticeOut (outF (view w B) rootAt) i,
          newDone := true } := by
      simp only [decR, decF, St.resetImage, St.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · funext i
        apply Fin.ext
        have a := accEq i
        rw [emo] at a
        simp only [finishM, Bool.false_or, Bool.cond_true, finishNw, Nat.add_sub_cancel_left, Fin.add_def]
        rw [a]
        simp [view, Nat.add_assoc]
      · simp [finishM, finishNw, eval_const]
      all_goals simp [finishM, finishNw, eval_zero]
      all_goals (rw [leF_zero]; try simp [zeros])
    rw [target]
    apply Acts.one
    exact Act.finishNew (decF (view w B)) (outF (view w B) rootAt) F hasNew notDone old
  · -- an old image
    have F := finish_finishable hc hk (by rw [emo, emn] at hE; exact hE)
    have go : ∀ L, gzRow (msk b) L ∈ finishChecks B b → L.eval w = 0#64 :=
      fun L hL => gzRow_sound (hc _ hL) (emo ▸ msk_mask w b)
    have hasOld := bit1_one (go (bit1 (B + hasOldAt)) (by simp [finishChecks]))
    have notDone := bit0_zero (go (bit0 (B + oldDoneAt)) (by simp [finishChecks]))
    have target : (decR fun r i => bif finishM true false r i then (finishNw B b r i).eval w else view w B i) =
        St.resetImage { decF (view w B) with
          acc := fun i => (decF (view w B)).acc i - latticeOut (outF (view w B) rootAt) i,
          oldRoot := outF (view w B) rootAt, oldDone := true } := by
      simp only [decR, decF, St.resetImage, St.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · funext i
        apply Fin.ext
        have a := accEq i
        rw [emo] at a
        simp only [finishM, Bool.true_or, Bool.cond_true, finishNw, Nat.add_sub_cancel_left, Fin.sub_def]
        rw [a]
        simp only [↓reduceIte, view, Nat.add_assoc]
        omega
      · simp [finishM, finishNw, eval_const]
      · exact outF_shift fun j _ => by simp [finishM, finishNw, eval_word, view, Nat.add_assoc]
      all_goals simp [finishM, finishNw, eval_zero]
      all_goals (rw [leF_zero]; try simp [zeros])
    rw [target]
    apply Acts.one
    exact Act.finishOld (decF (view w B)) (outF (view w B) rootAt) F hasOld notDone
  · rw [emo, emn] at excl; exact absurd excl (by decide)

end PanZk.Solana.FoldStep
