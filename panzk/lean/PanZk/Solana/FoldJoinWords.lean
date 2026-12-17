import PanZk.Solana.FoldJoinRows

/-!
# The Join program of the Solana bank fold: what single rows and the state words say

The row shapes of `FoldJoinRows` (gated equalities, bit tests, low-half equalities, masks, the
nonzero and bound carries), and the registers `Fold.dec` reads from a block of trace words
(`view w b`, words `b .. b + stateWords - 1`).
-/

namespace PanZk.Solana.FoldJoin

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u wd u_bit u32_ext)
open PanZk.Passkey.Sha256Words (stream stream_congr beByte beBytes4)
open PanZk.Solana.Fold (stateWords tagAt h0At hAt kAt nAt firstAt lastAt activeAt accAt Word dec)

set_option autoImplicit false

/-! ## Rows -/

theorem eqRow_sound {g a : Nat} {b : SlabLin} {w : Nat → BitVec 64} (h : (eqRow g a b).Sat w)
    (hg : w g = BitVec.allOnes 64) : w a = b.eval w := by
  have e := eq_of_xor_lin_zero (gatedRow_sound h hg)
  rwa [eval_word] at e

theorem bitRow_sound {g i : Nat} {v : Bool} {w : Nat → BitVec 64} (h : (bitRow g i v).Sat w)
    (hg : w g = BitVec.allOnes 64) : (w i).getLsbD 0 = v := by
  have e := eq_of_xor_lin_zero (gatedRow_sound h hg)
  rw [eval_shift, eval_sll _ _ (by decide), eval_const] at e
  have b := congrArg (fun x => x.getLsbD 63) e
  cases v <;> simpa using b

theorem lowRow_sound {g a b : Nat} {w : Nat → BitVec 64} (h : (lowRow g a b).Sat w)
    (hg : w g = BitVec.allOnes 64) : u (w a) = u (w b) := by
  have e := eq_of_xor_lin_zero (gatedRow_sound h hg)
  rw [eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide)] at e
  apply u32_ext
  intro i hi
  rw [u_bit _ _ hi, u_bit _ _ hi]
  have b := congrArg (fun x => x.getLsbD (32 + i)) e
  simp only [show (32 : UInt8).toNat = 32 from rfl, BitVec.getLsbD_shiftLeft] at b
  rw [decide_eq_true (show 32 + i < 64 by omega), decide_eq_false (show ¬ (32 + i < 32) by omega),
    Nat.add_sub_cancel_left] at b
  exact b

theorem laneRow_sound {g a b : Nat} {w : Nat → BitVec 64} (h : (laneRow g a b).Sat w)
    (hg : w g = BitVec.allOnes 64) : (w a).toNat % 65536 = (w b).toNat % 65536 := by
  have e := eq_of_xor_lin_zero (gatedRow_sound h hg)
  rw [eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide)] at e
  have t := congrArg BitVec.toNat e
  simp only [show (48 : UInt8).toNat = 48 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at t
  rw [show 2 ^ 64 = 65536 * 2 ^ 48 from rfl, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at t
  exact Nat.eq_of_mul_eq_mul_right (by decide) t

theorem sar63 (x : BitVec 64) : (SlabShiftOp.sar 63).eval x = if x.msb then BitVec.allOnes 64 else 0#64 := by
  show x.sshiftRight 63 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hm : x.getLsbD 63 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
  have lhs : (!decide (64 ≤ i) && if 63 + i < 64 then x.getLsbD (63 + i) else x.msb) = x.msb := by
    by_cases i0 : i = 0
    · subst i0
      rw [show (!decide (64 ≤ 0) && if 63 + 0 < 64 then x.getLsbD (63 + 0) else x.msb) = x.getLsbD 63
        from rfl, hm]
    · rw [ite_eq_right (by omega), decide_eq_false (by omega)]
      rfl
  rw [lhs]
  cases x.msb
  · rw [ite_eq_right (by decide), BitVec.getLsbD_zero]
  · rw [ite_eq_left rfl, BitVec.getLsbD_allOnes, decide_eq_true hi]

theorem msb_of_top {x : BitVec 64} (h : (x >>> 63).toNat = 1) : x.msb = true := by
  rw [BitVec.msb_eq_decide]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [decide_eq_true_eq]
  have := x.isLt
  omega

theorem not_msb_of_top {x : BitVec 64} (h : (x >>> 63).toNat = 0) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [decide_eq_false_iff_not]
  omega

theorem mask_eval (c : Nat) (w : Nat → BitVec 64) :
    (mask c).eval w = if (w c).msb then BitVec.allOnes 64 else 0#64 := by
  rw [mask, eval_shift, sar63]

/-- The top bit of the carries of `x + (2^64 - 1)` is `x ≠ 0`. -/
theorem nonzero_top {x c : Nat} {w : Nat → BitVec 64}
    (h : (carryRow (wd x) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c).Sat w) :
    (w c >>> 63).toNat = if (w x).toNat = 0 then 0 else 1 := by
  have s := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h).1
  rw [eval_word, eval_const, eval_zero, BitVec.toNat_allOnes] at s
  simp only [BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero] at s
  rw [s]
  by_cases z : (w x).toNat = 0 <;> simp only [z, ↓reduceIte] <;> split <;> omega

/-- A select: `t ⊕ (m ∧ (x ⊕ t))` is `x` under the all-ones mask and `t` under zero. -/
theorem select_eq {c : Prop} [Decidable c] {x t s : BitVec 64}
    (e : s = (if c then BitVec.allOnes 64 else 0#64) &&& (x ^^^ t)) : t ^^^ s = if c then x else t := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at e ⊢ <;> rw [e]
  · rw [BitVec.allOnes_and, BitVec.xor_comm x t, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [BitVec.zero_and, BitVec.xor_zero]

/-- The mask of the carries of `x + (2^64 - 1)` is all-ones exactly when `x ≠ 0`. -/
theorem mask_nonzero {x c : Nat} {w : Nat → BitVec 64}
    (h : (carryRow (wd x) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c).Sat w) :
    (mask c).eval w = if (w x).toNat ≠ 0 then BitVec.allOnes 64 else 0#64 := by
  rw [mask_eval]
  have t := nonzero_top h
  by_cases z : (w x).toNat = 0
  · rw [ite_eq_left z] at t
    rw [not_msb_of_top t]
    simp [z]
  · rw [ite_eq_right z] at t
    rw [msb_of_top t]
    simp [z]

/-! ## Registers of a block of words -/

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The `stateWords` words from `b`. -/
def view (w : Nat → Word) (b : Nat) : List Word := (List.range stateWords).map fun i => w (b + i)

theorem wd_view (w : Nat → Word) (b i : Nat) (hi : i < stateWords) : Fold.wd (view w b) i = w (b + i) := by
  simp [Fold.wd, view, List.getD_eq_getElem?_getD, hi]

theorem lo32_eq (x : BitVec 64) : Fold.lo32 x = u x := by
  apply UInt32.toNat_inj.1
  rw [BankSlab.u_toNat, Fold.lo32, UInt32.toNat_ofNat']

theorem u32At_view (w : Nat → Word) (b i : Nat) (hi : i < stateWords) :
    Fold.u32At (view w b) i = u (w (b + i)) := by
  rw [Fold.u32At, wd_view w b i hi, lo32_eq]

theorem dec_banks (v : List Word) : (dec v).banks = (Fold.wd v tagAt).getLsbD 0 := rfl
theorem dec_active (v : List Word) : (dec v).active = (Fold.wd v activeAt).getLsbD 0 := rfl
theorem dec_n (v : List Word) : (dec v).n = (Fold.wd v nAt).toNat := rfl
theorem dec_k (v : List Word) : (dec v).k = (Fold.wd v kAt).toNat := rfl
theorem dec_acc (v : List Word) (i : Fin 1024) :
    ((dec v).acc i).val = (Fold.wd v (accAt + i.val)).toNat % 65536 := rfl
theorem dec_h (v : List Word) : (dec v).h = Fold.beAt v hAt 8 := rfl
theorem dec_h0 (v : List Word) : (dec v).h0 = Fold.beAt v h0At 8 := rfl
theorem dec_first (v : List Word) : (dec v).first = Fold.leAt v firstAt 8 := rfl
theorem dec_last (v : List Word) : (dec v).last = Fold.leAt v lastAt 8 := rfl

theorem banks_view (w : Nat → Word) (b : Nat) : (dec (view w b)).banks = (w (b + tagAt)).getLsbD 0 := by
  rw [dec_banks, wd_view w b _ (by decide)]

theorem active_view (w : Nat → Word) (b : Nat) :
    (dec (view w b)).active = (w (b + activeAt)).getLsbD 0 := by
  rw [dec_active, wd_view w b _ (by decide)]

theorem n_view (w : Nat → Word) (b : Nat) : (dec (view w b)).n = (w (b + nAt)).toNat := by
  rw [dec_n, wd_view w b _ (by decide)]

theorem k_view (w : Nat → Word) (b : Nat) : (dec (view w b)).k = (w (b + kAt)).toNat := by
  rw [dec_k, wd_view w b _ (by decide)]

theorem acc_view (w : Nat → Word) (b : Nat) (i : Fin 1024) :
    ((dec (view w b)).acc i).val = (w (b + (accAt + i.val))).toNat % 65536 := by
  rw [dec_acc, wd_view w b _ (by have := i.isLt; have : accAt = 270 := rfl; have : stateWords = 1294 := rfl; omega)]

theorem beBytes32_eq (x : UInt32) : Fold.beBytes32 x = PanZk.Passkey.beBytes 4 x.toNat := by
  rw [beBytes4]
  simp only [Fold.beBytes32, PanZk.Solana.Blake3.wordBytes, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, beByte]
  have hx := x.toNat_lt
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.1
    simp [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight] <;> omega

/-- A big-endian register is the stream of its words' low halves. -/
theorem beAt_view (w : Nat → Word) (b i : Nat) (hi : i + 8 ≤ stateWords) :
    Fold.beAt (view w b) i 8 = stream (fun j => u (w (b + i + j))) 8 := by
  unfold Fold.beAt stream
  apply flatMap_congr'
  intro j hj
  have := List.mem_range.1 hj
  rw [beBytes32_eq, u32At_view w b _ (by omega)]
  simp only [Nat.add_assoc]

theorem h_view (w : Nat → Word) (b : Nat) : (dec (view w b)).h = stream (fun j => u (w (b + hAt + j))) 8 := by
  rw [dec_h, beAt_view w b hAt (by decide)]

theorem h0_view (w : Nat → Word) (b : Nat) :
    (dec (view w b)).h0 = stream (fun j => u (w (b + h0At + j))) 8 := by
  rw [dec_h0, beAt_view w b h0At (by decide)]

/-- Little-endian bytes of the words `f 0 .. f (n - 1)`. -/
def leStream (f : Nat → UInt32) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun j => PanZk.Solana.Blake3.wordBytes (f j)

theorem leAt_view (w : Nat → Word) (b i : Nat) (hi : i + 8 ≤ stateWords) :
    Fold.leAt (view w b) i 8 = leStream (fun j => u (w (b + i + j))) 8 := by
  unfold Fold.leAt leStream Fold.leBytes32
  apply flatMap_congr'
  intro j hj
  have := List.mem_range.1 hj
  rw [u32At_view w b _ (by omega)]
  simp only [Nat.add_assoc]

theorem first_view (w : Nat → Word) (b : Nat) :
    (dec (view w b)).first = leStream (fun j => u (w (b + firstAt + j))) 8 := by
  rw [dec_first, leAt_view w b firstAt (by decide)]

theorem last_view (w : Nat → Word) (b : Nat) :
    (dec (view w b)).last = leStream (fun j => u (w (b + lastAt + j))) 8 := by
  rw [dec_last, leAt_view w b lastAt (by decide)]

theorem leStream_congr {f g : Nat → UInt32} (n : Nat) (h : ∀ j, j < n → f j = g j) :
    leStream f n = leStream g n := by
  unfold leStream
  apply flatMap_congr'
  intro j hj
  rw [h j (List.mem_range.1 hj)]

theorem range_four_mul {α : Type} (h : Nat → α) : ∀ n : Nat,
    (List.range (4 * n)).map h = (List.range n).flatMap fun j => [h (4 * j), h (4 * j + 1), h (4 * j + 2), h (4 * j + 3)]
  | 0 => rfl
  | n + 1 => by
    have e : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, List.range_add, List.map_append, range_four_mul h n,
      e, List.flatMap_append]
    simp [List.range_succ]

/-- The bytes of a little-endian register, as numbers: byte `p` is byte `p mod 4` of word `p / 4`. -/
theorem leStream_toNat (w : Nat → Word) (ib : Nat) :
    (leStream (fun j => u (w (ib + j))) 8).map UInt8.toNat =
      (List.range 32).map fun p => BankStep.imgByte w ib p := by
  rw [show 32 = 4 * 8 from rfl, range_four_mul, leStream, List.map_flatMap]
  apply flatMap_congr'
  intro j _
  simp only [PanZk.Solana.Blake3.wordBytes, List.map_cons, List.map_nil, BankStep.imgByte]
  have hx := (u (w (ib + j))).toNat_lt
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩⟩ <;>
  · simp only [show (4 * j) / 4 = j by omega, show (4 * j + 1) / 4 = j by omega,
      show (4 * j + 2) / 4 = j by omega, show (4 * j + 3) / 4 = j by omega,
      show (4 * j) % 4 = 0 by omega, show (4 * j + 1) % 4 = 1 by omega,
      show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 3) % 4 = 3 by omega]
    simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem leStream_length (f : Nat → UInt32) (n : Nat) : (leStream f n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leStream, List.range_succ, List.flatMap_append, List.length_append, ← leStream, ih]
    simp [PanZk.Solana.Blake3.wordBytes]
    omega

end PanZk.Solana.FoldJoin
