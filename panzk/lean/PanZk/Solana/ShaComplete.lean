import PanZk.Passkey.Sha256ArxChain
import Dsig.Compiler.SlabRun
import Dsig.Tactics.StdAxioms

/-!
# Completeness of the word gadgets and the SHA-256 chain

The soundness lemmas of the bank circuit say what a satisfying trace holds. These say the
converse for the gadgets the bank circuit is built from: a trace that holds the intended values
satisfies the rows. Each lemma takes its hypotheses on the trace itself (the words a gadget reads
and the words it defines), so a trace assembled region by region satisfies a gadget as soon as
its words carry the gadget's values; no lemma names a position outside its gadget.

* `carryRow_complete`: a carry row holds when its word is `SlabCall.carryWord` of its operands.
* `pinByteRow_complete`, `linkByteRow_complete`: a byte row holds when the bytes agree.
* `shaInst_complete`, `chainInsts_complete`: a chain of SHA-256 compression instances holds when
  each instance's output words carry the compression function folded over the blocks so far
  (`iterW`), in their low 32 bits; the high 32 bits are free.
* `hashRows_complete`: the initial hash value and padding pins hold when the initial value words
  are the initial hash value and the message words carry the padding bytes.
* `padWord`, `padWord_beByte`: the message words of an `L`-byte message padded to `n` blocks.
-/

namespace PanZk.Solana.ShaComplete

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabArx (low)
open Dsig.Compiler.SlabCall (carryWord carryWord_bit)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat shr shrOp shrOp_bit u_bit)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256Chain (pinByteRow byteMaskRow linkByteRow h0L)
open PanZk.Passkey.Sha256ArxChain

set_option autoImplicit false

/-! ## Carry rows -/

theorem maj_row (a b l : Bool) :
    (((a ^^ l) && (b ^^ l)) ^^ (Bool.atLeastTwo a b l ^^ l)) = false := by
  cases a <;> cases b <;> cases l <;> decide

/-- **A carry row holds on its carries.** With a one-bit carry in, the row `carryRow a b cin c`
holds on every trace whose word `c` is the carry word of `a + b + cin` evaluated on that trace. -/
theorem carryRow_complete {a b cin : SlabLin} {c : Nat} {w : Nat → BitVec 64}
    (hci : ∀ i, 0 < i → (cin.eval w).getLsbD i = false)
    (hc : w c = carryWord (a.eval w) (b.eval w) ((cin.eval w).getLsbD 0)) :
    (carryRow a b cin c).Sat w := by
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  rw [hc, carryWord_bit _ _ _ i hi, BitVec.carry_succ]
  cases i with
  | zero =>
    simp only [BitVec.carry_zero, show decide (0 < 1) = true from rfl, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_xor]
    exact maj_row _ _ _
  | succ n =>
    rw [hci (n + 1) (by omega), Bool.xor_false]
    simp only [show decide (n + 1 < 64) = true from by simp; omega,
      show (!decide (n + 1 < 1)) = true from by simp, Bool.true_and, Nat.add_sub_cancel]
    rw [carryWord_bit _ _ _ n (by omega)]
    exact maj_row _ _ _

/-! ## Byte rows -/

theorem testBit_lt_256 (v i : Nat) (hv : v < 256) (hi : 8 ≤ i) : v.testBit i = false := by
  have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  exact Nat.testBit_lt_two_pow (by omega)

theorem shr_byte_bit (w : Nat → BitVec 64) (idx k i : Nat) (hk : k < 4) (hi : i < 8) :
    ((shr idx (8 * (3 - k))).eval w).getLsbD i = (beByte (u (w idx)) k).toBitVec.getLsbD i := by
  rw [shr, eval_shift, shrOp_bit _ (by omega) _ i (by omega), beByte_bit _ k i hk hi,
    u_bit _ _ (by omega), decide_eq_true (show 8 * (3 - k) + i < 32 by omega), Bool.true_and]

/-- **A pin holds on its byte.** -/
theorem pinByteRow_complete {idx k : Nat} {v : UInt8} {w : Nat → BitVec 64} (hk : k < 4)
    (h : beByte (u (w idx)) k = v) : (pinByteRow idx k v).Sat w := by
  show ((shr idx (8 * (3 - k))).eval w &&& (SlabLin.const (BitVec.ofNat 64 255)).eval w) ^^^
    (SlabLin.const (BitVec.ofNat 64 v.toNat)).eval w = 0#64
  rw [eval_const, eval_const]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    decide_eq_true hi, Bool.true_and]
  by_cases h8 : i < 8
  · rw [shr_byte_bit w idx k i hk h8, h, ← BitVec.testBit_toNat]
    have : (255 : Nat).testBit i = true := PanZk.Passkey.Sha256Chain.ff_bit i h8
    rw [this, Bool.and_true]
    simp
  · rw [testBit_lt_256 255 i (by decide) (by omega),
      testBit_lt_256 v.toNat i v.toNat_lt (by omega)]
    simp

/-- **A byte link holds when the two bytes agree.** -/
theorem linkByteRow_complete {ia ka ib kb : Nat} {w : Nat → BitVec 64} (hka : ka < 4) (hkb : kb < 4)
    (h : beByte (u (w ia)) ka = beByte (u (w ib)) kb) : (linkByteRow ia ka ib kb).Sat w := by
  show (((shr ia (8 * (3 - ka))).xor (shr ib (8 * (3 - kb)))).eval w &&&
    (SlabLin.const (BitVec.ofNat 64 255)).eval w) ^^^ SlabLin.zero.eval w = 0#64
  rw [eval_const, eval_zero, eval_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    decide_eq_true hi, Bool.true_and]
  by_cases h8 : i < 8
  · rw [shr_byte_bit w ia ka i hka h8, shr_byte_bit w ib kb i hkb h8, h]
    simp
  · rw [testBit_lt_256 255 i (by decide) (by omega)]
    simp

/-! ## SHA-256 compression instances -/

theorem low32_eq (w : Nat → BitVec 64) (i : Nat) : low 32 w i = (u (w i)).toBitVec := rfl

/-- **One compression holds on its output.** -/
theorem shaInst_complete (w : Nat → BitVec 64) (hv mw : Nat → Nat) (ob : Nat)
    (hout : ∀ i, i < 8 → u (w (ob + i)) =
      (sha256Compress (Vector.ofFn fun i : Fin 8 => u (w (hv i.val)))
        (Vector.ofFn fun j : Fin 16 => u (w (mw j.val))))[i]!) :
    ShaSat w (inst hv mw ob) := by
  let H : Vector UInt32 8 := Vector.ofFn fun i => u (w (hv i.val))
  let M : Vector UInt32 16 := Vector.ofFn fun j => u (w (mw j.val))
  have hin : (inst hv mw ob).1.map (low 32 w) =
      H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec := by
    apply List.ext_getElem (by simp [inst])
    intro k k1 k2
    simp only [inst, List.map_append, List.map_map] at k1 ⊢
    by_cases k8 : k < 8
    · rw [List.getElem_append_left (by simpa using k8), List.getElem_append_left (by simpa using k8)]
      simp [H, low32_eq]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [M, low32_eq]
  unfold ShaSat
  rw [hin, Dsig.Curves.Sha256Arx.prog_eval]
  apply List.ext_getElem (by simp [inst])
  intro i i1 i2
  have hi : i < 8 := by simpa [inst] using i1
  simp only [inst, List.getElem_map, List.getElem_range, low32_eq, Vector.getElem_toList]
  rw [hout i hi]
  simp [hi, H, M]

/-- **A chain of compressions holds on the compression function folded over its blocks.** -/
theorem chainInsts_complete (w : Nat → BitVec 64) : ∀ (n : Nat) (hv mw : Nat → Nat) (ob : Nat)
    (H : Vector UInt32 8), (∀ i, i < 8 → u (w (hv i)) = H[i]!) →
    (∀ k, k < n → ∀ i, i < 8 → u (w (ob + 8 * k + i)) = (iterW (fun j => u (w (mw j))) (k + 1) H)[i]!) →
    ∀ x ∈ chainInsts hv mw ob n, ShaSat w x
  | 0, _, _, _, _, _, _ => fun _ hx => nomatch hx
  | n + 1, hv, mw, ob, H, hH, hout => by
    have hH' : (Vector.ofFn fun i : Fin 8 => u (w (hv i.val))) = H := by
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_ofFn]
      rw [hH i hi]
      simp [hi]
    let H' := sha256Compress H (Vector.ofFn fun j : Fin 16 => u (w (mw j.val)))
    have first : ∀ i, i < 8 → u (w (ob + i)) = H'[i]! := by
      intro i hi
      have := hout 0 (by omega) i hi
      simpa [iterW] using this
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact shaInst_complete w hv mw ob (fun i hi => by rw [hH', first i hi])
    · refine chainInsts_complete w n (ob + ·) (fun j => mw (16 + j)) (ob + 8) H' first ?_ x hx
      intro k hk i hi
      have := hout (k + 1) (by omega) i hi
      rw [show ob + 8 * (k + 1) + i = ob + 8 + 8 * k + i by omega] at this
      rw [this]
      rfl

/-! ## Initial value and padding pins -/

/-- **The pins of a hash hold** when the initial value words hold the initial hash value and
the message words hold the padding bytes. -/
theorem hashRows_complete (w : Nat → BitVec 64) (hv mw : Nat → Nat) (L n : Nat)
    (hiv : ∀ i, i < 8 → w (hv i) = BitVec.ofNat 64 (vget shaH0 i).toNat)
    (hpad : ∀ p, L ≤ p → p < 64 * n → beByte (u (w (mw (p / 4)))) (p % 4) = padByte L n p) :
    ∀ r ∈ hashRows hv mw L n, r.Sat w := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    rw [eqLin_sat_iff, eval_word, h0L, eval_const, hiv i (List.mem_range.1 hi)]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    have hq := List.mem_range.1 hq
    exact pinByteRow_complete (Nat.mod_lt _ (by decide)) (hpad (L + q) (by omega) (by omega))

/-! ## The message words of a padded message -/

/-- Byte `p` of the message `m` of `L` bytes padded to `n` blocks. -/
def padded (m : List UInt8) (L n p : Nat) : UInt8 := if p < L then m.getD p 0 else padByte L n p

/-- The big-endian 32-bit word of bytes `4 j .. 4 j + 3` of `g`. -/
def wordAt (g : Nat → UInt8) (j : Nat) : UInt32 :=
  UInt32.ofNat ((((g (4 * j)).toNat * 256 + (g (4 * j + 1)).toNat) * 256 + (g (4 * j + 2)).toNat) * 256 +
    (g (4 * j + 3)).toNat)

theorem wordAt_beByte (g : Nat → UInt8) (j k : Nat) (hk : k < 4) :
    beByte (wordAt g j) k = g (4 * j + k) := by
  have a := (g (4 * j)).toNat_lt
  have b := (g (4 * j + 1)).toNat_lt
  have c := (g (4 * j + 2)).toNat_lt
  have d := (g (4 * j + 3)).toNat_lt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    apply UInt8.toNat_inj.1 <;>
    simp only [beByte, wordAt, UInt8.toNat_ofNat', UInt32.toNat_ofNat', Nat.add_zero, Nat.reducePow] <;>
    omega

/-- Message word `j` of `m` padded. -/
def padWord (m : List UInt8) (L n j : Nat) : UInt32 := wordAt (padded m L n) j

theorem padWord_beByte (m : List UInt8) (L n p : Nat) :
    beByte (padWord m L n (p / 4)) (p % 4) = padded m L n p := by
  rw [padWord, wordAt_beByte _ _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- The stream of the padded words is the message, then the padding. -/
theorem stream_padWord_take (m : List UInt8) (L n : Nat) (hm : m.length = L) (hL : L ≤ 64 * n)
    (f : Nat → UInt32) (hf : ∀ j, j < 16 * n → f j = padWord m L n j) :
    (stream f (16 * n)).take L = m := by
  apply list_ext_getD (by rw [List.length_take, length_stream]; omega)
  intro p hp
  rw [List.length_take, length_stream] at hp
  rw [getD_take _ _ _ (by omega), stream_getD _ _ p (by omega), hf _ (by omega), padWord_beByte,
    padded, if_pos (by omega)]

/-- The word value a trace holds for a 32-bit value: zero above bit 31. -/
def ofU (x : UInt32) : BitVec 64 := BitVec.ofNat 64 x.toNat

theorem u_ofU (x : UInt32) : u (ofU x) = x := by
  rw [ofU, u_ofNat, UInt32.ofNat_toNat]

#assert_std_axioms carryRow_complete pinByteRow_complete linkByteRow_complete shaInst_complete
  chainInsts_complete hashRows_complete padWord_beByte stream_padWord_take

end PanZk.Solana.ShaComplete
