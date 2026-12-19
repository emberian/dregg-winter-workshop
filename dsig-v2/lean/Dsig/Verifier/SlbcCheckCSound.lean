import Dsig.Verifier.SlbcCheckC
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms
import Dsig.Compiler.SlabCallKeccak
import Dsig.Compiler.SlabCallArx
import Dsig.Compiler.ArxReloc
import Dsig.Compiler.SlabSum

/-! # The compiled witness check decides `SlabCircuit.Sat`

`Dsig.Verifier.SlbcCheckC.check` reads a circuit's `SLBC` bytes a byte at a time and evaluates
its rows on a witness. Here it runs at a model instance (`Model`, `M`): the bytes are a list, the
witness a function `Nat → BitVec 64` and the public words a list, read as the C caller's
`sc_byte`, `sc_wit` and `sc_pub` read them (zero past the end).

`check_iff_sat4`: for a circuit `c` with sum rows `sums` (`SLBC` v4 when there are any, written by
`Dsig.Compiler.SlabSum.encodeSlbc4`; otherwise v1, or v2 with uniform row blocks; lookup tables,
reads and blocks' template reads included), every count and index within the format (`FitsU32`,
`SumFits`) and every table well formed (`ShoutTableDecl.WF`: a witness slice lies inside the
witness), `check` on the bytes `specBytes4 c sums` with their length and the public word count
answers `true` exactly when `c.Sat pub w` and every sum row holds modulo `2^320 - 1`
(`SumRow.Sat 320`). `check_iff_sat` is the case without sum rows on `specBytes c`;
`check_encode_iff_sat` and `check_encode_iff_sat4` are the same for the encoders' bytes; all three
are cases of `checkAt_iff`, the same for the bytes of a circuit standing at any offset of a byte
string.

`checkSlcl_iff`: for a call circuit (`Dsig.Compiler.SlabCall.Circuit`, its `SLCL` bytes
`slclBytes c`) whose call blocks are of the kinds `ks` names (`CallKind`: `keccakFCo`,
`arxCo w p` or `arxCoPacked p`) within the format (`KindsFit`), `checkSlcl` accepts exactly when
`c.Sat pub w` and the witness carries every add-rotate-xor instance's registers after the base
circuit's `numWords` words (`AdvBlocks`). The base circuit is checked in place (`checkAt_iff` at
offset 12); a `Keccak-f[1600]` instance's 25 output words are the permutation
(`Dsig.Compiler.SlabKeccak.keccakF`) of its 25 input words (`kround_ok`: one lane of one round is
`keccakRoundBV`; `kperm_ok`: the rounds and the output comparison); an add-rotate-xor instance's
advice words are the registers `Arx.evalOps` writes (`at_opVal`: an op in place is `evalOp` of the
registers before it; `at_arxOps`) and its output words the program's outputs (`at_arxInst0` for
`arx`; `at_arxInst1` for `arx2`, two 32-bit values a word); `at_arxFams`, `callsGo_step` and
`at_calls` carry this over the bytes with the advice cursor. `checkSlcl_complete`: for a
well-formed call circuit (`Circuit.WF`) satisfied by `w`, `checkSlcl` accepts `advWit ks c w`, which
is `w` on the circuit's words and every add-rotate-xor instance's registers after them.

The route: each shift operation's scalar code is its `SlabShiftOp.eval` (`sll_ok` .. `rsm_ok`;
the run mask through `maskGo_bit`), the high word of a product is the product's quotient by
`2^64` (`mulHi_ok`), the reads at a position whose bytes are known give the encoded values
(`at_u32`, `at_u64`, `at_op`, `at_terms`, `at_lin`), and each section's loop gives the position
after the section exactly when its rows hold and `bad` otherwise (`at_and`, `at_mul`, `at_pub`,
`at_reads`, `at_blocks`). A read finds its table by skipping the tables before it (`at_tabAt`) and
reads component `j` of entry `idx` from the table's body or the witness slice (`at_entry`). A
block's instance reads through its references (`at_view`), and `SlabGadgets.sat_iff_blocks` turns
the unrolled rows and reads into rows and reads on that view. A sum row's sides are residues of five
limbs: `addM_ok` (addition with the carry out of the top limb added back at limb `0`), `mar_ok`
(`a * 2^64 + x * w`, a rotation and two additions), `horner_ok` (Horner's rule over a run's or a
weight's words), `mask_sum` (a run's masked words add up to `BitRun.val`), `eqM_ok` (two residues
congruent exactly when equal or `0` and `2^320 - 1`), then `at_prod`, `at_linT`, `at_prodsGo`, `at_linsGo`,
`at_sumOne` and `at_sums` over the bytes.
-/

namespace Dsig.Verifier.SlbcCheckCSound

open Dsig.Verifier.SlbcCheckC Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## The shift operations -/
theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]
theorem dite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a : c → α) (b : ¬c → α) : dite c a b = b h := by simp [h]

theorem amt64 (u : UInt64) (hu : u.toNat < 64) : u.toBitVec % 64 = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simp; omega

theorem amt32 (u : UInt32) (hu : u.toNat < 32) : u.toBitVec % 32 = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simp; omega

theorem shl64 (x u : UInt64) (hu : u.toNat < 64) : (x <<< u).toBitVec = x.toBitVec <<< u.toNat := by
  rw [UInt64.toBitVec_shiftLeft, amt64 u hu, BitVec.shiftLeft_eq']; rfl

theorem shr64 (x u : UInt64) (hu : u.toNat < 64) : (x >>> u).toBitVec = x.toBitVec >>> u.toNat := by
  rw [UInt64.toBitVec_shiftRight, amt64 u hu, BitVec.ushiftRight_eq']; rfl

theorem shl32 (x u : UInt32) (hu : u.toNat < 32) : (x <<< u).toBitVec = x.toBitVec <<< u.toNat := by
  rw [UInt32.toBitVec_shiftLeft, amt32 u hu, BitVec.shiftLeft_eq']; rfl

theorem shr32 (x u : UInt32) (hu : u.toNat < 32) : (x >>> u).toBitVec = x.toBitVec >>> u.toNat := by
  rw [UInt32.toBitVec_shiftRight, amt32 u hu, BitVec.ushiftRight_eq']; rfl

theorem u8nat (s : UInt8) : s.toUInt64.toNat = s.toNat := by simp

theorem u8lt64 (s : UInt8) : s.toUInt64 < 64 ↔ s.toNat < 64 := by rw [UInt64.lt_iff_toNat_lt]; simp
theorem u8lt63 (s : UInt8) : s.toUInt64 < 63 ↔ s.toNat < 63 := by rw [UInt64.lt_iff_toNat_lt]; simp
theorem u8lt32 (s : UInt8) : s.toUInt64 < 32 ↔ s.toNat < 32 := by rw [UInt64.lt_iff_toNat_lt]; simp

theorem sll_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 64 then x <<< s.toUInt64 else 0).toBitVec = (SlabShiftOp.sll s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 64
  · rw [ite_t ((u8lt64 s).2 h), ite_f (by omega), shl64 _ _ (by rw [u8nat]; exact h), u8nat]
  · rw [ite_f (fun h' => h ((u8lt64 s).1 h')), ite_t (by omega)]; rfl

theorem srl_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 64 then x >>> s.toUInt64 else 0).toBitVec = (SlabShiftOp.srl s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 64
  · rw [ite_t ((u8lt64 s).2 h), ite_f (by omega), shr64 _ _ (by rw [u8nat]; exact h), u8nat]
  · rw [ite_f (fun h' => h ((u8lt64 s).1 h')), ite_t (by omega)]; rfl

theorem sar_gen (x u : UInt64) (hu : u.toNat < 64) : (sar x u).toBitVec = x.toBitVec.sshiftRight u.toNat := by
  unfold sar
  by_cases hm : x ≥ 0x8000000000000000
  · have hmsb : x.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]; simp; have := UInt64.le_iff_toNat_le.1 hm; simpa using this
    rw [ite_t hm, BitVec.sshiftRight_eq_of_msb_true hmsb, UInt64.toBitVec_not, shr64 _ _ hu, UInt64.toBitVec_not]
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]; simp
      have : ¬ (9223372036854775808 : UInt64).toNat ≤ x.toNat := fun h' => hm (UInt64.le_iff_toNat_le.2 h')
      simp at this; omega
    rw [ite_f hm, BitVec.sshiftRight_eq_of_msb_false hmsb, shr64 _ _ hu]

theorem sar_ok (x : UInt64) (s : UInt8) :
    (sar x (if s.toUInt64 < 63 then s.toUInt64 else 63)).toBitVec = (SlabShiftOp.sar s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 63
  · rw [ite_t ((u8lt63 s).2 h), sar_gen _ _ (by rw [u8nat]; omega), u8nat, Nat.min_eq_left (by omega)]
  · rw [ite_f (fun h' => h ((u8lt63 s).1 h')), sar_gen _ _ (by decide), Nat.min_eq_right (by omega)]; rfl

theorem rot_gen (x u : UInt64) (hu : u.toNat < 64) : (rotr64 x u).toBitVec = x.toBitVec.rotateRight u.toNat := by
  unfold rotr64
  by_cases h0 : u = 0
  · subst h0; simp [BitVec.rotateRight_def]
  · have hu0 : u.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
    have hb : (u == 0) = false := by simpa using h0
    have hsub : (64 - u).toNat = 64 - u.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
    rw [hb]; simp only [Bool.false_eq_true, ite_false]
    rw [UInt64.toBitVec_or, shr64 _ _ hu, shl64 _ _ (by rw [hsub]; omega), hsub, BitVec.rotateRight_def,
      Nat.mod_eq_of_lt hu]

theorem rotr64_ok (x : UInt64) (s : UInt8) :
    (rotr64 x (s.toUInt64 % 64)).toBitVec = (SlabShiftOp.rotr64 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  rw [rot_gen _ _ (by rw [UInt64.toNat_mod]; simp; omega), UInt64.toNat_mod]; simp

theorem rot32_gen (a u : UInt32) (hu : u.toNat < 32) : (rotr32w a u).toBitVec = a.toBitVec.rotateRight u.toNat := by
  unfold rotr32w
  by_cases h0 : u = 0
  · subst h0; simp [BitVec.rotateRight_def]
  · have hu0 : u.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.1 (by simpa using e))
    have hb : (u == 0) = false := by simpa using h0
    have hsub : (32 - u).toNat = 32 - u.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; rfl
    rw [hb]; simp only [Bool.false_eq_true, ite_false]
    rw [UInt32.toBitVec_or, shr32 _ _ hu, shl32 _ _ (by rw [hsub]; omega), hsub, BitVec.rotateRight_def,
      Nat.mod_eq_of_lt hu]

theorem halves_ok (hi lo : UInt32) : (halves hi lo).toBitVec = hi.toBitVec ++ lo.toBitVec := by
  unfold halves
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_or, shl64 _ _ (by decide), BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_append,
    UInt32.toBitVec_toUInt64, UInt32.toBitVec_toUInt64]
  simp [BitVec.toNat_setWidth]
  have h1 := hi.toNat_lt; have h2 := lo.toNat_lt
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
    calc hi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
      _ = 2 ^ 64 := by decide)]

theorem lo_half (x : UInt64) : x.toUInt32.toBitVec = BitVec.extractLsb' 0 32 x.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']

theorem hi_half (x : UInt64) : (x >>> 32).toUInt32.toBitVec = BitVec.extractLsb' 32 32 x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_toUInt32, shr64 _ _ (by decide)]
  simp [BitVec.extractLsb', BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]

theorem rotr32_ok (x : UInt64) (s : UInt8) :
    (rotr32 x (s.toUInt64 % 32).toUInt32).toBitVec = (SlabShiftOp.rotr32 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  have hu : ((s.toUInt64 % 32).toUInt32).toNat = s.toNat % 32 := by simp [UInt64.toNat_mod]; omega
  unfold rotr32
  rw [halves_ok, rot32_gen _ _ (by omega), rot32_gen _ _ (by omega), hu, hi_half, lo_half]
  rfl

theorem sll32_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 32 then sll32 x s.toUInt64.toUInt32 else 0).toBitVec = (SlabShiftOp.sll32 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 32
  · have hu : s.toUInt64.toUInt32.toNat = s.toNat := by simp <;> omega
    rw [ite_t ((u8lt32 s).2 h), ite_f (by omega)]
    unfold sll32
    rw [halves_ok, shl32 _ _ (by omega), shl32 _ _ (by omega), hu, hi_half, lo_half]
    rfl
  · rw [ite_f (fun h' => h ((u8lt32 s).1 h')), ite_t (by omega)]; rfl

theorem srl32_ok (x : UInt64) (s : UInt8) :
    (if s.toUInt64 < 32 then srl32 x s.toUInt64.toUInt32 else 0).toBitVec = (SlabShiftOp.srl32 s).eval x.toBitVec := by
  simp only [SlabShiftOp.eval]
  by_cases h : s.toNat < 32
  · have hu : s.toUInt64.toUInt32.toNat = s.toNat := by simp <;> omega
    rw [ite_t ((u8lt32 s).2 h), ite_f (by omega)]
    unfold srl32
    rw [halves_ok, shr32 _ _ (by omega), shr32 _ _ (by omega), hu, hi_half, lo_half]
    rfl
  · rw [ite_f (fun h' => h ((u8lt32 s).1 h')), ite_t (by omega)]; rfl


/-! ## The run mask -/

theorem pow_k (k : UInt64) (hk : k.toNat < 7) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 := by omega
  have e : k = UInt64.ofNat k.toNat := by simp
  rcases this with h | h | h | h | h | h | h <;> rw [e, h] <;> rfl

theorem cond_nat (k st l i : UInt64) (hk : k.toNat < 7) (hs : st.toNat < 64) (hi : i.toNat < 64) :
    ((i + 64 - st) % ((1 : UInt64) <<< k) ≤ l) ↔ ((i.toNat + 64 - st.toNat) % 2 ^ k.toNat ≤ l.toNat) := by
  have h2 : (i + 64 - st).toNat = i.toNat + 64 - st.toNat := by
    have ha : (i + 64).toNat = i.toNat + 64 := by rw [UInt64.toNat_add]; simp; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha]; omega), ha]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, pow_k k hk, h2]

theorem bit_one_shl (i : UInt64) (hi : i.toNat < 64) (j : Nat) :
    ((1 : UInt64) <<< i).toBitVec.getLsbD j = decide (j = i.toNat) := by
  rw [UInt64.toBitVec_shiftLeft]
  have e : (i.toBitVec % 64).toNat = i.toNat := by
    rw [BitVec.toNat_umod]; simp; omega
  rw [BitVec.shiftLeft_eq', e]
  simp [BitVec.getLsbD_shiftLeft]
  by_cases hj : j = i.toNat
  · subst hj; simp; omega
  · simp [hj]; intro h1 h2; omega

theorem maskGo_bit (k st l : UInt64) (hk : k.toNat < 7) (hs : st.toNat < 64) :
    ∀ (i acc : UInt64), (∀ j, i.toNat ≤ j → acc.toBitVec.getLsbD j = false) →
    ∀ j, j < 64 → (maskGo k st l i acc).toBitVec.getLsbD j =
      if j < i.toNat then acc.toBitVec.getLsbD j else decide ((j + 64 - st.toNat) % 2 ^ k.toNat ≤ l.toNat) := by
  intro i acc
  fun_induction maskGo k st l i acc with
  | case1 i acc h ih =>
    simp only [dite_eq_ite] at ih
    intro hacc j hj
    have hi : i.toNat < 64 := UInt64.lt_iff_toNat_lt.1 h
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hc := cond_nat k st l i hk hs hi
    rw [hi1] at ih
    by_cases hcond : (i + 64 - st) % ((1 : UInt64) <<< k) ≤ l
    · simp only [hcond, ite_true] at ih ⊢
      rw [ih (fun j' hj' => by
        rw [UInt64.toBitVec_or, BitVec.getLsbD_or, hacc j' (by omega), bit_one_shl i hi]; simp; omega) j hj]
      rw [UInt64.toBitVec_or, BitVec.getLsbD_or, bit_one_shl i hi]
      by_cases hji : j < i.toNat
      · simp [hji, show j < i.toNat + 1 by omega]; omega
      · by_cases hje : j = i.toNat
        · subst hje; simp [hacc _ (Nat.le_refl _)]; exact hc.1 hcond
        · simp [hji, show ¬ j < i.toNat + 1 by omega]
    · simp only [hcond, ite_false] at ih ⊢
      rw [ih (fun j' hj' => hacc j' (by omega)) j hj]
      by_cases hji : j < i.toNat
      · simp [hji, show j < i.toNat + 1 by omega]
      · by_cases hje : j = i.toNat
        · subst hje; simp [hacc _ (Nat.le_refl _)]; exact Nat.lt_of_not_le (fun h' => hcond (hc.2 h'))
        · simp [hji, show ¬ j < i.toNat + 1 by omega]
  | case2 i acc h =>
    intro hacc j hj
    have hi : 64 ≤ i.toNat := by
      have := UInt64.not_lt.1 h; rw [UInt64.le_iff_toNat_le] at this; simpa using this
    simp [show j < i.toNat by omega]


/-! ## Bytes and products -/

theorem u8_u64 (b : UInt8) : b.toUInt64 % 256 = b.toUInt64 := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_mod]; simp

theorem ofNat_byte (v : Nat) : (UInt8.ofNat v).toUInt64 = UInt64.ofNat (v % 256) := by
  apply UInt64.toNat_inj.1; simp; omega

theorem u32_combine (v : Nat) (hv : v < 2 ^ 32) :
    UInt64.ofNat (v % 256) + UInt64.ofNat (v / 256 % 256) * 256 + UInt64.ofNat (v / 65536 % 256) * 65536
      + UInt64.ofNat (v / 16777216 % 256) * 16777216 = UInt64.ofNat v := by
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  simp; omega
theorem lo32 (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; simp
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem hi32 (a : UInt64) : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem mul_small (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  calc x.toNat * y.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 64 := by decide

theorem prod_le (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y ≤ 18446744065119617025 :=
  calc x * y ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
    _ = 18446744065119617025 := by decide

theorem add_nat (x y : UInt64) (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem mulHi_ok (a b : UInt64) : (mulHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold mulHi; dsimp only
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hA0 := lo32 a; have hA1 := hi32 a; have hB0 := lo32 b; have hB1 := hi32 b
  have l0 : (a &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by rw [hA0]; omega
  have l1 : (a >>> 32).toNat < 2 ^ 32 := by rw [hA1]; omega
  have l2 : (b &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by rw [hB0]; omega
  have l3 : (b >>> 32).toNat < 2 ^ 32 := by rw [hB1]; omega
  have e00 := mul_small _ _ l0 l2
  have e01 := mul_small _ _ l0 l3
  have e10 := mul_small _ _ l1 l2
  have e11 := mul_small _ _ l1 l3
  generalize a &&& 0xFFFFFFFF = a0 at *
  generalize a >>> 32 = a1 at *
  generalize b &&& 0xFFFFFFFF = b0 at *
  generalize b >>> 32 = b1 at *
  have q00 := prod_le _ _ l0 l2; have q01 := prod_le _ _ l0 l3
  have q10 := prod_le _ _ l1 l2; have q11 := prod_le _ _ l1 l3
  have hab : a.toNat * b.toNat = a1.toNat * b1.toNat * 2 ^ 64 + (a0.toNat * b1.toNat + a1.toNat * b0.toNat) * 2 ^ 32
      + a0.toNat * b0.toNat := by
    have ea : a.toNat = a1.toNat * 2 ^ 32 + a0.toNat := by omega
    have eb : b.toNat = b1.toNat * 2 ^ 32 + b0.toNat := by omega
    rw [ea, eb]; grind
  generalize a0 * b0 = p00 at *
  generalize a0 * b1 = p01 at *
  generalize a1 * b0 = p10 at *
  generalize a1 * b1 = p11 at *
  generalize a0.toNat * b0.toNat = P00 at *
  generalize a0.toNat * b1.toNat = P01 at *
  generalize a1.toNat * b0.toNat = P10 at *
  generalize a1.toNat * b1.toNat = P11 at *
  have hm1 := hi32 p00; have hm2 := lo32 p01; have hm3 := lo32 p10
  have s1 : ((p00 >>> 32) + (p01 &&& 0xFFFFFFFF)).toNat = P00 / 2 ^ 32 + P01 % 2 ^ 32 :=
    by rw [add_nat (p00 >>> 32) (p01 &&& 0xFFFFFFFF) (by omega)]; omega
  have hmid : ((p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)).toNat = P00 / 2 ^ 32 + P01 % 2 ^ 32 + P10 % 2 ^ 32 := by
    rw [add_nat _ (p10 &&& 0xFFFFFFFF) (by rw [s1]; omega), s1]; omega
  generalize (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF) = mid at *
  have hx1 := hi32 p01; have hx2 := hi32 p10; have hx3 := hi32 mid
  have t1 : (p11 + (p01 >>> 32)).toNat = P11 + P01 / 2 ^ 32 := by
    rw [add_nat p11 (p01 >>> 32) (by omega)]; omega
  have t2 : (p11 + (p01 >>> 32) + (p10 >>> 32)).toNat = P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 := by
    rw [add_nat (p11 + (p01 >>> 32)) (p10 >>> 32) (by omega)]; omega
  rw [add_nat (p11 + (p01 >>> 32) + (p10 >>> 32)) (mid >>> 32) (by omega)]
  omega

/-! ## The rsm operation -/

theorem fin_u64 {n : Nat} (hn : n ≤ 256) (v : Fin n) : (UInt8.ofNat v.val).toUInt64.toNat = v.val := by
  simp; omega

theorem mask_ok (m : MaskCode) :
    (maskGo (UInt8.ofNat m.k.val).toUInt64 (UInt8.ofNat m.start.val).toUInt64 (UInt8.ofNat m.lenm1.val).toUInt64 0 0).toBitVec
      = m.bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [maskGo_bit _ _ _ (by rw [fin_u64 (by omega)]; exact m.k.isLt) (by rw [fin_u64 (by omega)]; exact m.start.isLt)
    0 0 (by simp) j hj, MaskCode.getLsbD_bits]
  simp only [fin_u64 (show 7 ≤ 256 by omega), fin_u64 (show 64 ≤ 256 by omega)]
  simp [MaskCode.bit, MaskCode.period, hj]
  exact decide_eq_decide.mpr Iff.rfl

theorem rsm_ok (x : UInt64) (r a : Fin 64) (m : MaskCode) :
    (rsm x (UInt8.ofNat r.val).toUInt64 (UInt8.ofNat a.val).toUInt64 (UInt8.ofNat m.k.val).toUInt64
      (UInt8.ofNat m.start.val).toUInt64 (UInt8.ofNat m.lenm1.val).toUInt64).toBitVec
      = (SlabShiftOp.rsm r a m).eval x.toBitVec := by
  simp only [SlabShiftOp.eval, rsm, UInt64.toBitVec_and, mask_ok]
  have hrv : (UInt8.ofNat r.val).toUInt64.toNat = r.val := fin_u64 (by omega) r
  have hav : (UInt8.ofNat a.val).toUInt64.toNat = a.val := fin_u64 (by omega) a
  rw [sar_gen _ _ (by rw [hav]; exact a.isLt), rot_gen _ _ (by rw [hrv]; exact r.isLt), hrv, hav]

/-! ## The model -/

/-- A run of the check on a list of bytes, a witness and public words. -/
structure Model where
  bytes : List UInt8
  w : Nat → BitVec 64
  pub : List (BitVec 64)

/-- The evaluation of a model. -/
def M (_ : Model) : Type := Unit

instance instM (m : Model) : Src (M m) :=
  ⟨fun p => (m.bytes.getD p.toNat 0).toUInt64, fun i => UInt64.ofBitVec (m.w i.toNat),
    fun k => UInt64.ofBitVec (m.pub.getD k.toNat 0)⟩

/-- The bytes `l` stand at position `p`. -/
def At (m : Model) (p : UInt64) (l : List UInt8) : Prop :=
  ∃ pre rest, m.bytes = pre ++ (l ++ rest) ∧ pre.length = p.toNat

theorem pos_add (p c : UInt64) (n : Nat) (hc : c.toNat = n) (h : p.toNat + n < 2 ^ 64) :
    (p + c).toNat = p.toNat + n := by
  rw [UInt64.toNat_add, hc, Nat.mod_eq_of_lt h]

section model

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem at_len {p : UInt64} {l : List UInt8} (h : At m p l) : p.toNat + l.length ≤ m.bytes.length := by
  obtain ⟨pre, rest, h, hp⟩ := h
  have := congrArg List.length h
  simp at this; omega

omit hb in
theorem at_split {p : UInt64} {l1 l2 : List UInt8} (h : At m p (l1 ++ l2)) :
    At m p l1 ∧ ∀ q : UInt64, q.toNat = p.toNat + l1.length → At m q l2 := by
  obtain ⟨pre, rest, h, hp⟩ := h
  refine ⟨⟨pre, l2 ++ rest, by simp [h], hp⟩, fun q hq => ⟨pre ++ l1, rest, by simp [h], by simp [hp, hq]⟩⟩

omit hb in
theorem at_byte {p : UInt64} {b : UInt8} {l : List UInt8} (h : At m p (b :: l)) : byte (M m) p = b.toUInt64 := by
  obtain ⟨pre, rest, h, hp⟩ := h
  have hg : m.bytes.getD p.toNat 0 = b := by
    rw [h, ← hp]; simp [List.getD_eq_getElem?_getD]
  show (m.bytes.getD p.toNat 0).toUInt64 % 256 = b.toUInt64
  rw [hg, u8_u64]

theorem at_u32 {p : UInt64} {v : Nat} {l : List UInt8} (hv : v < 2 ^ 32) (h : At m p (u32Bytes v ++ l)) :
    u32At (M m) p = UInt64.ofNat v := by
  have hl := at_len m h
  simp [u32Bytes] at hl
  have hb0 : At m p ([UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256),
      UInt8.ofNat (v / 16777216 % 256)] ++ l) := by simpa [u32Bytes] using h
  have e1 := pos_add p 1 1 rfl (by omega)
  have e2 := pos_add p 2 2 rfl (by omega)
  have e3 := pos_add p 3 3 rfl (by omega)
  have a1 := (at_split m (l1 := [UInt8.ofNat (v % 256)]) hb0).2 (p + 1) (by simp [e1])
  have a2 := (at_split m (l1 := [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256)]) hb0).2 (p + 2) (by simp [e2])
  have a3 := (at_split m (l1 := [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256)])
    hb0).2 (p + 3) (by simp [e3])
  unfold u32At
  rw [at_byte m hb0, at_byte m a1, at_byte m a2, at_byte m a3]
  simp only [ofNat_byte, Nat.mod_mod]
  exact u32_combine v hv

end model

theorem ofBV_of (u : UInt64) (b : BitVec 64) (h : u.toBitVec = b) : u = UInt64.ofBitVec b := by
  apply UInt64.toBitVec_inj.1; simpa using h

theorem u64_combine (c : BitVec 64) :
    UInt64.ofNat (c.toNat % 4294967296) + UInt64.ofNat (c.toNat / 4294967296) * 4294967296 = UInt64.ofBitVec c := by
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  have := c.isLt
  simp; omega

section model2

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem at_nth {q : UInt64} {l : List UInt8} (h : At m q l) (i : Nat) (hi : i < l.length) (r : UInt64)
    (hr : r.toNat = q.toNat + i) : byte (M m) r = l[i].toUInt64 := by
  have hs := (at_split m (l1 := l.take i) (l2 := l.drop i) (by simpa using h)).2 r (by simp; omega)
  have e : l.drop i = l[i] :: l.drop (i + 1) := by simp
  rw [e] at hs
  exact at_byte m hs

theorem at_u64 {p : UInt64} {c : BitVec 64} {l : List UInt8} (h : At m p (u64Bytes c ++ l)) :
    u64At (M m) p = UInt64.ofBitVec c := by
  have hl := at_len m h
  simp [u64Bytes, u32Bytes] at hl
  unfold u64At
  have hc := c.isLt
  rw [at_u32 m hb (v := c.toNat % 4294967296) (l := u32Bytes (c.toNat / 4294967296) ++ l) (by omega)
    (by simpa [u64Bytes] using h)]
  have h2 := (at_split m (l1 := u32Bytes (c.toNat % 4294967296)) (by simpa [u64Bytes] using h)).2 (p + 4)
    (by rw [pos_add p 4 4 rfl (by omega)]; simp [u32Bytes])
  rw [at_u32 m hb (by omega) h2]
  exact u64_combine c

theorem at_op {q : UInt64} {op : SlabShiftOp} {l : List UInt8} (h : At m q (op.bytes ++ l)) (x : UInt64) :
    opEval (M m) q x = UInt64.ofBitVec (op.eval x.toBitVec) ∧ (opLen (M m) q).toNat = op.bytes.length := by
  have hl := at_len m h
  have b0 := at_nth m h 0 (by cases op <;> simp [SlabShiftOp.bytes]) q (by simp)
  have b1 := at_nth m h 1 (by cases op <;> simp [SlabShiftOp.bytes]) (q + 1)
    (pos_add q 1 1 rfl (by cases op <;> simp [SlabShiftOp.bytes] at hl <;> omega))
  cases op with
  | id =>
    simp [SlabShiftOp.bytes] at b0
    simp [opEval, opLen, b0, SlabShiftOp.eval, SlabShiftOp.bytes]
  | sll s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using sll_ok x s)
  | srl s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using srl_ok x s)
  | sar s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using sar_ok x s)
  | rotr32 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using rotr32_ok x s)
  | rotr64 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using rotr64_ok x s)
  | sll32 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using sll32_ok x s)
  | srl32 s =>
    simp [SlabShiftOp.bytes] at b0 b1
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1]
    exact ofBV_of _ _ (by simpa using srl32_ok x s)
  | rsm r a mc =>
    simp [SlabShiftOp.bytes] at hl
    have b2 := at_nth m h 2 (by simp [SlabShiftOp.bytes]) (q + 2) (pos_add q 2 2 rfl (by omega))
    have b3 := at_nth m h 3 (by simp [SlabShiftOp.bytes]) (q + 3) (pos_add q 3 3 rfl (by omega))
    have b4 := at_nth m h 4 (by simp [SlabShiftOp.bytes]) (q + 4) (pos_add q 4 4 rfl (by omega))
    have b5 := at_nth m h 5 (by simp [SlabShiftOp.bytes]) (q + 5) (pos_add q 5 5 rfl (by omega))
    simp only [SlabShiftOp.bytes, List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at b0 b1 b2 b3 b4 b5
    refine ⟨?_, by simp [opLen, b0, SlabShiftOp.bytes]⟩
    simp only [opEval, b0, b1, b2, b3, b4, b5]
    simp only [show ((0x80 : UInt8).toUInt64 == 0x80) = true from rfl, ite_true]
    exact ofBV_of _ _ (rsm_ok x r a mc)

end model2

theorem ofNat_succ_ne (n : Nat) (h : n + 1 < 2 ^ 64) : ¬ UInt64.ofNat (n + 1) = 0 := by
  intro e; have := congrArg UInt64.toNat e; simp at this; omega

theorem ofNat_succ_sub (n : Nat) (h : n + 1 < 2 ^ 64) : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega

theorem linGo_zero (C : Type) [Src C] (md rp nr ib r q acc : UInt64) : linGo C md rp nr ib r q acc 0 = acc := by
  rw [linGo]; simp

theorem linSkip_zero (C : Type) [Src C] (q : UInt64) : linSkip C q 0 = q := by
  rw [linSkip]; simp

@[simp] theorem len_u32 (v : Nat) : (u32Bytes v).length = 4 := rfl
@[simp] theorem len_u64 (c : BitVec 64) : (u64Bytes c).length = 8 := rfl

/-- What a term index reads, as a function of the index: `termVal md rp nr ib r` reads `v`. -/
def Reads (C : Type) [Src C] (md rp nr ib r : UInt64) (v : Nat → BitVec 64) : Prop :=
  ∀ k, k < 2 ^ 32 → termVal C md rp nr ib r (UInt64.ofNat k) = UInt64.ofBitVec (v k)

section model3

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_terms (md rp nr ib r : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib r v)
    (ts : List (Nat × SlabShiftOp)) (hts : ∀ t ∈ ts, t.1 < 2 ^ 32) (hn : ts.length < 2 ^ 32) :
    ∀ (q acc : UInt64) (l : List UInt8), At m q (ts.flatMap termBytes ++ l) →
      linGo (M m) md rp nr ib r q acc (UInt64.ofNat ts.length)
          = UInt64.ofBitVec (ts.foldl (fun a t => a ^^^ t.2.eval (v t.1)) acc.toBitVec)
        ∧ (linSkip (M m) q (UInt64.ofNat ts.length)).toNat = q.toNat + (ts.flatMap termBytes).length := by
  induction ts with
  | nil =>
    intro q acc l _
    simp [linGo_zero, linSkip_zero]
  | cons t ts ih =>
    intro q acc l h
    have hl := at_len m h
    simp only [List.flatMap_cons, termBytes, List.length_append, List.append_assoc, len_u32] at h hl
    have ht : t.1 < 2 ^ 32 := hts t (by simp)
    have hu := at_u32 m hb ht h
    have hq4 : (q + 4).toNat = q.toNat + 4 := pos_add q 4 4 rfl (by omega)
    have h4 := (at_split m (l1 := u32Bytes t.1) h).2 (q + 4) (by rw [hq4]; simp [u32Bytes])
    have hop := at_op m hb h4
    have hend : (termEnd (M m) q).toNat = q.toNat + 4 + t.2.bytes.length := by
      unfold termEnd
      rw [pos_add (q + 4) (opLen (M m) (q + 4)) _ (hop 0).2 (by rw [hq4]; omega), hq4]
    have hrest := (at_split m (l1 := t.2.bytes) h4).2 (termEnd (M m) q) (by rw [hend, hq4])
    have hlen : (t :: ts).length = ts.length + 1 := rfl
    have ih' := ih (fun t' ht' => hts t' (by simp [ht'])) (by simp at hn; omega)
    rw [hlen]
    rw [linGo, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      linSkip, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    obtain ⟨g1, g2⟩ := ih' _ (acc ^^^ opEval (M m) (q + 4) (termVal (M m) md rp nr ib r (u32At (M m) q))) l hrest
    refine ⟨?_, ?_⟩
    · rw [g1, List.foldl_cons, UInt64.toBitVec_xor, hu, hv _ ht, (hop _).1]
    · rw [g2]; simp only [List.flatMap_cons, termBytes, List.length_append, len_u32]; omega

theorem at_lin (md rp nr ib r : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib r v)
    (lin : SlabLin) (hf : lin.FitsU32) (p : UInt64) (l : List UInt8) (h : At m p (linBytes lin ++ l)) :
    linVal (M m) md rp nr ib r p = UInt64.ofBitVec (lin.eval v)
      ∧ (linEnd (M m) p).toNat = p.toNat + (linBytes lin).length := by
  have hl := at_len m h
  simp only [linBytes, List.length_append, List.append_assoc, len_u32, len_u64] at h hl
  have hc := at_u64 m hb h
  have hp8 : (p + 8).toNat = p.toNat + 8 := pos_add p 8 8 rfl (by simp at hl; omega)
  have h8 := (at_split m (l1 := u64Bytes lin.constWord) h).2 (p + 8) (by rw [hp8]; simp [u64Bytes, u32Bytes])
  have hn := at_u32 m hb hf.1 h8
  have hp12 : (p + 12).toNat = p.toNat + 12 := pos_add p 12 12 rfl (by simp at hl; omega)
  have h12 := (at_split m (l1 := u32Bytes lin.terms.length) h8).2 (p + 12) (by rw [hp12, hp8]; simp [u32Bytes])
  obtain ⟨g1, g2⟩ := at_terms m hb md rp nr ib r v hv lin.terms hf.2 hf.1 (p + 12) (u64At (M m) p) l h12
  unfold linVal linEnd
  rw [hn, g1, g2, hc, hp12]
  refine ⟨?_, by simp only [linBytes, List.length_append, len_u32, len_u64]; omega⟩
  simp [SlabLin.eval]

end model3

theorem beq_zero_ofBV (x : BitVec 64) : (UInt64.ofBitVec x == 0) = decide (x = 0#64) := by
  by_cases h : x = 0#64
  · subst h; rfl
  · have : ¬ UInt64.ofBitVec x = 0 := fun e => h (by have := congrArg UInt64.toBitVec e; simpa using this)
    simp [h, this]

theorem mul_check (a b lo hi : UInt64) :
    (a * b == lo && mulHi a b == hi) = true ↔ a.toNat * b.toNat = lo.toNat + 2 ^ 64 * hi.toNat := by
  have h1 : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := UInt64.toNat_mul a b
  have h2 := mulHi_ok a b
  have hl := lo.toNat_lt; have hh := hi.toNat_lt
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e1, e2⟩
    have := congrArg UInt64.toNat e1; have := congrArg UInt64.toNat e2
    have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
    omega
  · intro e
    refine ⟨UInt64.toNat_inj.1 ?_, UInt64.toNat_inj.1 ?_⟩ <;> omega

theorem not_bad_of_lt (p : UInt64) (h : p.toNat < 2 ^ 64 - 1) : ¬ p = bad := by
  intro e; rw [e] at h; exact absurd h (by decide)

theorem andGo_zero (C : Type) [Src C] (md rp nr ib rr p : UInt64) (hp : ¬ p = bad) : andGo C md rp nr ib rr p 0 = p := by
  rw [andGo]; simp [hp]

theorem mulGo_zero (C : Type) [Src C] (p : UInt64) (hp : ¬ p = bad) : mulGo C p 0 = p := by
  rw [mulGo]; simp [hp]

theorem mulGo_bad (C : Type) [Src C] (k : UInt64) : mulGo C bad k = bad := by
  rw [mulGo]; simp

@[simp] theorem ofNat_toNat' (p : UInt64) : UInt64.ofNat p.toNat = p := by simp

instance (r : SlabAndRow) (w : Nat → BitVec 64) : Decidable (r.Sat w) := by
  unfold SlabAndRow.Sat; infer_instance

instance (r : SlabMul64Row) (w : Nat → BitVec 64) : Decidable (r.Sat w) := by
  unfold SlabMul64Row.Sat; infer_instance

theorem reads0 (m : Model) : Reads (M m) 0 0 0 0 0 m.w := by
  intro k hk
  show Src.wit (M m) (UInt64.ofNat k) = _
  show UInt64.ofBitVec (m.w (UInt64.ofNat k).toNat) = _
  congr 2; simp; omega

section model4

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem lin3 (md rp nr ib rr : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib rr v) {p : UInt64} {x y z : SlabLin} {l : List UInt8} (hx : x.FitsU32) (hy : y.FitsU32) (hz : z.FitsU32)
    (h : At m p (linBytes x ++ linBytes y ++ linBytes z ++ l)) :
    linVal (M m) md rp nr ib rr p = UInt64.ofBitVec (x.eval v)
      ∧ linVal (M m) md rp nr ib rr (linEnd (M m) p) = UInt64.ofBitVec (y.eval v)
      ∧ linVal (M m) md rp nr ib rr (linEnd (M m) (linEnd (M m) p)) = UInt64.ofBitVec (z.eval v)
      ∧ (linEnd (M m) (linEnd (M m) (linEnd (M m) p))).toNat
          = p.toNat + (linBytes x).length + (linBytes y).length + (linBytes z).length
      ∧ At m (linEnd (M m) (linEnd (M m) (linEnd (M m) p))) l := by
  simp only [List.append_assoc] at h
  obtain ⟨a1, a2⟩ := at_lin m hb md rp nr ib rr v hv x hx p _ h
  have h2 := (at_split m h).2 _ a2
  obtain ⟨b1, b2⟩ := at_lin m hb md rp nr ib rr v hv y hy _ _ h2
  have h3 := (at_split m h2).2 _ b2
  obtain ⟨c1, c2⟩ := at_lin m hb md rp nr ib rr v hv z hz _ _ h3
  have h4 := (at_split m h3).2 _ c2
  refine ⟨a1, b1, c1, by rw [c2, b2, a2], h4⟩

theorem at_and (md rp nr ib rr : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib rr v) (rows : List SlabAndRow) (hf : ∀ r ∈ rows, r.FitsU32) (hn : rows.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rows.flatMap andRowBytes ++ l) →
      andGo (M m) md rp nr ib rr p (UInt64.ofNat rows.length) =
        if ∀ r ∈ rows, r.Sat v then UInt64.ofNat (p.toNat + (rows.flatMap andRowBytes).length) else bad := by
  induction rows with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [andGo_zero _ md rp nr ib rr p (not_bad_of_lt p (by simp at hl; omega))]
  | cons r rows ih =>
    intro p l h
    have hl := at_len m h
    have hfr := hf r (by simp)
    simp only [List.flatMap_cons, andRowBytes, List.append_assoc] at h
    have hl' := at_len m h
    obtain ⟨e1, e2, e3, e4, e5⟩ := lin3 m hb md rp nr ib rr v hv hfr.1 hfr.2.1 hfr.2.2 (by simpa only [List.append_assoc] using h)
    have hlen : (r :: rows).length = rows.length + 1 := rfl
    rw [hlen, andGo, ite_f (by simpa using not_bad_of_lt p (by simp [linBytes] at hl'; omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    simp only [e1, e2, e3]
    have hsat : (((UInt64.ofBitVec (r.a.eval v) &&& UInt64.ofBitVec (r.b.eval v)) ^^^ UInt64.ofBitVec (r.c.eval v)) == 0)
        = decide (r.Sat v) := by
      rw [show (UInt64.ofBitVec (r.a.eval v) &&& UInt64.ofBitVec (r.b.eval v)) ^^^ UInt64.ofBitVec (r.c.eval v)
        = UInt64.ofBitVec ((r.a.eval v &&& r.b.eval v) ^^^ r.c.eval v) from rfl, beq_zero_ofBV]; rfl
    rw [hsat]
    by_cases hs : r.Sat v
    · simp only [hs, decide_true, ite_true]
      rw [ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l e5]
      by_cases ha : ∀ r' ∈ rows, r'.Sat v
      · have : ∀ r' ∈ r :: rows, r'.Sat v := fun r' hr' => by
          rcases List.mem_cons.1 hr' with e | e
          · rw [e]; exact hs
          · exact ha r' e
        rw [ite_t ha, ite_t this, e4]
        congr 1; simp [andRowBytes]; omega
      · have : ¬ ∀ r' ∈ r :: rows, r'.Sat v := fun hall => ha (fun r' e => hall r' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ r' ∈ r :: rows, r'.Sat v := fun hall => hs (hall r List.mem_cons_self)
      simp only [hs, decide_false]
      rw [ite_f this]; rfl

theorem at_mul (rows : List SlabMul64Row) (hf : ∀ r ∈ rows, r.FitsU32) (hn : rows.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rows.flatMap mulRowBytes ++ l) →
      mulGo (M m) p (UInt64.ofNat rows.length) =
        if ∀ r ∈ rows, r.Sat m.w then UInt64.ofNat (p.toNat + (rows.flatMap mulRowBytes).length) else bad := by
  induction rows with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [mulGo_zero _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons r rows ih =>
    intro p l h
    have hfr := hf r (by simp)
    simp only [List.flatMap_cons, mulRowBytes, List.append_assoc] at h
    have hl' := at_len m h
    obtain ⟨e1, e2, e3, e4, e5⟩ := lin3 m hb 0 0 0 0 0 m.w (reads0 m) hfr.1 hfr.2.1 hfr.2.2.1 (by simpa only [List.append_assoc] using h)
    obtain ⟨f1, f2⟩ := at_lin m hb 0 0 0 0 0 m.w (reads0 m) r.hi hfr.2.2.2 _ _ e5
    have e6 := (at_split m e5).2 _ f2
    have hlen : (r :: rows).length = rows.length + 1 := rfl
    rw [hlen, mulGo, ite_f (by simpa using not_bad_of_lt p (by simp [linBytes] at hl'; omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    simp only [e1, e2, e3, f1]
    have hsat : (UInt64.ofBitVec (r.lhs.eval m.w) * UInt64.ofBitVec (r.rhs.eval m.w) == UInt64.ofBitVec (r.lo.eval m.w)
        && mulHi (UInt64.ofBitVec (r.lhs.eval m.w)) (UInt64.ofBitVec (r.rhs.eval m.w)) == UInt64.ofBitVec (r.hi.eval m.w))
        = decide (r.Sat m.w) := by
      rw [Bool.eq_iff_iff, mul_check, decide_eq_true_iff]; rfl
    rw [hsat]
    by_cases hs : r.Sat m.w
    · simp only [hs, decide_true, ite_true]
      rw [ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l e6]
      by_cases ha : ∀ r' ∈ rows, r'.Sat m.w
      · have : ∀ r' ∈ r :: rows, r'.Sat m.w := fun r' hr' => by
          rcases List.mem_cons.1 hr' with e | e
          · rw [e]; exact hs
          · exact ha r' e
        rw [ite_t ha, ite_t this, f2, e4]
        congr 1; simp [mulRowBytes]; omega
      · have : ¬ ∀ r' ∈ r :: rows, r'.Sat m.w := fun hall => ha (fun r' e => hall r' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ r' ∈ r :: rows, r'.Sat m.w := fun hall => hs (hall r List.mem_cons_self)
      simp only [hs, decide_false]
      rw [ite_f this]; rfl

end model4

theorem pubGo_stop (C : Type) [Src C] (base i n : UInt64) (h : ¬ i < n) : pubGo C base i n = true := by
  rw [pubGo]; simp [h]

theorem pubGo_step (C : Type) [Src C] (base i n : UInt64) (h : i < n) :
    pubGo C base i n = (Src.wit C (u32At C (base + 4 * i)) == Src.pub C i && pubGo C base (i + 1) n) := by
  rw [pubGo]; simp only [h, dite_true]; split <;> simp_all

theorem flatMap_u32_len (l : List Nat) : (l.flatMap u32Bytes).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

theorem beq_ofBV (a b : BitVec 64) : (UInt64.ofBitVec a == UInt64.ofBitVec b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; simpa using congrArg UInt64.toBitVec h
  · intro h; rw [h]

section model5

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_pub (base : UInt64) (pubs : List Nat) (hp : ∀ i ∈ pubs, i < 2 ^ 32) (hn : pubs.length < 2 ^ 32)
    (rest : List UInt8) (h : At m base (pubs.flatMap u32Bytes ++ rest)) :
    ∀ j i, i + j = pubs.length →
      pubGo (M m) base (UInt64.ofNat i) (UInt64.ofNat pubs.length)
        = decide (∀ k (hk : k < pubs.length), i ≤ k → m.w pubs[k] = m.pub.getD k 0) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [pubGo_stop _ _ _ _ (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro k hk hik; omega
  | succ j ih =>
    intro i hi
    have hlt : UInt64.ofNat i < UInt64.ofNat pubs.length := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    have hlb := at_len m h
    rw [List.length_append, flatMap_u32_len] at hlb
    rw [pubGo_step _ _ _ _ hlt]
    have hi1 : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
      apply UInt64.toNat_inj.1; simp <;> omega
    rw [hi1, ih (i + 1) (by omega)]
    -- the public word at index `i`
    have hsplit : pubs.flatMap u32Bytes ++ rest
        = (pubs.take i).flatMap u32Bytes ++ (u32Bytes pubs[i] ++ ((pubs.drop (i + 1)).flatMap u32Bytes ++ rest)) := by
      have e : pubs = pubs.take i ++ pubs[i] :: pubs.drop (i + 1) := by
        have e' := List.take_append_drop i pubs
        rw [List.drop_eq_getElem_cons (by omega)] at e'
        exact e'.symm
      have e2 : pubs.flatMap u32Bytes = (pubs.take i ++ pubs[i] :: pubs.drop (i + 1)).flatMap u32Bytes :=
        congrArg (List.flatMap u32Bytes) e
      rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
    rw [hsplit] at h
    have hpos : (base + 4 * UInt64.ofNat i : UInt64).toNat = base.toNat + ((pubs.take i).flatMap u32Bytes).length := by
      rw [flatMap_u32_len, UInt64.toNat_add, UInt64.toNat_mul]; simp
      rw [Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]
    have hat := (at_split m h).2 _ hpos
    rw [at_u32 m hb (hp _ (List.getElem_mem _)) hat]
    have hw : Src.wit (M m) (UInt64.ofNat pubs[i]) = UInt64.ofBitVec (m.w pubs[i]) := by
      show UInt64.ofBitVec (m.w (UInt64.ofNat pubs[i]).toNat) = _
      congr 2; simp; have := hp _ (List.getElem_mem (by omega : i < pubs.length)); omega
    have hq : Src.pub (M m) (UInt64.ofNat i) = UInt64.ofBitVec (m.pub.getD i 0) := by
      show UInt64.ofBitVec (m.pub.getD (UInt64.ofNat i).toNat 0) = _
      congr 2; simp; omega
    rw [hw, hq]
    rw [beq_ofBV]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨e1, e2⟩ k hk hik
      by_cases hki : k = i
      · subst hki; exact e1
      · exact e2 k hk (by omega)
    · intro hall
      exact ⟨hall i (by omega) (Nat.le_refl _), fun k hk hik => hall k hk (by omega)⟩

end model5


theorem u32_ne (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (UInt64.ofNat a == UInt64.ofNat b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg UInt64.toNat h; simp at this; omega
  · intro h; rw [h]

/-! ## Tables and reads -/

theorem one_shl (k : UInt64) (hk : k.toNat ≤ 32) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  have hp : 2 ^ k.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
  rw [Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem ofBV_ofNat (b : BitVec 64) : UInt64.ofBitVec b = UInt64.ofNat b.toNat := by
  apply UInt64.toNat_inj.1; simp

theorem mul_nat (x y : UInt64) (h : x.toNat * y.toNat < 2 ^ 64) : (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem idx_lt (idx j n tw : Nat) (hi : idx < n) (hj : j < tw) : idx * tw + j < n * tw :=
  calc idx * tw + j < idx * tw + tw := by omega
    _ = (idx + 1) * tw := (Nat.succ_mul idx tw).symm
    _ ≤ n * tw := Nat.mul_le_mul_right _ hi

theorem getD_app_l (l l' : List (BitVec 64)) (n : Nat) (h : n < l.length) : (l ++ l').getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r (l l' : List (BitVec 64)) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n 0 = l'.getD (n - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem flatMap_rows (rows : List (List (BitVec 64))) : rows.flatMap rowBytes = rows.flatten.flatMap u64Bytes := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [List.flatMap_cons, List.flatten_cons, List.flatMap_append, ih, rowBytes]

theorem flatten_len (rows : List (List (BitVec 64))) (tw : Nat) (h : ∀ r ∈ rows, r.length = tw) :
    rows.flatten.length = rows.length * tw := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.flatten_cons, List.length_append, h r (by simp), ih (fun r' hr' => h r' (by simp [hr'])),
      List.length_cons, Nat.succ_mul]; omega

/-- Entry `idx`, component `j` of a rectangle of rows is word `idx * tw + j` of its rows in order. -/
theorem flatten_getD (tw : Nat) : ∀ (rows : List (List (BitVec 64))), (∀ r ∈ rows, r.length = tw) →
    ∀ idx j, idx < rows.length → j < tw → rows.flatten.getD (idx * tw + j) 0 = (rows.getD idx []).getD j 0 := by
  intro rows
  induction rows with
  | nil => intro _ idx j hi; simp at hi
  | cons r rows ih =>
    intro h idx j hi hj
    have hr := h r (by simp)
    rw [List.flatten_cons]
    cases idx with
    | zero => simp only [Nat.zero_mul, Nat.zero_add]; rw [getD_app_l _ _ _ (by omega)]; simp
    | succ idx =>
      rw [getD_app_r _ _ _ (by rw [hr, Nat.succ_mul]; omega), hr,
        show (idx + 1) * tw + j - tw = idx * tw + j by rw [Nat.succ_mul]; omega,
        ih (fun r' hr' => h r' (by simp [hr'])) idx j (by simp at hi; omega) hj]
      simp

theorem flatMap_u64_len (l : List (BitVec 64)) : (l.flatMap u64Bytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, u64Bytes]; omega

theorem tabSkip_zero (C : Type) [Src C] (q : UInt64) : tabSkip C q 0 = q := by
  rw [tabSkip]; simp

theorem valGo_zero (C : Type) [Src C] (md rp nr ib r tq tw idx q j : UInt64) :
    valGo C md rp nr ib r tq tw idx q j 0 = q := by
  rw [valGo]; simp

theorem readGo_zero (C : Type) [Src C] (md rp nr ib r pt nt p : UInt64) (hp : ¬ p = bad) :
    readGo C md rp nr ib r pt nt p 0 = p := by
  rw [readGo]; simp [hp]

theorem readGo_bad (C : Type) [Src C] (md rp nr ib r pt nt k : UInt64) : readGo C md rp nr ib r pt nt bad k = bad := by
  rw [readGo]; simp

theorem linsSkip_zero (C : Type) [Src C] (q : UInt64) : linsSkip C q 0 = q := by
  rw [linsSkip]; simp

theorem readSkip_zero (C : Type) [Src C] (p : UInt64) : readSkip C p 0 = p := by
  rw [readSkip]; simp

theorem ofNat_lt_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a < UInt64.ofNat b) ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt]; simp; omega

/-- What a witness-slice table asks of the format: its words lie below `2^32`
(`ShoutTableDecl.WF` with `numWords < 2^32`). -/
def SliceIn (t : ShoutTableDecl) : Prop :=
  ∀ off, t.source = .witnessSlice off → off + 2 ^ t.addrBits * t.tupleWords ≤ 2 ^ 32

section model7

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_word (ws : List (BitVec 64)) (q : UInt64) (l : List UInt8) (h : At m q (ws.flatMap u64Bytes ++ l))
    (i : Nat) (hi : i < ws.length) (r : UInt64) (hr : r.toNat = q.toNat + 8 * i) :
    u64At (M m) r = UInt64.ofBitVec (ws.getD i 0) := by
  have hsplit : ws.flatMap u64Bytes ++ l
      = (ws.take i).flatMap u64Bytes ++ (u64Bytes ws[i] ++ ((ws.drop (i + 1)).flatMap u64Bytes ++ l)) := by
    have e : ws = ws.take i ++ ws[i] :: ws.drop (i + 1) := by
      have e' := List.take_append_drop i ws
      rw [List.drop_eq_getElem_cons (by omega)] at e'
      exact e'.symm
    have e2 : ws.flatMap u64Bytes = (ws.take i ++ ws[i] :: ws.drop (i + 1)).flatMap u64Bytes :=
      congrArg (List.flatMap u64Bytes) e
    rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
  rw [hsplit] at h
  have hat := (at_split m h).2 r (by rw [hr, flatMap_u64_len]; simp; omega)
  rw [at_u64 m hb hat]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The header of the table at `q` and its length. -/
theorem at_tab_hdr (t : ShoutTableDecl) (hf : t.FitsU32) (q : UInt64) (l : List UInt8) (h : At m q (tableBytes t ++ l)) :
    u32At (M m) q = UInt64.ofNat t.addrBits ∧ u32At (M m) (q + 4) = UInt64.ofNat t.tupleWords
      ∧ (tabLen (M m) q).toNat = (tableBytes t).length := by
  obtain ⟨hab, -, htw, hsrc⟩ := hf
  have hl := at_len m h
  unfold tableBytes at h hl
  simp only [List.append_assoc, List.length_append, len_u32] at h hl
  have r0 := at_u32 m hb (show t.addrBits < 2 ^ 32 by omega) h
  have e4 := pos_add q 4 4 rfl (by omega)
  have e8 := pos_add q 8 8 rfl (by omega)
  have h4 := (at_split m (l1 := u32Bytes t.addrBits) h).2 (q + 4) (by rw [e4]; simp)
  have r4 := at_u32 m hb htw h4
  have h8 := (at_split m (l1 := u32Bytes t.tupleWords) h4).2 (q + 8) (by rw [e8, e4]; simp)
  refine ⟨r0, r4, ?_⟩
  unfold tabLen
  rw [r0, r4]
  cases hs : t.source with
  | publicTable rows =>
    rw [hs] at h8 hsrc hl
    obtain ⟨hrl, hrw⟩ := hsrc
    simp only [List.cons_append] at h8
    rw [at_byte m h8]
    simp only [show ((0 : UInt8).toUInt64 == 0) = true from rfl, ite_true]
    have hfl := flatten_len rows t.tupleWords hrw
    have hbl : (rows.flatMap rowBytes).length = 2 ^ t.addrBits * t.tupleWords * 8 := by
      rw [flatMap_rows, flatMap_u64_len, hfl, hrl]; omega
    simp only [List.length_cons, hbl] at hl
    have hsh := one_shl (UInt64.ofNat t.addrBits) (by simp; omega)
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show t.addrBits < 2 ^ 64 by omega)] at hsh
    have htwn : (UInt64.ofNat t.tupleWords).toNat = t.tupleWords := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hX : 2 ^ t.addrBits * t.tupleWords * 8 < 2 ^ 64 := by omega
    have hm1 : ((1 : UInt64) <<< UInt64.ofNat t.addrBits * UInt64.ofNat t.tupleWords).toNat
        = 2 ^ t.addrBits * t.tupleWords := by
      rw [mul_nat _ _ (by rw [hsh, htwn]; omega), hsh, htwn]
    have hm2 : ((1 : UInt64) <<< UInt64.ofNat t.addrBits * UInt64.ofNat t.tupleWords * 8).toNat
        = 2 ^ t.addrBits * t.tupleWords * 8 := by
      rw [mul_nat _ _ (by rw [hm1, show (8 : UInt64).toNat = 8 from rfl]; omega), hm1]; rfl
    rw [UInt64.toNat_add, hm2, show (9 : UInt64).toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold tableBytes
    rw [hs]
    simp only [List.length_append, len_u32, List.length_cons, hbl]
    omega
  | witnessSlice off =>
    rw [hs] at h8
    simp only [List.cons_append] at h8
    rw [at_byte m h8]
    simp [tableBytes, hs, u32Bytes]

/-- Component `j` of entry `idx` of the table at `q`, as `entry` reads it. -/
theorem at_entry (t : ShoutTableDecl) (hf : t.FitsU32) (hs : SliceIn t) (q : UInt64) (l : List UInt8)
    (h : At m q (tableBytes t ++ l)) (idx j : Nat) (hi : idx < 2 ^ t.addrBits) (hj : j < t.tupleWords) :
    entry (M m) q (UInt64.ofNat t.tupleWords) (UInt64.ofNat idx) (UInt64.ofNat j)
      = UInt64.ofBitVec (t.entryWord m.w idx j) := by
  obtain ⟨hab, -, htw, hsrc⟩ := hf
  have hl := at_len m h
  unfold tableBytes at h hl
  simp only [List.append_assoc, List.length_append, len_u32] at h hl
  have e4 := pos_add q 4 4 rfl (by omega)
  have e8 := pos_add q 8 8 rfl (by omega)
  have e9 := pos_add q 9 9 rfl (by omega)
  have h4 := (at_split m (l1 := u32Bytes t.addrBits) h).2 (q + 4) (by rw [e4]; simp)
  have h8 := (at_split m (l1 := u32Bytes t.tupleWords) h4).2 (q + 8) (by rw [e8, e4]; simp)
  have hp32 : 2 ^ t.addrBits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hab
  have hidx : idx * t.tupleWords + j < 2 ^ t.addrBits * t.tupleWords := idx_lt _ _ _ _ hi hj
  have hpr : idx * t.tupleWords ≤ 18446744065119617025 := prod_le _ _ (by omega) htw
  have hidn : (UInt64.ofNat idx).toNat = idx := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have htwn : (UInt64.ofNat t.tupleWords).toNat = t.tupleWords := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hjn : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hmul : (UInt64.ofNat idx * UInt64.ofNat t.tupleWords).toNat = idx * t.tupleWords := by
    rw [mul_nat _ _ (by rw [hidn, htwn]; omega), hidn, htwn]
  have hsum : (UInt64.ofNat idx * UInt64.ofNat t.tupleWords + UInt64.ofNat j).toNat = idx * t.tupleWords + j := by
    rw [UInt64.toNat_add, hmul, hjn, Nat.mod_eq_of_lt (by omega)]
  unfold entry ShoutTableDecl.entryWord
  cases hsx : t.source with
  | publicTable rows =>
    rw [hsx] at h8 hsrc hl
    obtain ⟨hrl, hrw⟩ := hsrc
    simp only [List.cons_append] at h8
    rw [at_byte m h8]
    simp only [show ((0 : UInt8).toUInt64 == 0) = true from rfl, ite_true]
    have h9 : At m (q + 9) (rows.flatten.flatMap u64Bytes ++ l) := by
      rw [← flatMap_rows]
      exact (at_split m (l1 := [0]) (l2 := rows.flatMap rowBytes ++ l) h8).2 (q + 9) (by rw [e9, e8]; simp)
    have hfl := flatten_len rows t.tupleWords hrw
    have hbl := at_len m h9
    rw [List.length_append, flatMap_u64_len, hfl, hrl] at hbl
    rw [at_word m hb rows.flatten (q + 9) l h9 (idx * t.tupleWords + j) (by rw [hfl, hrl]; exact hidx) _
      (by rw [UInt64.toNat_add, UInt64.toNat_mul, hsum, e9]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega),
      flatten_getD t.tupleWords rows hrw idx j (by omega) hj]
    rfl
  | witnessSlice off =>
    rw [hsx] at h8 hsrc
    have hso := hs off hsx
    simp only [List.cons_append] at h8
    rw [at_byte m h8]
    simp only [show ((1 : UInt8).toUInt64 == 0) = false from rfl, Bool.false_eq_true, ite_false]
    have h9 := (at_split m (l1 := [1]) h8).2 (q + 9) (by rw [e9, e8]; simp)
    rw [at_u32 m hb hsrc h9]
    show UInt64.ofBitVec (m.w (UInt64.ofNat off + UInt64.ofNat idx * UInt64.ofNat t.tupleWords + UInt64.ofNat j).toNat) = _
    congr 2
    rw [UInt64.add_assoc, UInt64.toNat_add, hsum]; simp; omega

theorem at_tabSkip (tabs : List ShoutTableDecl) (hf : ∀ t ∈ tabs, t.FitsU32) (hn : tabs.length < 2 ^ 32) :
    ∀ (j : Nat) (q : UInt64) (l : List UInt8), j ≤ tabs.length → At m q (tabs.flatMap tableBytes ++ l) →
      (tabSkip (M m) q (UInt64.ofNat j)).toNat = q.toNat + ((tabs.take j).flatMap tableBytes).length := by
  induction tabs with
  | nil => intro j q l hj _; simp at hj; subst hj; simp [tabSkip_zero]
  | cons t tabs ih =>
    intro j q l hj h
    cases j with
    | zero => simp [tabSkip_zero]
    | succ j =>
      have hl := at_len m h
      simp only [List.flatMap_cons, List.length_append, List.append_assoc] at h hl
      have hr := (at_tab_hdr m hb t (hf t (by simp)) q _ h).2.2
      have hq : (q + tabLen (M m) q).toNat = q.toNat + (tableBytes t).length := by
        rw [UInt64.toNat_add, hr, Nat.mod_eq_of_lt (by omega)]
      have h2 := (at_split m h).2 _ hq
      have hj' : j + 1 < 2 ^ 64 := by simp at hj hn; omega
      rw [tabSkip, dite_f (ofNat_succ_ne _ hj'), ofNat_succ_sub _ hj',
        ih (fun t' ht' => hf t' (by simp [ht'])) (by simp at hn; omega) j _ l (by simp at hj; omega) h2, hq]
      simp; omega

/-- Table `j` stands where `tabSkip` finds it. -/
theorem at_tabAt (tabs : List ShoutTableDecl) (hf : ∀ t ∈ tabs, t.FitsU32) (hn : tabs.length < 2 ^ 32)
    (q : UInt64) (l : List UInt8) (h : At m q (tabs.flatMap tableBytes ++ l)) (j : Nat) (hj : j < tabs.length) :
    ∃ rest, At m (tabSkip (M m) q (UInt64.ofNat j)) (tableBytes tabs[j] ++ rest) := by
  have hq := at_tabSkip m hb tabs hf hn j q l (by omega) h
  have hsplit : tabs.flatMap tableBytes ++ l
      = (tabs.take j).flatMap tableBytes ++ (tableBytes tabs[j] ++ ((tabs.drop (j + 1)).flatMap tableBytes ++ l)) := by
    have e : tabs = tabs.take j ++ tabs[j] :: tabs.drop (j + 1) := by
      have e' := List.take_append_drop j tabs
      rw [List.drop_eq_getElem_cons (by omega)] at e'
      exact e'.symm
    have e2 : tabs.flatMap tableBytes = (tabs.take j ++ tabs[j] :: tabs.drop (j + 1)).flatMap tableBytes :=
      congrArg (List.flatMap tableBytes) e
    rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
  rw [hsplit] at h
  exact ⟨_, (at_split m h).2 _ hq⟩

open Classical in
theorem at_vals (md rp nr ib rr : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib rr v)
    (tq tw idx : UInt64) (e : Nat → BitVec 64) (vals : List SlabLin) (hf : ∀ x ∈ vals, x.FitsU32) :
    ∀ (j0 : Nat) (q : UInt64) (l : List UInt8), j0 + vals.length < 2 ^ 32 →
      (∀ i, j0 ≤ i → i < j0 + vals.length → entry (M m) tq tw idx (UInt64.ofNat i) = UInt64.ofBitVec (e i)) →
      At m q (vals.flatMap linBytes ++ l) →
      valGo (M m) md rp nr ib rr tq tw idx q (UInt64.ofNat j0) (UInt64.ofNat vals.length)
        = if ∀ i (hi : i < vals.length), (vals[i]'hi).eval v = e (j0 + i)
          then UInt64.ofNat (q.toNat + (vals.flatMap linBytes).length) else bad := by
  induction vals with
  | nil => intro j0 q l _ _ _; simp [valGo_zero]
  | cons x vals ih =>
    intro j0 q l hn hE h
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    obtain ⟨a1, a2⟩ := at_lin m hb md rp nr ib rr v hv x (hf x (by simp)) q _ h
    have h2 := (at_split m h).2 _ a2
    have hlen : (x :: vals).length = vals.length + 1 := rfl
    rw [show UInt64.ofNat (x :: vals).length = UInt64.ofNat (vals.length + 1) from rfl, valGo,
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      a1, hE j0 (Nat.le_refl _) (by simp <;> omega), beq_ofBV]
    have hj1 : UInt64.ofNat j0 + 1 = UInt64.ofNat (j0 + 1) := by
      apply UInt64.toNat_inj.1; simp at hn ⊢ <;> omega
    by_cases hx : x.eval v = e j0
    · simp only [hx, decide_true, ite_true]
      rw [hj1, ih (fun x' hx' => hf x' (by simp [hx'])) (j0 + 1) _ l (by simp at hn; omega)
        (fun i h1 h2 => hE i (by omega) (by simp; omega)) h2]
      have hiff : (∀ i (hi : i < vals.length), (vals[i]'hi).eval v = e (j0 + 1 + i))
          ↔ ∀ i (hi : i < (x :: vals).length), ((x :: vals)[i]'hi).eval v = e (j0 + i) := by
        constructor
        · intro hall i hi
          cases i with
          | zero => simpa using hx
          | succ i => simpa [show j0 + (i + 1) = j0 + 1 + i by omega] using hall i (by simp at hi; omega)
        · intro hall i hi
          have h' := hall (i + 1) (by simp <;> omega)
          simp only [List.getElem_cons_succ] at h'
          rw [h']; congr 1; omega
      by_cases ha : ∀ i (hi : i < vals.length), (vals[i]'hi).eval v = e (j0 + 1 + i)
      · rw [ite_t ha, ite_t (hiff.1 ha), a2]
        congr 1; simp; omega
      · rw [ite_f ha, ite_f (fun h' => ha (hiff.2 h'))]
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
      refine (ite_f (fun h' => hx ?_) _ _).symm
      have h0 := h' 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0

open Classical in
/-- One read, as `readOne` decides it. -/
theorem at_read1 (md rp nr ib rr : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib rr v)
    (tabs : List ShoutTableDecl) (htf : ∀ t ∈ tabs, t.FitsU32) (hws : ∀ t ∈ tabs, SliceIn t)
    (hnt : tabs.length < 2 ^ 32) (pt : UInt64) (lt : List UInt8) (ht : At m pt (tabs.flatMap tableBytes ++ lt))
    (rd : ShoutReadRow) (hf : rd.FitsU32) (p : UInt64) (l : List UInt8) (h : At m p (readBytes rd ++ l)) :
    readOne (M m) md rp nr ib rr pt (UInt64.ofNat tabs.length) p
      = if rd.SatIn tabs v m.w then UInt64.ofNat (p.toNat + (readBytes rd).length) else bad := by
  obtain ⟨htid, hnv, haf, hvf⟩ := hf
  unfold readBytes at h
  simp only [List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  have e4 := pos_add p 4 4 rfl (by omega)
  have e8 := pos_add p 8 8 rfl (by omega)
  have r0 := at_u32 m hb htid h
  have h4 := (at_split m (l1 := u32Bytes rd.tableId) h).2 (p + 4) (by rw [e4]; simp)
  have r4 := at_u32 m hb hnv h4
  have h8 := (at_split m (l1 := u32Bytes rd.vals.length) h4).2 (p + 8) (by rw [e8, e4]; simp)
  obtain ⟨a1, a2⟩ := at_lin m hb md rp nr ib rr v hv rd.addr haf (p + 8) _ h8
  have hq := (at_split m h8).2 _ a2
  unfold readOne
  dsimp only
  rw [r0, r4, a1]
  by_cases hid : rd.tableId < tabs.length
  · obtain ⟨rest, htq⟩ := at_tabAt m hb tabs htf hnt pt lt ht rd.tableId hid
    have hft := htf _ (List.getElem_mem hid)
    obtain ⟨e0, e4', -⟩ := at_tab_hdr m hb tabs[rd.tableId] hft _ rest htq
    rw [e0, e4']
    have hab := hft.1
    have hlt : decide (UInt64.ofNat rd.tableId < UInt64.ofNat tabs.length) = true := by
      rw [decide_eq_true_iff, ofNat_lt_ofNat _ _ (by omega) (by omega)]; exact hid
    have hadr : decide (UInt64.ofBitVec (rd.addr.eval v) < (1 : UInt64) <<< UInt64.ofNat tabs[rd.tableId].addrBits)
        = decide ((rd.addr.eval v).toNat < 2 ^ tabs[rd.tableId].addrBits) := by
      have hsh := one_shl (UInt64.ofNat tabs[rd.tableId].addrBits) (by simp; omega)
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show tabs[rd.tableId].addrBits < 2 ^ 64 by omega)] at hsh
      apply decide_eq_decide.2
      rw [UInt64.lt_iff_toNat_lt, hsh]; simp
    rw [u32_ne _ _ hnv hft.2.2.1, hlt, hadr]
    have hget : tabs[rd.tableId]? = some tabs[rd.tableId] := List.getElem?_eq_getElem hid
    by_cases hn : rd.vals.length = tabs[rd.tableId].tupleWords
    · by_cases ha : (rd.addr.eval v).toNat < 2 ^ tabs[rd.tableId].addrBits
      · simp only [hn, ha, decide_true, Bool.true_and, ite_true]
        rw [ofBV_ofNat, show (0 : UInt64) = UInt64.ofNat 0 from rfl, ← hn,
          at_vals m hb md rp nr ib rr v hv _ _ _ (fun i => tabs[rd.tableId].entryWord m.w (rd.addr.eval v).toNat i)
            rd.vals hvf 0 _ l (by omega)
            (fun i _ hi => by
              rw [hn]; exact at_entry m hb _ hft (hws _ (List.getElem_mem hid)) _ rest htq _ i ha (by omega))
            hq]
        have hiff : (∀ i (hi : i < rd.vals.length), (rd.vals[i]'hi).eval v
              = tabs[rd.tableId].entryWord m.w (rd.addr.eval v).toNat (0 + i)) ↔ rd.SatIn tabs v m.w := by
          unfold ShoutReadRow.SatIn
          constructor
          · intro hall; exact ⟨_, hget, hn, ha, fun j hj => by simpa using hall j hj⟩
          · rintro ⟨decl, hd, -, -, hall⟩ i hi
            rw [hget] at hd; cases hd; simpa using hall i hi
        by_cases hs : rd.SatIn tabs v m.w
        · rw [ite_t (hiff.2 hs), ite_t hs, a2, e8]
          congr 1; simp [readBytes]; omega
        · rw [ite_f (fun h' => hs (hiff.1 h')), ite_f hs]
      · have : ¬ rd.SatIn tabs v m.w := by
          rintro ⟨decl, hd, -, ha', -⟩; rw [hget] at hd; cases hd; exact ha ha'
        simp [ha, this]
    · have : ¬ rd.SatIn tabs v m.w := by
        rintro ⟨decl, hd, hn', -⟩; rw [hget] at hd; cases hd; exact hn hn'
      simp [hn, this]
  · have hlt : decide (UInt64.ofNat rd.tableId < UInt64.ofNat tabs.length) = false := by
      rw [decide_eq_false_iff_not, ofNat_lt_ofNat _ _ (by omega) (by omega)]; exact hid
    have : ¬ rd.SatIn tabs v m.w := by
      rintro ⟨decl, hd, -⟩; rw [List.getElem?_eq_none (by omega)] at hd; cases hd
    rw [hlt]; simp [this]

open Classical in
theorem at_reads (md rp nr ib rr : UInt64) (v : Nat → BitVec 64) (hv : Reads (M m) md rp nr ib rr v)
    (tabs : List ShoutTableDecl) (htf : ∀ t ∈ tabs, t.FitsU32) (hws : ∀ t ∈ tabs, SliceIn t)
    (hnt : tabs.length < 2 ^ 32) (pt : UInt64) (lt : List UInt8) (ht : At m pt (tabs.flatMap tableBytes ++ lt))
    (rds : List ShoutReadRow) (hf : ∀ rd ∈ rds, rd.FitsU32) (hn : rds.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rds.flatMap readBytes ++ l) →
      readGo (M m) md rp nr ib rr pt (UInt64.ofNat tabs.length) p (UInt64.ofNat rds.length) =
        if ∀ rd ∈ rds, rd.SatIn tabs v m.w then UInt64.ofNat (p.toNat + (rds.flatMap readBytes).length) else bad := by
  induction rds with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [readGo_zero _ md rp nr ib rr pt _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons rd rds ih =>
    intro p l h
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    have hlen : (rd :: rds).length = rds.length + 1 := rfl
    rw [hlen, readGo, ite_f (by simpa using not_bad_of_lt p (by simp at hl; omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      at_read1 m hb md rp nr ib rr v hv tabs htf hws hnt pt lt ht rd (hf rd (by simp)) p _ h]
    by_cases hs : rd.SatIn tabs v m.w
    · rw [ite_t hs]
      have hq : (UInt64.ofNat (p.toNat + (readBytes rd).length)).toNat = p.toNat + (readBytes rd).length := by
        simp; simp at hl; omega
      rw [ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l ((at_split m h).2 _ hq)]
      by_cases ha : ∀ r' ∈ rds, r'.SatIn tabs v m.w
      · have : ∀ r' ∈ rd :: rds, r'.SatIn tabs v m.w := fun r' hr' => by
          rcases List.mem_cons.1 hr' with e | e
          · rw [e]; exact hs
          · exact ha r' e
        rw [ite_t ha, ite_t this, hq]
        congr 1; simp; omega
      · have : ¬ ∀ r' ∈ rd :: rds, r'.SatIn tabs v m.w := fun hall => ha (fun r' e => hall r' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ r' ∈ rd :: rds, r'.SatIn tabs v m.w := fun hall => hs (hall rd List.mem_cons_self)
      rw [ite_f hs, ite_f this, readGo_bad]

theorem at_linsSkip (lins : List SlabLin) (hf : ∀ x ∈ lins, x.FitsU32) (hn : lins.length < 2 ^ 32) :
    ∀ (q : UInt64) (l : List UInt8), At m q (lins.flatMap linBytes ++ l) →
      (linsSkip (M m) q (UInt64.ofNat lins.length)).toNat = q.toNat + (lins.flatMap linBytes).length := by
  induction lins with
  | nil => intro q l _; simp [linsSkip_zero]
  | cons x lins ih =>
    intro q l h
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨-, a2⟩ := at_lin m hb 0 0 0 0 0 m.w (reads0 m) x (hf x (by simp)) q _ h
    have hlen : (x :: lins).length = lins.length + 1 := rfl
    rw [hlen, linsSkip, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      ih (fun x' hx' => hf x' (by simp [hx'])) (by simp at hn; omega) _ l ((at_split m h).2 _ a2), a2]
    simp; omega

theorem at_readSkip (rds : List ShoutReadRow) (hf : ∀ rd ∈ rds, rd.FitsU32) (hn : rds.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rds.flatMap readBytes ++ l) →
      (readSkip (M m) p (UInt64.ofNat rds.length)).toNat = p.toNat + (rds.flatMap readBytes).length := by
  induction rds with
  | nil => intro p l _; simp [readSkip_zero]
  | cons rd rds ih =>
    intro p l h
    obtain ⟨-, hnv, haf, hvf⟩ := hf rd (by simp)
    simp only [List.flatMap_cons, readBytes, List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32] at hl
    have e4 := pos_add p 4 4 rfl (by omega)
    have e8 := pos_add p 8 8 rfl (by omega)
    have h4 := (at_split m (l1 := u32Bytes rd.tableId) h).2 (p + 4) (by rw [e4]; simp)
    have r4 := at_u32 m hb hnv h4
    have h8 := (at_split m (l1 := u32Bytes rd.vals.length) h4).2 (p + 8) (by rw [e8, e4]; simp)
    obtain ⟨-, a2⟩ := at_lin m hb 0 0 0 0 0 m.w (reads0 m) rd.addr haf (p + 8) _ h8
    have hq := (at_split m h8).2 _ a2
    have hs := at_linsSkip m hb rd.vals hvf hnv _ _ hq
    have hr := (at_split m hq).2 _ hs
    have hlen : (rd :: rds).length = rds.length + 1 := rfl
    rw [hlen, readSkip, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega), r4,
      ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l hr, hs, a2, e8]
    simp [readBytes]; omega

end model7

/-! ## Blocks -/

theorem refSkip_zero (C : Type) [Src C] (q : UInt64) : refSkip C q 0 = q := by
  rw [refSkip]; simp

theorem rowSkip_zero (C : Type) [Src C] (p : UInt64) : rowSkip C p 0 = p := by
  rw [rowSkip]; simp

theorem blockGo_zero (C : Type) [Src C] (pt nt p : UInt64) (hp : ¬ p = bad) : blockGo C pt nt p 0 = p := by
  rw [blockGo]; simp [hp]

theorem blockGo_bad (C : Type) [Src C] (pt nt k : UInt64) : blockGo C pt nt bad k = bad := by
  rw [blockGo]; simp

theorem instOk_stop (C : Type) [Src C] (p0 nAnd nRd pt nt rp nr ib r count : UInt64) (h : ¬ r < count) :
    instOk C p0 nAnd nRd pt nt rp nr ib r count = true := by
  rw [instOk]; simp [h]

theorem instOk_step (C : Type) [Src C] (p0 nAnd nRd pt nt rp nr ib r count : UInt64) (h : r < count) :
    instOk C p0 nAnd nRd pt nt rp nr ib r count
      = (!(readGo C 1 rp nr ib r pt nt (andGo C 1 rp nr ib r p0 nAnd) nRd == bad)
          && instOk C p0 nAnd nRd pt nt rp nr ib (r + 1) count) := by
  rw [instOk]; simp only [h, dite_true]; split <;> simp_all

theorem len_ref (ref : BlockRef) : (blockRefBytes ref).length = match ref with | .affine _ _ => 9 | .index => 1 := by
  cases ref <;> simp [blockRefBytes, u32Bytes]

section model6

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem at_ref {q : UInt64} {ref : BlockRef} {l : List UInt8} (h : At m q (blockRefBytes ref ++ l)) :
    (refLen (M m) q).toNat = (blockRefBytes ref).length := by
  cases ref with
  | affine off stride =>
    have b0 := at_nth m h 0 (by simp [blockRefBytes]) q (by simp)
    simp [blockRefBytes] at b0
    simp [refLen, b0, blockRefBytes, u32Bytes]
  | index =>
    have b0 := at_nth m h 0 (by simp [blockRefBytes]) q (by simp)
    simp [blockRefBytes] at b0
    simp [refLen, b0, blockRefBytes]

theorem at_refSkip (refs : List BlockRef) (hn : refs.length < 2 ^ 32) :
    ∀ (j : Nat) (q : UInt64) (l : List UInt8), j ≤ refs.length → At m q (refs.flatMap blockRefBytes ++ l) →
      (refSkip (M m) q (UInt64.ofNat j)).toNat = q.toNat + ((refs.take j).flatMap blockRefBytes).length := by
  induction refs with
  | nil => intro j q l hj _; simp at hj; subst hj; simp [refSkip_zero]
  | cons ref refs ih =>
    intro j q l hj h
    cases j with
    | zero => simp [refSkip_zero]
    | succ j =>
      have hl := at_len m h
      simp only [List.flatMap_cons, List.length_append, List.append_assoc] at h hl
      have hr := at_ref m h
      have hq : (q + refLen (M m) q).toNat = q.toNat + (blockRefBytes ref).length := by
        rw [UInt64.toNat_add, hr, Nat.mod_eq_of_lt (by omega)]
      have h2 := (at_split m h).2 _ hq
      have hj' : j + 1 < 2 ^ 64 := by simp at hj hn; omega
      rw [refSkip, dite_f (ofNat_succ_ne _ hj'), ofNat_succ_sub _ hj',
        ih (by simp at hn; omega) j _ l (by simp at hj; omega) h2, hq]
      simp; omega

theorem at_view (b : UniformRowBlock) (hf : b.FitsU32) (r : Nat) (hr : r < 2 ^ 32) (rp : UInt64) (l : List UInt8)
    (h : At m rp (b.refs.flatMap blockRefBytes ++ l)) :
    Reads (M m) 1 rp (UInt64.ofNat b.refs.length) (UInt64.ofNat b.idxBase) (UInt64.ofNat r) (b.view r m.w) := by
  obtain ⟨hc, hib, hnr, hrf, -⟩ := hf
  intro k hk
  show (if (1 : UInt64) == 0 then _ else viewVal (M m) rp _ _ _ _) = _
  simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false, viewVal]
  by_cases hkr : k < b.refs.length
  · have hlt : UInt64.ofNat k < UInt64.ofNat b.refs.length := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    rw [ite_t hlt]
    have hsplit : b.refs.flatMap blockRefBytes ++ l = (b.refs.take k).flatMap blockRefBytes
        ++ (blockRefBytes b.refs[k] ++ ((b.refs.drop (k + 1)).flatMap blockRefBytes ++ l)) := by
      have e : b.refs = b.refs.take k ++ b.refs[k] :: b.refs.drop (k + 1) := by
        have e' := List.take_append_drop k b.refs
        rw [List.drop_eq_getElem_cons (by omega)] at e'
        exact e'.symm
      have e2 : b.refs.flatMap blockRefBytes = (b.refs.take k ++ b.refs[k] :: b.refs.drop (k + 1)).flatMap blockRefBytes :=
        congrArg (List.flatMap blockRefBytes) e
      rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
    have hq := at_refSkip m hb b.refs hnr k rp l (by omega) h
    rw [hsplit] at h
    have hat := (at_split m h).2 _ hq
    have hv : b.view r m.w k = b.refs[k].value b.idxBase r m.w := by
      simp [UniformRowBlock.view, List.getElem?_eq_getElem hkr]
    rw [hv]
    have hfk := hrf b.refs[k] (List.getElem_mem hkr)
    generalize b.refs[k] = ref at hat hfk
    generalize refSkip (M m) rp (UInt64.ofNat k) = q at hat ⊢
    cases ref with
    | affine off stride =>
      have hl := at_len m hat
      simp [blockRefBytes, u32Bytes] at hl
      have b0 := at_nth m hat 0 (by simp [blockRefBytes]) q (by simp)
      simp [blockRefBytes] at b0
      rw [b0, ite_t (by decide)]
      have hat' : At m q ([0] ++ (u32Bytes off ++ (u32Bytes stride ++ ((b.refs.drop (k + 1)).flatMap blockRefBytes ++ l))))
        := by simpa [blockRefBytes] using hat
      have hat5 : At m q (([0] ++ u32Bytes off) ++ (u32Bytes stride ++ ((b.refs.drop (k + 1)).flatMap blockRefBytes ++ l)))
        := by simpa [blockRefBytes] using hat
      have h1 := (at_split m hat').2 (q + 1) (by rw [UInt64.toNat_add]; simp; omega)
      have hoff := at_u32 m hb hfk.1 h1
      have h5 := (at_split m hat5).2 (q + 5) (by rw [UInt64.toNat_add]; simp [u32Bytes]; omega)
      have hstr := at_u32 m hb hfk.2 (by simpa using h5)
      rw [hoff, hstr]
      show UInt64.ofBitVec (m.w (UInt64.ofNat off + UInt64.ofNat r * UInt64.ofNat stride).toNat) = _
      simp only [BlockRef.value]
      congr 2
      have hrs := prod_le r stride hr hfk.2
      have ho : off < 2 ^ 32 := hfk.1
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
    | index =>
      have b0 := at_nth m hat 0 (by simp [blockRefBytes]) q (by simp)
      simp [blockRefBytes] at b0
      rw [b0, ite_f (by decide)]
      simp only [BlockRef.value]
      apply UInt64.toBitVec_inj.1
      apply BitVec.eq_of_toNat_eq
      simp <;> omega
  · have hlt : ¬ UInt64.ofNat k < UInt64.ofNat b.refs.length := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
    rw [ite_f hlt]
    have hv : b.view r m.w k = 0#64 := by
      simp [UniformRowBlock.view, List.getElem?_eq_none (by omega : b.refs.length ≤ k)]
    rw [hv]; rfl

theorem at_rowSkip (rows : List SlabAndRow) (hf : ∀ r ∈ rows, r.FitsU32) (hn : rows.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rows.flatMap andRowBytes ++ l) →
      (rowSkip (M m) p (UInt64.ofNat rows.length)).toNat = p.toNat + (rows.flatMap andRowBytes).length := by
  induction rows with
  | nil => intro p l _; simp [rowSkip_zero]
  | cons r rows ih =>
    intro p l h
    have hfr := hf r (by simp)
    simp only [List.flatMap_cons, andRowBytes, List.append_assoc] at h
    obtain ⟨-, -, -, e4, e5⟩ := lin3 m hb 0 0 0 0 0 m.w (reads0 m) hfr.1 hfr.2.1 hfr.2.2
      (by simpa only [List.append_assoc] using h)
    have hlen : (r :: rows).length = rows.length + 1 := rfl
    rw [hlen, rowSkip, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l e5, e4]
    simp [andRowBytes]; omega

omit hb in
theorem not_bad_ofNat (x : Nat) (hx : x < 2 ^ 64 - 1) : (UInt64.ofNat x == bad) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have := congrArg UInt64.toNat e; simp [bad] at this; omega

/-- What one instance of a block asks: its template rows and reads on the instance's view. -/
def InstOk (tabs : List ShoutTableDecl) (b : UniformRowBlock) (w : Nat → BitVec 64) (r : Nat) : Prop :=
  (∀ row ∈ b.templateAndRows, row.Sat (b.view r w)) ∧ ∀ rd ∈ b.templateShoutReads, rd.SatIn tabs (b.view r w) w

open Classical in
theorem at_inst (tabs : List ShoutTableDecl) (htf : ∀ t ∈ tabs, t.FitsU32) (hws : ∀ t ∈ tabs, SliceIn t)
    (hnt : tabs.length < 2 ^ 32) (pt : UInt64) (lt : List UInt8) (ht : At m pt (tabs.flatMap tableBytes ++ lt))
    (b : UniformRowBlock) (hf : b.FitsU32) (rp p0 : UInt64) (l l' : List UInt8)
    (hrefs : At m rp (b.refs.flatMap blockRefBytes ++ l))
    (hrows : At m p0 (b.templateAndRows.flatMap andRowBytes ++ (b.templateShoutReads.flatMap readBytes ++ l'))) :
    ∀ j r, r + j = b.count →
      instOk (M m) p0 (UInt64.ofNat b.templateAndRows.length) (UInt64.ofNat b.templateShoutReads.length) pt
          (UInt64.ofNat tabs.length) rp (UInt64.ofNat b.refs.length) (UInt64.ofNat b.idxBase)
          (UInt64.ofNat r) (UInt64.ofNat b.count)
        = decide (∀ r', r ≤ r' → r' < b.count → InstOk tabs b m.w r') := by
  have hc := hf.1
  have hf' := hf
  obtain ⟨-, -, -, -, hna, haf, hnd, hdf⟩ := hf'
  intro j
  induction j with
  | zero =>
    intro r hr
    rw [instOk_stop _ _ _ _ _ _ _ _ _ _ _ (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro r' h1 h2; omega
  | succ j ih =>
    intro r hr
    have hlt : UInt64.ofNat r < UInt64.ofNat b.count := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [instOk_step _ _ _ _ _ _ _ _ _ _ _ hlt]
    have hr1 : UInt64.ofNat r + 1 = UInt64.ofNat (r + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    have hv := at_view m hb b hf r (by omega) rp l hrefs
    rw [hr1, ih (r + 1) (by omega),
      at_and m hb 1 rp _ _ _ (b.view r m.w) hv b.templateAndRows haf hna p0 _ hrows]
    have hl := at_len m hrows
    simp only [List.length_append] at hl
    have hiff : (∀ r', r ≤ r' → r' < b.count → InstOk tabs b m.w r')
        ↔ InstOk tabs b m.w r ∧ ∀ r', r + 1 ≤ r' → r' < b.count → InstOk tabs b m.w r' := by
      constructor
      · intro h; exact ⟨h r (Nat.le_refl _) (by omega), fun r' h1 h2 => h r' (by omega) h2⟩
      · rintro ⟨h0, h⟩ r' h1 h2
        by_cases e : r' = r
        · subst e; exact h0
        · exact h r' (by omega) h2
    rw [decide_eq_decide.2 hiff, Bool.decide_and]
    by_cases hs : ∀ row ∈ b.templateAndRows, row.Sat (b.view r m.w)
    · rw [ite_t hs]
      have hq : (UInt64.ofNat (p0.toNat + (b.templateAndRows.flatMap andRowBytes).length)).toNat
          = p0.toNat + (b.templateAndRows.flatMap andRowBytes).length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [at_reads m hb 1 rp _ _ _ (b.view r m.w) hv tabs htf hws hnt pt lt ht b.templateShoutReads hdf hnd _ l'
        ((at_split m hrows).2 _ hq)]
      by_cases hR : ∀ rd ∈ b.templateShoutReads, rd.SatIn tabs (b.view r m.w) m.w
      · rw [ite_t hR, not_bad_ofNat _ (by rw [hq]; omega), decide_eq_true (show InstOk tabs b m.w r from ⟨hs, hR⟩)]; rfl
      · rw [ite_f hR, decide_eq_false (show ¬ InstOk tabs b m.w r from fun h => hR h.2)]; simp
    · rw [ite_f hs, readGo_bad, decide_eq_false (show ¬ InstOk tabs b m.w r from fun h => hs h.1)]; simp

open Classical in
theorem at_blocks (tabs : List ShoutTableDecl) (htf : ∀ t ∈ tabs, t.FitsU32) (hws : ∀ t ∈ tabs, SliceIn t)
    (hnt : tabs.length < 2 ^ 32) (pt : UInt64) (lt : List UInt8) (ht : At m pt (tabs.flatMap tableBytes ++ lt))
    (blks : List UniformRowBlock) (hf : ∀ b ∈ blks, b.FitsU32) (hn : blks.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (blks.flatMap blockBytes ++ l) →
      blockGo (M m) pt (UInt64.ofNat tabs.length) p (UInt64.ofNat blks.length) =
        if ∀ b ∈ blks, b.Sat tabs m.w then UInt64.ofNat (p.toNat + (blks.flatMap blockBytes).length) else bad := by
  induction blks with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [blockGo_zero _ pt _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons b blks ih =>
    intro p l h
    have hfb := hf b (by simp)
    have hfb' := hfb
    obtain ⟨hc, hib, hnr, hrf, hna, haf, hnd, hdf⟩ := hfb
    simp only [List.flatMap_cons, blockBytes, List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32] at hl
    have hlen : (b :: blks).length = blks.length + 1 := rfl
    rw [hlen, blockGo, ite_f (by simpa using not_bad_of_lt p (by omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
    dsimp only
    have e4 := pos_add p 4 4 rfl (by omega)
    have e8 := pos_add p 8 8 rfl (by omega)
    have e12 := pos_add p 12 12 rfl (by omega)
    have e16 := pos_add p 16 16 rfl (by omega)
    have e20 := pos_add p 20 20 rfl (by omega)
    have r0 := at_u32 m hb hc h
    have h4 := (at_split m (l1 := u32Bytes b.count) h).2 (p + 4) (by rw [e4]; simp)
    have r4 := at_u32 m hb hib h4
    have h8 := (at_split m (l1 := u32Bytes b.idxBase) h4).2 (p + 8) (by rw [e8, e4]; simp)
    have r8 := at_u32 m hb hnr h8
    have h12 := (at_split m (l1 := u32Bytes b.refs.length) h8).2 (p + 12) (by rw [e12, e8]; simp)
    have r12 := at_u32 m hb hna h12
    have h16 := (at_split m (l1 := u32Bytes b.templateAndRows.length) h12).2 (p + 16) (by rw [e16, e12]; simp)
    have r16 := at_u32 m hb hnd h16
    have h20 := (at_split m (l1 := u32Bytes b.templateShoutReads.length) h16).2 (p + 20) (by rw [e20, e16]; simp)
    have hp0 := at_refSkip m hb b.refs hnr b.refs.length (p + 20) _ (Nat.le_refl _) h20
    rw [List.take_length] at hp0
    have hrows := (at_split m h20).2 _ hp0
    have hinst := at_inst m hb tabs htf hws hnt pt lt ht b hfb' (p + 20) _ _ _ h20 hrows b.count 0 (by omega)
    rw [r0, r4, r8, r12, r16, show (0 : UInt64) = UInt64.ofNat 0 from rfl, hinst]
    have hok : (∀ r', 0 ≤ r' → r' < b.count → InstOk tabs b m.w r') ↔ b.Sat tabs m.w :=
      ⟨fun h r hr => h r (Nat.zero_le _) hr, fun h r _ hr => h r hr⟩
    by_cases hA : b.Sat tabs m.w
    · rw [decide_eq_true (hok.2 hA), ite_t rfl]
      have hq := at_rowSkip m hb b.templateAndRows haf hna _ _ hrows
      have hrd := (at_split m hrows).2 _ hq
      have hq2 := at_readSkip m hb b.templateShoutReads hdf hnd _ _ hrd
      have hrest := (at_split m hrd).2 _ hq2
      rw [ih (fun b' hb' => hf b' (by simp [hb'])) (by simp at hn; omega) _ l hrest]
      by_cases hall : ∀ b' ∈ blks, b'.Sat tabs m.w
      · have : ∀ b' ∈ b :: blks, b'.Sat tabs m.w := fun b' hb' => by
          rcases List.mem_cons.1 hb' with e | e
          · rw [e]; exact hA
          · exact hall b' e
        rw [ite_t hall, ite_t this, hq2, hq, hp0, e20]
        congr 1; simp [blockBytes]; omega
      · have : ¬ ∀ b' ∈ b :: blks, b'.Sat tabs m.w := fun h' => hall (fun b' e => h' b' (List.mem_cons_of_mem _ e))
        rw [ite_f hall, ite_f this]
    · have : ¬ ∀ b' ∈ b :: blks, b'.Sat tabs m.w := fun h' => hA (h' b List.mem_cons_self)
      rw [decide_eq_false (fun h' => hA (hok.1 h')), ite_f (by simp), ite_f this]

end model6

/-! ## Sum rows: arithmetic modulo `2^320 - 1` -/

/-- The value of five limbs. -/
def val5 (a0 a1 a2 a3 a4 : UInt64) : Nat :=
  a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat + 2 ^ 256 * a4.toNat

theorem val5_lt (a0 a1 a2 a3 a4 : UInt64) : val5 a0 a1 a2 a3 a4 < 2 ^ 320 := by
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt; have := a4.toNat_lt
  unfold val5; omega

theorem cy_spec (a b cin : UInt64) (hc : cin.toNat ≤ 1) :
    (a + b + cin).toNat + 2 ^ 64 * (cy a b cin).toNat = a.toNat + b.toNat + cin.toNat
      ∧ (cy a b cin).toNat ≤ 1 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have e1 : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have e2 : (a + b + cin).toNat = ((a + b).toNat + cin.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have l1 : (a + b < a) ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
    rw [UInt64.lt_iff_toNat_lt, e1]; omega
  have l2 : (a + b + cin < a + b) ↔ 2 ^ 64 ≤ (a + b).toNat + cin.toNat := by
    rw [UInt64.lt_iff_toNat_lt, e2]; omega
  unfold cy
  by_cases h1 : a + b < a <;> by_cases h2 : a + b + cin < a + b <;> simp only [h1, h2, ite_true, ite_false] <;>
    simp only [l1, l2] at h1 h2 <;> simp <;> omega

theorem cy0 (a b : UInt64) : (a + b).toNat + 2 ^ 64 * (cy a b 0).toNat = a.toNat + b.toNat ∧ (cy a b 0).toNat ≤ 1 := by
  have := cy_spec a b 0 (by simp); simpa using this

theorem sel0 (a0 a1 a2 a3 a4 : UInt64) : sel 0 a0 a1 a2 a3 a4 = a0 := rfl
theorem sel1 (a0 a1 a2 a3 a4 : UInt64) : sel 1 a0 a1 a2 a3 a4 = a1 := rfl
theorem sel2 (a0 a1 a2 a3 a4 : UInt64) : sel 2 a0 a1 a2 a3 a4 = a2 := rfl
theorem sel3 (a0 a1 a2 a3 a4 : UInt64) : sel 3 a0 a1 a2 a3 a4 = a3 := rfl
theorem sel4 (a0 a1 a2 a3 a4 : UInt64) : sel 4 a0 a1 a2 a3 a4 = a4 := rfl

/-- `addM` adds modulo `2^320 - 1`. -/
theorem addM_ok (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) :
    val5 (addM 0 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4) (addM 1 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4)
        (addM 2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4) (addM 3 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4)
        (addM 4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4) % (2 ^ 320 - 1)
      = (val5 a0 a1 a2 a3 a4 + val5 b0 b1 b2 b3 b4) % (2 ^ 320 - 1) := by
  simp only [addM, sel0, sel1, sel2, sel3, sel4]
  obtain ⟨s1, b1'⟩ := cy0 a0 b0
  generalize cy a0 b0 0 = k1 at *
  obtain ⟨s2, b2'⟩ := cy_spec a1 b1 k1 b1'
  generalize cy a1 b1 k1 = k2 at *
  obtain ⟨s3, b3'⟩ := cy_spec a2 b2 k2 b2'
  generalize cy a2 b2 k2 = k3 at *
  obtain ⟨s4, b4'⟩ := cy_spec a3 b3 k3 b3'
  generalize cy a3 b3 k3 = k4 at *
  obtain ⟨s5, b5'⟩ := cy_spec a4 b4 k4 b4'
  generalize cy a4 b4 k4 = k5 at *
  generalize a0 + b0 = r0 at *
  generalize a1 + b1 + k1 = r1 at *
  generalize a2 + b2 + k2 = r2 at *
  generalize a3 + b3 + k3 = r3 at *
  generalize a4 + b4 + k4 = r4 at *
  obtain ⟨t1, c1⟩ := cy0 r0 k5
  generalize cy r0 k5 0 = e1 at *
  obtain ⟨t2, c2⟩ := cy0 r1 e1
  generalize cy r1 e1 0 = e2 at *
  obtain ⟨t3, c3⟩ := cy0 r2 e2
  generalize cy r2 e2 0 = e3 at *
  obtain ⟨t4, c4⟩ := cy0 r3 e3
  generalize cy r3 e3 0 = e4 at *
  obtain ⟨t5, c5⟩ := cy0 r4 e4
  generalize cy r4 e4 0 = e5 at *
  unfold val5
  have := (r0 + k5).toNat_lt; have := (r1 + e1).toNat_lt; have := (r2 + e2).toNat_lt
  have := (r3 + e3).toNat_lt; have := (r4 + e4).toNat_lt
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt; have := a4.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt; have := b4.toNat_lt
  have := r0.toNat_lt; have := r1.toNat_lt; have := r2.toNat_lt; have := r3.toNat_lt; have := r4.toNat_lt
  have key : a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat + 2 ^ 256 * a4.toNat
      + (b0.toNat + 2 ^ 64 * b1.toNat + 2 ^ 128 * b2.toNat + 2 ^ 192 * b3.toNat + 2 ^ 256 * b4.toNat)
      = (r0 + k5).toNat + 2 ^ 64 * (r1 + e1).toNat + 2 ^ 128 * (r2 + e2).toNat + 2 ^ 192 * (r3 + e3).toNat
        + 2 ^ 256 * (r4 + e4).toNat + (2 ^ 320 - 1) * k5.toNat := by omega
  rw [key, Nat.add_mul_mod_self_left]

theorem mulw (x w : UInt64) : (x * w).toNat + 2 ^ 64 * (mulHi x w).toNat = x.toNat * w.toNat := by
  rw [UInt64.toNat_mul, mulHi_ok]; have := Nat.mod_add_div (x.toNat * w.toNat) (2 ^ 64); omega

/-- `mar` is `a * 2^64 + x * w` modulo `2^320 - 1`. -/
theorem mar_ok (a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w : UInt64) :
    val5 (mar 0 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w) (mar 1 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w)
        (mar 2 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w) (mar 3 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w)
        (mar 4 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w) % (2 ^ 320 - 1)
      = (2 ^ 64 * val5 a0 a1 a2 a3 a4 + val5 x0 x1 x2 x3 x4 * w.toNat) % (2 ^ 320 - 1) := by
  simp only [mar]
  rw [addM_ok, Nat.add_mod, addM_ok, ← Nat.add_mod]
  have h0 := mulw x0 w; have h1 := mulw x1 w; have h2 := mulw x2 w; have h3 := mulw x3 w; have h4 := mulw x4 w
  have hx : val5 x0 x1 x2 x3 x4 * w.toNat = x0.toNat * w.toNat + 2 ^ 64 * (x1.toNat * w.toNat)
      + 2 ^ 128 * (x2.toNat * w.toNat) + 2 ^ 192 * (x3.toNat * w.toNat) + 2 ^ 256 * (x4.toNat * w.toNat) := by
    unfold val5; simp only [Nat.add_mul, Nat.mul_assoc]
  have := (mulHi x4 w).toNat_lt
  have key : 2 ^ 64 * val5 a0 a1 a2 a3 a4 + val5 x0 x1 x2 x3 x4 * w.toNat
      = val5 a4 a0 a1 a2 a3 + val5 (x0 * w) (x1 * w) (x2 * w) (x3 * w) (x4 * w)
        + val5 (mulHi x4 w) (mulHi x0 w) (mulHi x1 w) (mulHi x2 w) (mulHi x3 w)
        + (2 ^ 320 - 1) * (a4.toNat + (mulHi x4 w).toNat) := by
    rw [hx]; unfold val5; omega
  rw [key, Nat.add_mul_mod_self_left]

/-- `Σ_{i < n} 2^(64 i) f i`. -/
def hsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hsum f n + 2 ^ (64 * n) * f n

theorem horner_zero (C : Type) [Src C] (c md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 : UInt64) :
    horner C c md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 0 = sel c a0 a1 a2 a3 a4 := by
  rw [horner]; simp

theorem horner_succ (C : Type) [Src C] (c md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 : UInt64) (n : Nat)
    (hn : n + 1 < 2 ^ 64) :
    horner C c md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 (UInt64.ofNat (n + 1))
      = horner C c md q x0 x1 x2 x3 x4
          (mar 0 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 (srcWord C md q (UInt64.ofNat n)))
          (mar 1 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 (srcWord C md q (UInt64.ofNat n)))
          (mar 2 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 (srcWord C md q (UInt64.ofNat n)))
          (mar 3 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 (srcWord C md q (UInt64.ofNat n)))
          (mar 4 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 (srcWord C md q (UInt64.ofNat n))) (UInt64.ofNat n) := by
  rw [horner, dite_f (ofNat_succ_ne n hn), ofNat_succ_sub n hn]

theorem horner_ok (C : Type) [Src C] (md q x0 x1 x2 x3 x4 : UInt64) :
    ∀ (n : Nat) (a0 a1 a2 a3 a4 : UInt64), n < 2 ^ 64 →
      val5 (horner C 0 md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 (UInt64.ofNat n))
          (horner C 1 md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 (UInt64.ofNat n))
          (horner C 2 md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 (UInt64.ofNat n))
          (horner C 3 md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 (UInt64.ofNat n))
          (horner C 4 md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 (UInt64.ofNat n)) % (2 ^ 320 - 1)
        = (2 ^ (64 * n) * val5 a0 a1 a2 a3 a4
            + val5 x0 x1 x2 x3 x4 * hsum (fun i => (srcWord C md q (UInt64.ofNat i)).toNat) n) % (2 ^ 320 - 1) := by
  intro n
  induction n with
  | zero =>
    intro a0 a1 a2 a3 a4 _
    simp only [show UInt64.ofNat 0 = 0 from rfl, horner_zero, sel0, sel1, sel2, sel3, sel4, hsum]
    simp
  | succ n ih =>
    intro a0 a1 a2 a3 a4 hn
    simp only [horner_succ C _ md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 n hn]
    rw [ih _ _ _ _ _ (by omega), Nat.add_mod, Nat.mul_mod, mar_ok, ← Nat.mul_mod, ← Nat.add_mod]
    have e : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
    simp only [hsum, e]
    generalize val5 a0 a1 a2 a3 a4 = A
    generalize val5 x0 x1 x2 x3 x4 = X
    generalize (srcWord C md q (UInt64.ofNat n)).toNat = W
    generalize hsum (fun i => (srcWord C md q (UInt64.ofNat i)).toNat) n = H
    generalize 2 ^ (64 * n) = P
    generalize (2 : Nat) ^ 64 = K
    have key : P * (K * A + X * W) + X * H = P * K * A + X * (H + P * W) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm P X W, Nat.add_assoc, Nat.add_comm (X * (P * W))]
    rw [key]

theorem hsum_lt (f : Nat → Nat) (hf : ∀ i, f i < 2 ^ 64) : ∀ n, hsum f n < 2 ^ (64 * n) := by
  intro n
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    simp only [hsum]
    have e : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [e]
    have h1 : 2 ^ (64 * n) * f n ≤ 2 ^ (64 * n) * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by have := hf n; omega)
    have h2 : 2 ^ (64 * n) * (2 ^ 64 - 1) + 2 ^ (64 * n) = 2 ^ (64 * n) * 2 ^ 64 := by
      rw [Nat.mul_sub, Nat.mul_one]; have : 2 ^ (64 * n) ≤ 2 ^ (64 * n) * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by decide)
      omega
    omega

theorem hsum_shift (f : Nat → Nat) : ∀ n, hsum f (n + 1) = f 0 + 2 ^ 64 * hsum (fun i => f (i + 1)) n := by
  intro n
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    rw [hsum, ih, hsum]
    have e : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [e, Nat.mul_add, Nat.mul_assoc]; omega

theorem hsum_congr (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i = g i) → hsum f n = hsum g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp only [hsum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem wordsVal_hsum (w : Nat → BitVec 64) : ∀ ws : List Nat,
    Dsig.Compiler.SlabSum.wordsVal w ws = hsum (fun i => (w (ws.getD i 0)).toNat) ws.length := by
  intro ws
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    rw [Dsig.Compiler.SlabSum.wordsVal_cons, List.length_cons, hsum_shift, ih]
    simp

/-- Word `i` of a run of `bits` bits whose word is `v`: `v` below the run's last word, its low
bits in the last word, `0` past it. -/
def mw (v bits i : Nat) : Nat := if 64 * i + 64 ≤ bits then v else if 64 * i < bits then v % 2 ^ (bits - 64 * i) else 0

theorem mod_split (S P f Q : Nat) (hP : 0 < P) (hQ : 0 < Q) (hS : S < P) :
    (S + P * f) % (P * Q) = S + P * (f % Q) := by
  have hf := Nat.mod_add_div f Q
  have e : S + P * f = (S + P * (f % Q)) + (P * Q) * (f / Q) := by
    conv => lhs; rw [← hf]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hr : f % Q ≤ Q - 1 := by have := Nat.mod_lt f hQ; omega
  have h1 : P * (f % Q) ≤ P * (Q - 1) := Nat.mul_le_mul_left _ hr
  have h2 : P * (Q - 1) + P = P * Q := by
    rw [Nat.mul_sub, Nat.mul_one]; have : P ≤ P * Q := Nat.le_mul_of_pos_right _ hQ
    omega
  omega

/-- The masked words of a run add up to its value. -/
theorem mask_sum (f : Nat → Nat) (hf : ∀ i, f i < 2 ^ 64) (bits : Nat) :
    ∀ n, hsum (fun i => mw (f i) bits i) n = hsum f n % 2 ^ bits := by
  intro n
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    simp only [hsum]
    rw [ih]
    have hS := hsum_lt f hf n
    have hP : 0 < 2 ^ (64 * n) := Nat.two_pow_pos _
    unfold mw
    by_cases h1 : 64 * n + 64 ≤ bits
    · rw [ite_t h1]
      have hb : 2 ^ (64 * n + 64) ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) h1
      have hlt : hsum f n + 2 ^ (64 * n) * f n < 2 ^ (64 * n + 64) := by
        have := hsum_lt f hf (n + 1); simp only [hsum] at this
        rw [show 64 * n + 64 = 64 * (n + 1) by omega]; exact this
      rw [Nat.mod_eq_of_lt (by omega : hsum f n < 2 ^ bits), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_f h1]
      by_cases h2 : 64 * n < bits
      · rw [ite_t h2]
        have e : 2 ^ bits = 2 ^ (64 * n) * 2 ^ (bits - 64 * n) := by rw [← Nat.pow_add]; congr 1; omega
        have hb : 2 ^ (64 * n) ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mod_eq_of_lt (by omega : hsum f n < 2 ^ bits), e, mod_split _ _ _ _ hP (Nat.two_pow_pos _) hS]
      · rw [ite_f h2, Nat.mul_zero, Nat.add_zero]
        have e : 2 ^ (64 * n) = 2 ^ bits * 2 ^ (64 * n - bits) := by rw [← Nat.pow_add]; congr 1; omega
        rw [e, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem weight_sum (v : Nat) (hv : v < 2 ^ 320) :
    hsum (fun i => v / 2 ^ (64 * i) % 2 ^ 64) 5 = v := by
  simp only [hsum, Nat.reduceMul, Nat.reducePow, Nat.div_one]
  omega

/-! ### The bytes of sum rows -/

section sumbytes
open Dsig.Compiler.SlabSum

def runBytes (r : BitRun) : List UInt8 := u32Bytes r.bits ++ u32Bytes r.words.length ++ r.words.flatMap u32Bytes

def weightWords (v : Nat) : List (BitVec 64) := (List.range 5).map fun i => BitVec.ofNat 64 (v / 2 ^ (64 * i))

def weightBytes (v : Nat) : List UInt8 := (weightWords v).flatMap u64Bytes

def prodBytes (t : ProdTerm) : List UInt8 := weightBytes t.weight ++ runBytes t.a ++ runBytes t.b

def linTermBytes (t : LinTerm) : List UInt8 := weightBytes t.weight ++ runBytes t.run

def sumRowBytes (row : SumRow) : List UInt8 :=
  u32Bytes row.prods.length ++ row.prods.flatMap prodBytes ++ u32Bytes row.lins.length ++ row.lins.flatMap linTermBytes

/-- What the format carries of a run: its bit count, word count and word indices fit a `u32`. -/
def RunFits (r : BitRun) : Prop := r.bits < 2 ^ 32 ∧ r.words.length < 2 ^ 32 ∧ ∀ i ∈ r.words, i < 2 ^ 32

/-- What the format carries of a sum row: counts within a `u32`, weights below `2^320`. -/
def SumFits (row : SumRow) : Prop :=
  row.prods.length < 2 ^ 32 ∧ row.lins.length < 2 ^ 32 ∧
    (∀ t ∈ row.prods, t.weight < 2 ^ 320 ∧ RunFits t.a ∧ RunFits t.b) ∧ ∀ t ∈ row.lins, t.weight < 2 ^ 320 ∧ RunFits t.run

theorem weightWords_len (v : Nat) : (weightWords v).length = 5 := by simp [weightWords]

theorem weightBytes_len (v : Nat) : (weightBytes v).length = 40 := by
  unfold weightBytes; rw [flatMap_u64_len, weightWords_len]

theorem runBytes_len (r : BitRun) : (runBytes r).length = 8 + 4 * r.words.length := by
  unfold runBytes; rw [List.length_append, List.length_append, len_u32, len_u32, flatMap_u32_len]

end sumbytes

theorem one_shl64 (k : UInt64) (hk : k.toNat < 64) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  have hp : 2 ^ k.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt hp]

theorem and_mask (x s : UInt64) (hs : s.toNat < 64) :
    (x &&& (((1 : UInt64) <<< s) - 1)).toNat = x.toNat % 2 ^ s.toNat := by
  have h1 := one_shl64 s hs
  have hp : 1 ≤ 2 ^ s.toNat := Nat.one_le_two_pow
  have h2 : (((1 : UInt64) <<< s) - 1).toNat = 2 ^ s.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; simpa using hp), h1]; rfl
  rw [UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

section model8
open Dsig.Compiler.SlabSum

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_u32s (ws : List Nat) (hw : ∀ i ∈ ws, i < 2 ^ 32) (q : UInt64) (l : List UInt8)
    (h : At m q (ws.flatMap u32Bytes ++ l)) (i : Nat) (hi : i < ws.length) (r : UInt64) (hr : r.toNat = q.toNat + 4 * i) :
    u32At (M m) r = UInt64.ofNat ws[i] := by
  have hsplit : ws.flatMap u32Bytes ++ l
      = (ws.take i).flatMap u32Bytes ++ (u32Bytes ws[i] ++ ((ws.drop (i + 1)).flatMap u32Bytes ++ l)) := by
    have e : ws = ws.take i ++ ws[i] :: ws.drop (i + 1) := by
      have e' := List.take_append_drop i ws
      rw [List.drop_eq_getElem_cons (by omega)] at e'
      exact e'.symm
    have e2 : ws.flatMap u32Bytes = (ws.take i ++ ws[i] :: ws.drop (i + 1)).flatMap u32Bytes :=
      congrArg (List.flatMap u32Bytes) e
    rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
  rw [hsplit] at h
  have hat := (at_split m h).2 r (by rw [hr, flatMap_u32_len]; simp; omega)
  exact at_u32 m hb (hw _ (List.getElem_mem hi)) hat

/-- A run in place: its word count, its end, and the words `runWord` reads adding up to its value. -/
theorem at_run (r : BitRun) (hf : RunFits r) (q : UInt64) (l : List UInt8) (h : At m q (runBytes r ++ l)) :
    u32At (M m) (q + 4) = UInt64.ofNat r.words.length ∧ (runEnd (M m) q).toNat = q.toNat + (runBytes r).length
      ∧ hsum (fun i => (srcWord (M m) 0 q (UInt64.ofNat i)).toNat) r.words.length = r.val m.w := by
  obtain ⟨hbits, hlen, hws⟩ := hf
  have hl := at_len m h
  unfold runBytes at h hl
  simp only [List.append_assoc, List.length_append, len_u32, flatMap_u32_len] at h hl
  have e4 := pos_add q 4 4 rfl (by omega)
  have e8 := pos_add q 8 8 rfl (by omega)
  have r0 := at_u32 m hb hbits h
  have h4 := (at_split m (l1 := u32Bytes r.bits) h).2 (q + 4) (by rw [e4]; simp)
  have r4 := at_u32 m hb hlen h4
  have h8 := (at_split m (l1 := u32Bytes r.words.length) h4).2 (q + 8) (by rw [e8, e4]; simp)
  refine ⟨r4, ?_, ?_⟩
  · unfold runEnd
    have hm : (4 * UInt64.ofNat r.words.length).toNat = 4 * r.words.length := by
      rw [UInt64.toNat_mul]; simp; omega
    rw [r4, UInt64.toNat_add, hm, e8, runBytes_len, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hwv : ∀ i, (m.w (r.words.getD i 0)).toNat < 2 ^ 64 := fun i => (m.w _).isLt
    unfold BitRun.val
    rw [wordsVal_hsum, ← mask_sum _ hwv]
    apply hsum_congr
    intro i hi
    have hidx := at_u32s m hb r.words hws (q + 8) l h8 i hi (q + 8 + 4 * UInt64.ofNat i)
      (by rw [UInt64.toNat_add, UInt64.toNat_mul, e8]; simp <;> omega)
    have hwi : r.words[i] < 2 ^ 32 := hws _ (List.getElem_mem hi)
    have hx : Src.wit (M m) (UInt64.ofNat r.words[i]) = UInt64.ofBitVec (m.w (r.words.getD i 0)) := by
      show UInt64.ofBitVec (m.w (UInt64.ofNat r.words[i]).toNat) = _
      congr 2; simp [List.getD_eq_getElem?_getD, hi]; omega
    have hin : (UInt64.ofNat i).toNat = i := by simp; omega
    have h64 : (64 * UInt64.ofNat i).toNat = 64 * i := by rw [UInt64.toNat_mul]; simp; omega
    have h64' : (64 * UInt64.ofNat i + 64).toNat = 64 * i + 64 := by rw [UInt64.toNat_add, h64]; simp; omega
    have hbn : (UInt64.ofNat r.bits).toNat = r.bits := by simp; omega
    simp only [srcWord, show ((0 : UInt64) == 0) = true from rfl, ite_true, runWord]
    rw [r0, hidx, hx]
    unfold mw
    by_cases c1 : 64 * i + 64 ≤ r.bits
    · rw [ite_t (by rw [UInt64.le_iff_toNat_le, h64', hbn]; exact c1), ite_t c1]; simp
    · rw [ite_f (by rw [UInt64.le_iff_toNat_le, h64', hbn]; exact c1), ite_f c1]
      by_cases c2 : 64 * i < r.bits
      · rw [ite_t (by rw [UInt64.lt_iff_toNat_lt, h64, hbn]; exact c2), ite_t c2]
        have hs : (UInt64.ofNat r.bits - 64 * UInt64.ofNat i).toNat = r.bits - 64 * i := by
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h64, hbn]; omega), h64, hbn]
        rw [and_mask _ _ (by rw [hs]; omega), hs]; simp
      · rw [ite_f (by rw [UInt64.lt_iff_toNat_lt, h64, hbn]; exact c2), ite_f c2]; rfl

/-- A weight in place: the words `srcWord 1` reads add up to it. -/
theorem at_weight (v : Nat) (hv : v < 2 ^ 320) (p : UInt64) (l : List UInt8) (h : At m p (weightBytes v ++ l)) :
    hsum (fun i => (srcWord (M m) 1 p (UInt64.ofNat i)).toNat) 5 = v := by
  rw [← weight_sum v hv]
  have hl := at_len m h
  rw [List.length_append, weightBytes_len] at hl
  apply hsum_congr
  intro i hi
  simp only [srcWord, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
  rw [at_word m hb (weightWords v) p l h i (by rw [weightWords_len]; exact hi) _
    (by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp <;> omega)]
  have hg : (weightWords v).getD i 0 = BitVec.ofNat 64 (v / 2 ^ (64 * i)) := by
    simp [weightWords, List.getD_eq_getElem?_getD, hi]
  rw [hg, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat]

end model8

theorem val5_zero : val5 0 0 0 0 0 = 0 := rfl
theorem val5_one : val5 1 0 0 0 0 = 1 := rfl

theorem linsGo_zero (C : Type) [Src C] (p a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) :
    linsGo C p 0 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 = if eqM a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 then p else bad := by
  rw [linsGo]; simp

theorem linsGo_succ (C : Type) [Src C] (p a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) (n : Nat) (hn : n + 1 < 2 ^ 64) :
    linsGo C p (UInt64.ofNat (n + 1)) a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
      = linsGo C (termEndS C 0 p) (UInt64.ofNat n) a0 a1 a2 a3 a4
          (addM 0 b0 b1 b2 b3 b4 (linLimb C 0 p) (linLimb C 1 p) (linLimb C 2 p) (linLimb C 3 p) (linLimb C 4 p))
          (addM 1 b0 b1 b2 b3 b4 (linLimb C 0 p) (linLimb C 1 p) (linLimb C 2 p) (linLimb C 3 p) (linLimb C 4 p))
          (addM 2 b0 b1 b2 b3 b4 (linLimb C 0 p) (linLimb C 1 p) (linLimb C 2 p) (linLimb C 3 p) (linLimb C 4 p))
          (addM 3 b0 b1 b2 b3 b4 (linLimb C 0 p) (linLimb C 1 p) (linLimb C 2 p) (linLimb C 3 p) (linLimb C 4 p))
          (addM 4 b0 b1 b2 b3 b4 (linLimb C 0 p) (linLimb C 1 p) (linLimb C 2 p) (linLimb C 3 p) (linLimb C 4 p)) := by
  rw [linsGo, dite_f (ofNat_succ_ne n hn), ofNat_succ_sub n hn]

theorem prodsGo_zero (C : Type) [Src C] (p a0 a1 a2 a3 a4 : UInt64) :
    prodsGo C p 0 a0 a1 a2 a3 a4 = linsGo C (p + 4) (u32At C p) a0 a1 a2 a3 a4 0 0 0 0 0 := by
  rw [prodsGo]; simp

theorem prodsGo_succ (C : Type) [Src C] (p a0 a1 a2 a3 a4 : UInt64) (n : Nat) (hn : n + 1 < 2 ^ 64) :
    prodsGo C p (UInt64.ofNat (n + 1)) a0 a1 a2 a3 a4
      = prodsGo C (termEndS C 1 p) (UInt64.ofNat n)
          (addM 0 a0 a1 a2 a3 a4 (prodLimb C 0 p) (prodLimb C 1 p) (prodLimb C 2 p) (prodLimb C 3 p) (prodLimb C 4 p))
          (addM 1 a0 a1 a2 a3 a4 (prodLimb C 0 p) (prodLimb C 1 p) (prodLimb C 2 p) (prodLimb C 3 p) (prodLimb C 4 p))
          (addM 2 a0 a1 a2 a3 a4 (prodLimb C 0 p) (prodLimb C 1 p) (prodLimb C 2 p) (prodLimb C 3 p) (prodLimb C 4 p))
          (addM 3 a0 a1 a2 a3 a4 (prodLimb C 0 p) (prodLimb C 1 p) (prodLimb C 2 p) (prodLimb C 3 p) (prodLimb C 4 p))
          (addM 4 a0 a1 a2 a3 a4 (prodLimb C 0 p) (prodLimb C 1 p) (prodLimb C 2 p) (prodLimb C 3 p) (prodLimb C 4 p)) := by
  rw [prodsGo, dite_f (ofNat_succ_ne n hn), ofNat_succ_sub n hn]

theorem sumGo_zero (C : Type) [Src C] (p : UInt64) (hp : ¬ p = bad) : sumGo C p 0 = p := by
  rw [sumGo]; simp [hp]

theorem sumGo_bad (C : Type) [Src C] (k : UInt64) : sumGo C bad k = bad := by
  rw [sumGo]; simp

theorem modM_add_left {a b : Nat} (c : Nat) (h : a % (2 ^ 320 - 1) = b % (2 ^ 320 - 1)) :
    (c + a) % (2 ^ 320 - 1) = (c + b) % (2 ^ 320 - 1) := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

theorem modM_add_right {a b : Nat} (c : Nat) (h : a % (2 ^ 320 - 1) = b % (2 ^ 320 - 1)) :
    (a + c) % (2 ^ 320 - 1) = (b + c) % (2 ^ 320 - 1) := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

theorem modM_mul_right {a b : Nat} (c : Nat) (h : a % (2 ^ 320 - 1) = b % (2 ^ 320 - 1)) :
    (a * c) % (2 ^ 320 - 1) = (b * c) % (2 ^ 320 - 1) := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem val5_limbs (a0 a1 a2 a3 a4 : UInt64) :
    val5 a0 a1 a2 a3 a4 % 2 ^ 64 = a0.toNat ∧ val5 a0 a1 a2 a3 a4 / 2 ^ 64 % 2 ^ 64 = a1.toNat
      ∧ val5 a0 a1 a2 a3 a4 / 2 ^ 128 % 2 ^ 64 = a2.toNat ∧ val5 a0 a1 a2 a3 a4 / 2 ^ 192 % 2 ^ 64 = a3.toNat
      ∧ val5 a0 a1 a2 a3 a4 / 2 ^ 256 = a4.toNat := by
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt; have := a4.toNat_lt
  unfold val5
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem val5_inj (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) :
    val5 a0 a1 a2 a3 a4 = val5 b0 b1 b2 b3 b4 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  constructor
  · intro h
    obtain ⟨x0, x1, x2, x3, x4⟩ := val5_limbs a0 a1 a2 a3 a4
    obtain ⟨y0, y1, y2, y3, y4⟩ := val5_limbs b0 b1 b2 b3 b4
    rw [h] at x0 x1 x2 x3 x4
    exact ⟨UInt64.toNat_inj.1 (x0.symm.trans y0), UInt64.toNat_inj.1 (x1.symm.trans y1),
      UInt64.toNat_inj.1 (x2.symm.trans y2), UInt64.toNat_inj.1 (x3.symm.trans y3), UInt64.toNat_inj.1 (x4.symm.trans y4)⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

theorem val5_zero_iff (a0 a1 a2 a3 a4 : UInt64) :
    val5 a0 a1 a2 a3 a4 = 0 ↔ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  rw [show (0 : Nat) = val5 0 0 0 0 0 from rfl, val5_inj]

theorem val5_ones_iff (a0 a1 a2 a3 a4 : UInt64) :
    val5 a0 a1 a2 a3 a4 = 2 ^ 320 - 1 ↔ a0 = 0xFFFFFFFFFFFFFFFF ∧ a1 = 0xFFFFFFFFFFFFFFFF ∧ a2 = 0xFFFFFFFFFFFFFFFF
      ∧ a3 = 0xFFFFFFFFFFFFFFFF ∧ a4 = 0xFFFFFFFFFFFFFFFF := by
  rw [show (2 ^ 320 - 1 : Nat) = val5 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF
    0xFFFFFFFFFFFFFFFF from rfl, val5_inj]

/-- `eqM` decides congruence modulo `2^320 - 1`. -/
theorem eqM_ok (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) :
    eqM a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 = true
      ↔ val5 a0 a1 a2 a3 a4 % (2 ^ 320 - 1) = val5 b0 b1 b2 b3 b4 % (2 ^ 320 - 1) := by
  have hA := val5_lt a0 a1 a2 a3 a4
  have hB := val5_lt b0 b1 b2 b3 b4
  have hcase : val5 a0 a1 a2 a3 a4 % (2 ^ 320 - 1) = val5 b0 b1 b2 b3 b4 % (2 ^ 320 - 1)
      ↔ val5 a0 a1 a2 a3 a4 = val5 b0 b1 b2 b3 b4
        ∨ (val5 a0 a1 a2 a3 a4 = 0 ∧ val5 b0 b1 b2 b3 b4 = 2 ^ 320 - 1)
        ∨ (val5 a0 a1 a2 a3 a4 = 2 ^ 320 - 1 ∧ val5 b0 b1 b2 b3 b4 = 0) := by
    generalize val5 a0 a1 a2 a3 a4 = A at *
    generalize val5 b0 b1 b2 b3 b4 = B at *
    omega
  rw [hcase, val5_inj, val5_zero_iff, val5_zero_iff, val5_ones_iff, val5_ones_iff]
  simp only [eqM, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc]

section model9
open Dsig.Compiler.SlabSum

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_runRes (r : BitRun) (hf : RunFits r) (q : UInt64) (l : List UInt8) (h : At m q (runBytes r ++ l)) :
    val5 (runRes (M m) 0 q) (runRes (M m) 1 q) (runRes (M m) 2 q) (runRes (M m) 3 q) (runRes (M m) 4 q) % (2 ^ 320 - 1)
      = r.val m.w % (2 ^ 320 - 1) := by
  obtain ⟨e4, -, hs⟩ := at_run m hb r hf q l h
  simp only [runRes, times, e4]
  rw [horner_ok (M m) 0 q 1 0 0 0 0 r.words.length 0 0 0 0 0 (by have := hf.2.1; omega), hs, val5_zero, val5_one]
  simp

/-- A product term in place: its five limbs are `weight * a * b` reduced, and it ends where its bytes do. -/
theorem at_prod (t : ProdTerm) (hf : t.weight < 2 ^ 320 ∧ RunFits t.a ∧ RunFits t.b) (p : UInt64) (l : List UInt8)
    (h : At m p (prodBytes t ++ l)) :
    val5 (prodLimb (M m) 0 p) (prodLimb (M m) 1 p) (prodLimb (M m) 2 p) (prodLimb (M m) 3 p)
        (prodLimb (M m) 4 p) % (2 ^ 320 - 1)
      = (t.weight * (t.a.val m.w * t.b.val m.w)) % (2 ^ 320 - 1)
      ∧ (termEndS (M m) 1 p).toNat = p.toNat + (prodBytes t).length := by
  obtain ⟨hw, hfa, hfb⟩ := hf
  unfold prodBytes at h
  simp only [List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, weightBytes_len, runBytes_len] at hl
  have e40 := pos_add p 40 40 rfl (by omega)
  have ha := (at_split m h).2 (p + 40) (by rw [e40, weightBytes_len])
  obtain ⟨ea4, eaEnd, -⟩ := at_run m hb t.a hfa (p + 40) _ ha
  have hbq := (at_split m ha).2 (runEnd (M m) (p + 40)) eaEnd
  obtain ⟨eb4, ebEnd, ebs⟩ := at_run m hb t.b hfb _ l hbq
  have hR := at_runRes m hb t.a hfa (p + 40) _ ha
  have hW := at_weight m hb t.weight hw p _ h
  refine ⟨?_, ?_⟩
  · simp only [prodLimb]
    simp only [eb4]
    generalize runRes (M m) 0 (p + 40) = R0 at hR
    generalize runRes (M m) 1 (p + 40) = R1 at hR
    generalize runRes (M m) 2 (p + 40) = R2 at hR
    generalize runRes (M m) 3 (p + 40) = R3 at hR
    generalize runRes (M m) 4 (p + 40) = R4 at hR
    have hS := horner_ok (M m) 0 (runEnd (M m) (p + 40)) R0 R1 R2 R3 R4 t.b.words.length 0 0 0 0 0
      (by have := hfb.2.1; omega)
    simp only [ebs, val5_zero, Nat.mul_zero, Nat.zero_add] at hS
    simp only [times] at hS ⊢
    generalize horner (M m) 0 0 (runEnd (M m) (p + 40)) R0 R1 R2 R3 R4 0 0 0 0 0 (UInt64.ofNat t.b.words.length) = S0 at hS ⊢
    generalize horner (M m) 1 0 (runEnd (M m) (p + 40)) R0 R1 R2 R3 R4 0 0 0 0 0 (UInt64.ofNat t.b.words.length) = S1 at hS ⊢
    generalize horner (M m) 2 0 (runEnd (M m) (p + 40)) R0 R1 R2 R3 R4 0 0 0 0 0 (UInt64.ofNat t.b.words.length) = S2 at hS ⊢
    generalize horner (M m) 3 0 (runEnd (M m) (p + 40)) R0 R1 R2 R3 R4 0 0 0 0 0 (UInt64.ofNat t.b.words.length) = S3 at hS ⊢
    generalize horner (M m) 4 0 (runEnd (M m) (p + 40)) R0 R1 R2 R3 R4 0 0 0 0 0 (UInt64.ofNat t.b.words.length) = S4 at hS ⊢
    rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl, horner_ok (M m) 1 p S0 S1 S2 S3 S4 5 0 0 0 0 0 (by decide), hW,
      val5_zero, Nat.mul_zero, Nat.zero_add, modM_mul_right _ hS, Nat.mul_assoc, modM_mul_right _ hR,
      Nat.mul_comm t.weight, Nat.mul_assoc]
  · unfold termEndS
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    rw [ebEnd, eaEnd, e40]
    simp only [prodBytes, List.length_append, weightBytes_len]
    omega

/-- A linear term in place: its five limbs are `weight * run` reduced. -/
theorem at_linT (t : LinTerm) (hf : t.weight < 2 ^ 320 ∧ RunFits t.run) (p : UInt64) (l : List UInt8)
    (h : At m p (linTermBytes t ++ l)) :
    val5 (linLimb (M m) 0 p) (linLimb (M m) 1 p) (linLimb (M m) 2 p) (linLimb (M m) 3 p)
        (linLimb (M m) 4 p) % (2 ^ 320 - 1)
      = (t.weight * t.run.val m.w) % (2 ^ 320 - 1)
      ∧ (termEndS (M m) 0 p).toNat = p.toNat + (linTermBytes t).length := by
  obtain ⟨hw, hfr⟩ := hf
  unfold linTermBytes at h
  have hl := at_len m h
  simp only [List.length_append, weightBytes_len, runBytes_len] at hl
  have e40 := pos_add p 40 40 rfl (by omega)
  simp only [List.append_assoc] at h
  have ha := (at_split m h).2 (p + 40) (by rw [e40, weightBytes_len])
  obtain ⟨-, eEnd, -⟩ := at_run m hb t.run hfr (p + 40) _ ha
  have hR := at_runRes m hb t.run hfr (p + 40) _ ha
  have hW := at_weight m hb t.weight hw p _ h
  refine ⟨?_, ?_⟩
  · simp only [linLimb]
    generalize runRes (M m) 0 (p + 40) = R0 at hR
    generalize runRes (M m) 1 (p + 40) = R1 at hR
    generalize runRes (M m) 2 (p + 40) = R2 at hR
    generalize runRes (M m) 3 (p + 40) = R3 at hR
    generalize runRes (M m) 4 (p + 40) = R4 at hR
    simp only [times]
    rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl, horner_ok (M m) 1 p R0 R1 R2 R3 R4 5 0 0 0 0 0 (by decide), hW,
      val5_zero, Nat.mul_zero, Nat.zero_add, modM_mul_right _ hR, Nat.mul_comm]
  · unfold termEndS
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    rw [eEnd, e40]
    simp only [linTermBytes, List.length_append, weightBytes_len]
    omega

open Classical in
/-- Linear terms in place, added to `b`, then compared with `a`. -/
theorem at_linsGo (ts : List LinTerm) (hf : ∀ t ∈ ts, t.weight < 2 ^ 320 ∧ RunFits t.run) (hn : ts.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64), At m p (ts.flatMap linTermBytes ++ l) →
      linsGo (M m) p (UInt64.ofNat ts.length) a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
        = if val5 a0 a1 a2 a3 a4 % (2 ^ 320 - 1)
            = (val5 b0 b1 b2 b3 b4 + (ts.map fun t => t.weight * t.run.val m.w).sum) % (2 ^ 320 - 1)
          then UInt64.ofNat (p.toNat + (ts.flatMap linTermBytes).length) else bad := by
  induction ts with
  | nil =>
    intro p l a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h
    simp only [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, linsGo_zero, List.map_nil, List.sum_nil,
      Nat.add_zero, List.flatMap_nil, List.length_nil]
    by_cases e : val5 a0 a1 a2 a3 a4 % (2 ^ 320 - 1) = val5 b0 b1 b2 b3 b4 % (2 ^ 320 - 1)
    · rw [ite_t ((eqM_ok _ _ _ _ _ _ _ _ _ _).2 e), ite_t e]; simp
    · rw [ite_f (fun h' => e ((eqM_ok _ _ _ _ _ _ _ _ _ _).1 h')), ite_f e]
  | cons t ts ih =>
    intro p l a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    obtain ⟨h1, h2⟩ := at_linT m hb t (hf t (by simp)) p _ h
    have hrest := (at_split m h).2 _ h2
    have hn' : ts.length + 1 < 2 ^ 64 := by simp at hn; omega
    rw [List.length_cons, linsGo_succ _ _ _ _ _ _ _ _ _ _ _ _ _ hn',
      ih (fun y hy => hf y (by simp [hy])) (by simp at hn; omega) _ l _ _ _ _ _ _ _ _ _ _ hrest,
      modM_add_right _ (addM_ok _ _ _ _ _ _ _ _ _ _), Nat.add_assoc, modM_add_left _ (modM_add_right _ h1)]
    have hsum : (t :: ts).map (fun t => t.weight * t.run.val m.w) = (t.weight * t.run.val m.w)
        :: ts.map (fun t => t.weight * t.run.val m.w) := rfl
    rw [hsum, List.sum_cons, h2]
    congr 2
    rw [List.flatMap_cons, List.length_append]; simp; omega

open Classical in
/-- Product terms in place, added to `a`, then the row's linear terms. -/
theorem at_prodsGo (ts : List ProdTerm) (hf : ∀ t ∈ ts, t.weight < 2 ^ 320 ∧ RunFits t.a ∧ RunFits t.b)
    (hn : ts.length < 2 ^ 32) (ls : List LinTerm) (hlf : ∀ t ∈ ls, t.weight < 2 ^ 320 ∧ RunFits t.run)
    (hnl : ls.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8) (a0 a1 a2 a3 a4 : UInt64),
      At m p (ts.flatMap prodBytes ++ (u32Bytes ls.length ++ (ls.flatMap linTermBytes ++ l))) →
      prodsGo (M m) p (UInt64.ofNat ts.length) a0 a1 a2 a3 a4
        = if (val5 a0 a1 a2 a3 a4 + (ts.map fun t => t.weight * (t.a.val m.w * t.b.val m.w)).sum) % (2 ^ 320 - 1)
            = (ls.map fun t => t.weight * t.run.val m.w).sum % (2 ^ 320 - 1)
          then UInt64.ofNat (p.toNat + (ts.flatMap prodBytes).length + 4 + (ls.flatMap linTermBytes).length)
          else bad := by
  induction ts with
  | nil =>
    intro p l a0 a1 a2 a3 a4 h
    simp only [List.flatMap_nil, List.nil_append] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32] at hl
    have e4 := pos_add p 4 4 rfl (by omega)
    have r0 := at_u32 m hb hnl h
    have h4 := (at_split m (l1 := u32Bytes ls.length) h).2 (p + 4) (by rw [e4]; simp)
    rw [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, prodsGo_zero, r0,
      at_linsGo m hb ls hlf hnl _ _ _ _ _ _ _ _ _ _ _ _ h4, val5_zero, Nat.zero_add]
    simp only [List.map_nil, List.sum_nil, Nat.add_zero, List.flatMap_nil, List.length_nil, e4]
  | cons t ts ih =>
    intro p l a0 a1 a2 a3 a4 h
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    obtain ⟨h1, h2⟩ := at_prod m hb t (hf t (by simp)) p _ h
    have hrest := (at_split m h).2 _ h2
    have hn' : ts.length + 1 < 2 ^ 64 := by simp at hn; omega
    rw [List.length_cons, prodsGo_succ _ _ _ _ _ _ _ _ hn',
      ih (fun y hy => hf y (by simp [hy])) (by simp at hn; omega) _ l _ _ _ _ _ hrest,
      modM_add_right _ (addM_ok _ _ _ _ _ _ _ _ _ _), Nat.add_assoc, modM_add_left _ (modM_add_right _ h1)]
    have hsum : (t :: ts).map (fun t => t.weight * (t.a.val m.w * t.b.val m.w)) = (t.weight * (t.a.val m.w * t.b.val m.w))
        :: ts.map (fun t => t.weight * (t.a.val m.w * t.b.val m.w)) := rfl
    rw [hsum, List.sum_cons, h2]
    congr 2
    rw [List.flatMap_cons, List.length_append]; simp; omega

omit hb in
theorem prodsVal_sum (w : Nat → BitVec 64) : ∀ ts : List ProdTerm,
    prodsVal w ts = (ts.map fun t => t.weight * (t.a.val w * t.b.val w)).sum := by
  intro ts; induction ts with
  | nil => rfl
  | cons t ts ih => simp [prodsVal_cons, ih]

omit hb in
theorem linsVal_sum (w : Nat → BitVec 64) : ∀ ts : List LinTerm,
    linsVal w ts = (ts.map fun t => t.weight * t.run.val w).sum := by
  intro ts; induction ts with
  | nil => rfl
  | cons t ts ih => simp [linsVal_cons, ih]

open Classical in
/-- One sum row in place, as `sumOne` decides it. -/
theorem at_sumOne (row : SumRow) (hf : SumFits row) (p : UInt64) (l : List UInt8) (h : At m p (sumRowBytes row ++ l)) :
    sumOne (M m) p = if row.Sat 320 m.w then UInt64.ofNat (p.toNat + (sumRowBytes row).length) else bad := by
  obtain ⟨hnp, hnl, hpf, hlf⟩ := hf
  unfold sumRowBytes at h
  simp only [List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  have e4 := pos_add p 4 4 rfl (by omega)
  have r0 := at_u32 m hb hnp h
  have hps := (at_split m (l1 := u32Bytes row.prods.length) h).2 (p + 4) (by rw [e4]; simp)
  unfold sumOne
  rw [r0, at_prodsGo m hb row.prods hpf hnp row.lins hlf hnl _ _ _ _ _ _ _ hps, val5_zero, Nat.zero_add]
  have hsat : ((row.prods.map fun t => t.weight * (t.a.val m.w * t.b.val m.w)).sum % (2 ^ 320 - 1)
      = (row.lins.map fun t => t.weight * t.run.val m.w).sum % (2 ^ 320 - 1)) ↔ row.Sat 320 m.w := by
    unfold SumRow.Sat order; rw [prodsVal_sum, linsVal_sum]
  by_cases hs : row.Sat 320 m.w
  · rw [ite_t (hsat.2 hs), ite_t hs, e4]
    congr 1; simp only [sumRowBytes, List.length_append, len_u32]; omega
  · rw [ite_f (fun h' => hs (hsat.1 h')), ite_f hs]

open Classical in
theorem at_sums (rows : List SumRow) (hf : ∀ r ∈ rows, SumFits r) (hn : rows.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (rows.flatMap sumRowBytes ++ l) →
      sumGo (M m) p (UInt64.ofNat rows.length) =
        if ∀ r ∈ rows, r.Sat 320 m.w then UInt64.ofNat (p.toNat + (rows.flatMap sumRowBytes).length) else bad := by
  induction rows with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [sumGo_zero _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons r rows ih =>
    intro p l h
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    have hlen : (r :: rows).length = rows.length + 1 := rfl
    rw [hlen, sumGo, ite_f (by simpa using not_bad_of_lt p (by simp at hl; omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega),
      at_sumOne m hb r (hf r (by simp)) p _ h]
    by_cases hs : r.Sat 320 m.w
    · rw [ite_t hs]
      have hq : (UInt64.ofNat (p.toNat + (sumRowBytes r).length)).toNat = p.toNat + (sumRowBytes r).length := by
        simp; simp at hl; omega
      rw [ih (fun r' hr' => hf r' (by simp [hr'])) (by simp at hn; omega) _ l ((at_split m h).2 _ hq)]
      by_cases ha : ∀ r' ∈ rows, r'.Sat 320 m.w
      · have : ∀ r' ∈ r :: rows, r'.Sat 320 m.w := fun r' hr' => by
          rcases List.mem_cons.1 hr' with e | e
          · rw [e]; exact hs
          · exact ha r' e
        rw [ite_t ha, ite_t this, hq]
        congr 1; simp; omega
      · have : ¬ ∀ r' ∈ r :: rows, r'.Sat 320 m.w := fun hall => ha (fun r' e => hall r' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ r' ∈ r :: rows, r'.Sat 320 m.w := fun hall => hs (hall r List.mem_cons_self)
      rw [ite_f hs, ite_f this, sumGo_bad]

end model9
/-! ## The check on a circuit's bytes -/

theorem posHdr (hdr e : Nat) (hh : hdr ≤ 40) (he : e < 2 ^ 32) :
    (UInt64.ofNat hdr + 4 * UInt64.ofNat e).toNat = hdr + 4 * e := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

/-- The header of a circuit with sum rows `sums` (`SLBC` v4 when there are any, else v1 or v2),
as the bytes `check` reads before the public words. -/
def verOf (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) : Nat :=
  if sums.isEmpty then (if c.blocks.isEmpty then 1 else 2) else 4

def hdrTail (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) : List UInt8 :=
  if sums.isEmpty then (if c.blocks.isEmpty then [] else u32Bytes c.blocks.length)
  else u32Bytes c.blocks.length ++ u32Bytes sums.length

def hdrBytes4 (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) : List UInt8 :=
  u32Bytes 1128418387 ++ u32Bytes (verOf c sums) ++ u32Bytes c.numWords
    ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length
    ++ u32Bytes c.shoutTables.length ++ u32Bytes c.shoutReads.length ++ hdrTail c sums

/-- The bytes of a circuit with sum rows: `encodeSlbc4`'s, as a list (`toL_encodeSlbc4`). -/
def specBytes4 (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) : List UInt8 :=
  hdrBytes4 c sums ++ (c.pubIoWords.flatMap u32Bytes ++ (c.andRows.flatMap andRowBytes
    ++ (c.mulRows.flatMap mulRowBytes ++ (c.shoutTables.flatMap tableBytes ++ (c.shoutReads.flatMap readBytes
    ++ (c.blocks.flatMap blockBytes ++ (sums.flatMap sumRowBytes ++ [])))))))

theorem specBytes4_nil (c : SlabCircuit) : specBytes4 c [] = specBytes c := by
  simp only [specBytes4, hdrBytes4, hdrTail, verOf, specBytes, List.isEmpty_nil, ite_true, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem hdrBytes4_len (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) :
    (hdrBytes4 c sums).length = if sums.isEmpty then (if c.blocks.isEmpty then 32 else 36) else 40 := by
  unfold hdrBytes4 hdrTail; split <;> (try split) <;> simp

theorem pub_map_iff (pubs : List Nat) (pub : List (BitVec 64)) (w : Nat → BitVec 64) :
    pub = pubs.map w ↔ pub.length = pubs.length ∧ ∀ k (hk : k < pubs.length), w pubs[k] = pub.getD k 0 := by
  constructor
  · rintro rfl; exact ⟨by simp, fun k hk => by simp [List.getD_eq_getElem?_getD, hk]⟩
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro k h1 h2
    rw [List.getElem_map, h k (by simpa using h2)]
    simp [List.getD_eq_getElem?_getD, h1]

theorem posHdrO (o : UInt64) (hdr e : Nat) (hh : hdr ≤ 40) (he : e < 2 ^ 32) (h : o.toNat + hdr + 4 * e < 2 ^ 64) :
    (o + UInt64.ofNat hdr + 4 * UInt64.ofNat e).toNat = o.toNat + hdr + 4 * e := by
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp <;> omega

open Classical in
/-- Where the bytes of a circuit with sum rows `sums` (`SLBC` v4; v1 or v2 without sum rows) stand
at `o` of a byte string, every count and index within the format and every witness-slice table
inside the witness, `checkAt` from `o` to their end with the number of public words decides
`SlabCircuit.Sat` and every sum row's congruence modulo `2^320 - 1` (`SumRow.Sat 320`,
`Dsig.Curves.Circuits.CurveCircuit.Sat`). -/
theorem checkAt_iff (bytes : List UInt8) (o : UInt64) (c : SlabCircuit)
    (sums : List Dsig.Compiler.SlabSum.SumRow) (pub : List (BitVec 64)) (w : Nat → BitVec 64)
    (hat : At ⟨bytes, w, pub⟩ o (specBytes4 c sums)) (hfit : c.FitsU32)
    (htw : ∀ t ∈ c.shoutTables, t.WF c.numWords) (hsf : ∀ r ∈ sums, SumFits r) (hns : sums.length < 2 ^ 32)
    (hlen : bytes.length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    checkAt (M ⟨bytes, w, pub⟩) o (UInt64.ofNat (o.toNat + (specBytes4 c sums).length)) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w ∧ ∀ r ∈ sums, r.Sat 320 w := by
  obtain ⟨hnw, hnp, hpi, hna, haf, hnm, hmf, hnt, htf, hnr, hrf, hnb, hbf⟩ := hfit
  have hws : ∀ t ∈ c.shoutTables, SliceIn t := by
    intro t ht off hs
    have h2 := (htw t ht).2
    rw [hs] at h2
    simp only at h2
    omega
  let m : Model := ⟨bytes, w, pub⟩
  have hb : m.bytes.length < 2 ^ 64 - 1 := hlen
  have h0 : At m o (specBytes4 c sums) := hat
  have hoe := at_len m h0
  have hdl := hdrBytes4_len c sums
  -- the header words
  have hd : ∀ (k : Nat) (v : Nat) (pre post : List UInt8), v < 2 ^ 32 → pre.length = 4 * k →
      At m o (pre ++ (u32Bytes v ++ post)) → u32At (M m) (o + UInt64.ofNat (4 * k)) = UInt64.ofNat v := by
    intro k v pre post hv hpre h
    have := at_len m h; simp at this
    exact at_u32 m hb hv ((at_split m h).2 _ (by rw [UInt64.toNat_add, hpre]; simp <;> omega))
  have h0' := h0
  unfold specBytes4 at h0'
  unfold specBytes4 hdrBytes4 at h0
  simp only [List.append_assoc] at h0
  have r0 := at_u32 m hb (by decide) h0
  have r4 := hd 1 (verOf c sums) (u32Bytes 1128418387) _ (by unfold verOf; split <;> (try split) <;> decide) rfl h0
  have r12 := hd 3 c.pubIoWords.length (u32Bytes 1128418387 ++ u32Bytes (verOf c sums)
    ++ u32Bytes c.numWords) _ hnp rfl (by simpa only [List.append_assoc] using h0)
  have r16 := hd 4 c.andRows.length (u32Bytes 1128418387 ++ u32Bytes (verOf c sums)
    ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length) _ hna rfl (by simpa only [List.append_assoc] using h0)
  have r20 := hd 5 c.mulRows.length (u32Bytes 1128418387 ++ u32Bytes (verOf c sums)
    ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length) _ hnm rfl
    (by simpa only [List.append_assoc] using h0)
  have r24 := hd 6 c.shoutTables.length (u32Bytes 1128418387 ++ u32Bytes (verOf c sums)
    ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length)
    _ hnt rfl (by simpa only [List.append_assoc] using h0)
  have r28 := hd 7 c.shoutReads.length (u32Bytes 1128418387 ++ u32Bytes (verOf c sums)
    ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length
    ++ u32Bytes c.shoutTables.length) _ hnr rfl (by simpa only [List.append_assoc] using h0)
  simp only [show UInt64.ofNat (4 * 1) = 4 from rfl, show UInt64.ofNat (4 * 3) = 12 from rfl,
    show UInt64.ofNat (4 * 4) = 16 from rfl, show UInt64.ofNat (4 * 5) = 20 from rfl,
    show UInt64.ofNat (4 * 6) = 24 from rfl, show UInt64.ofNat (4 * 7) = 28 from rfl] at r4 r12 r16 r20 r24 r28
  -- the version, the header length, the block count and the sum row count as `check` computes them
  have hvh : ∃ hdrN : Nat, hdrN ≤ 40 ∧ (hdrBytes4 c sums).length = hdrN
      ∧ (if u32At (M m) (o + 4) == 4 then (40 : UInt64) else if u32At (M m) (o + 4) == 2 then 36 else 32) = UInt64.ofNat hdrN
      ∧ (if (u32At (M m) (o + 4) == 2 || u32At (M m) (o + 4) == 4) then u32At (M m) (o + 32) else 0) = UInt64.ofNat c.blocks.length
      ∧ (if u32At (M m) (o + 4) == 4 then u32At (M m) (o + 36) else 0) = UInt64.ofNat sums.length
      ∧ (u32At (M m) (o + 4) == 1 || (u32At (M m) (o + 4) == 2
          && (if (u32At (M m) (o + 4) == 2 || u32At (M m) (o + 4) == 4) then u32At (M m) (o + 32) else 0) != 0)
          || (u32At (M m) (o + 4) == 4 && (if u32At (M m) (o + 4) == 4 then u32At (M m) (o + 36) else 0) != 0)) = true := by
    rw [r4]
    have hpre : ∀ v, (u32Bytes 1128418387 ++ u32Bytes v ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length
        ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length ++ u32Bytes c.shoutTables.length
        ++ u32Bytes c.shoutReads.length).length = 4 * 8 := fun _ => rfl
    cases hse : sums.isEmpty
    · have hne : sums ≠ [] := by intro e; simp [e] at hse
      have r32 := hd 8 c.blocks.length _ _ hnb (hpre 4)
        (by simpa only [verOf, hdrTail, hse, Bool.false_eq_true, ite_false, List.append_assoc] using h0)
      have hpre9 : (u32Bytes 1128418387 ++ u32Bytes 4 ++ u32Bytes c.numWords ++ u32Bytes c.pubIoWords.length
          ++ u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length ++ u32Bytes c.shoutTables.length
          ++ u32Bytes c.shoutReads.length ++ u32Bytes c.blocks.length).length = 4 * 9 := rfl
      have r36 := hd 9 sums.length _ _ hns hpre9
        (by simpa only [verOf, hdrTail, hse, Bool.false_eq_true, ite_false, List.append_assoc] using h0)
      simp only [show UInt64.ofNat (4 * 8) = 32 from rfl, show UInt64.ofNat (4 * 9) = 36 from rfl] at r32 r36
      have hv : verOf c sums = 4 := by simp [verOf, hse]
      refine ⟨40, by omega, by rw [hdl, hse]; rfl, by simp [hv], by simp [hv, r32], by simp [hv, r36], ?_⟩
      have hnz : (UInt64.ofNat sums.length != 0) = true := by
        rw [bne_iff_ne, ne_eq]; intro e; have := congrArg UInt64.toNat e; simp at this
        exact hne (List.eq_nil_of_length_eq_zero (by omega))
      simp only [hv, r36, show (UInt64.ofNat 4 == 1) = false from rfl, show (UInt64.ofNat 4 == 2) = false from rfl,
        show (UInt64.ofNat 4 == 4) = true from rfl, ite_true, Bool.false_or, Bool.false_and, Bool.true_and, hnz]
    · have hse' : sums = [] := by simpa using hse
      cases hbe : c.blocks.isEmpty
      · have hne : c.blocks ≠ [] := by intro e; simp [e] at hbe
        have r32 := hd 8 c.blocks.length _ _ hnb (hpre 2)
          (by simpa only [verOf, hdrTail, hse, hbe, Bool.false_eq_true, ite_false, ite_true, List.append_assoc] using h0)
        simp only [show UInt64.ofNat (4 * 8) = 32 from rfl] at r32
        have hv : verOf c sums = 2 := by simp [verOf, hse, hbe]
        refine ⟨36, by omega, by rw [hdl, hse, hbe]; rfl, by simp [hv], by simp [hv, r32], by simp only [hv]; simp [hse'], ?_⟩
        have hnz : (UInt64.ofNat c.blocks.length != 0) = true := by
          rw [bne_iff_ne, ne_eq]; intro e; have := congrArg UInt64.toNat e; simp at this
          exact hne (List.eq_nil_of_length_eq_zero (by omega))
        simp only [hv, r32, show (UInt64.ofNat 2 == 1) = false from rfl, show (UInt64.ofNat 2 == 2) = true from rfl,
          show (UInt64.ofNat 2 == 4) = false from rfl, Bool.or_false, ite_true, ite_false, Bool.false_or,
          Bool.true_and, Bool.false_and, Bool.or_false, hnz, Bool.false_eq_true]
      · have he : c.blocks = [] := by simpa using hbe
        have hv : verOf c sums = 1 := by simp [verOf, hse, hbe]
        refine ⟨32, by omega, by rw [hdl, hse, hbe]; rfl, by simp [hv], by simp [hv, he], by simp only [hv]; simp [hse'], by simp [hv]⟩
  obtain ⟨hdrN, hhN, hhl, hhdr, hnbk, hnsm, hvok⟩ := hvh
  have hsl := at_len m h0'
  simp only [List.length_append, flatMap_u32_len, hhl] at hsl
  -- the sections
  have hsec := (at_split m h0').2 (o + UInt64.ofNat hdrN) (by rw [UInt64.toNat_add]; simp <;> omega)
  have hpubs := at_pub m hb _ c.pubIoWords hpi hnp _ hsec c.pubIoWords.length 0 (by omega)
  have hands := (at_split m hsec).2 (o + UInt64.ofNat hdrN + 4 * UInt64.ofNat c.pubIoWords.length)
    (by rw [flatMap_u32_len, posHdrO o hdrN _ hhN hnp (by omega)]; simp; omega)
  have hand := at_and m hb 0 0 0 0 0 m.w (reads0 m) c.andRows haf hna _ _ hands
  have hp2 : (UInt64.ofNat ((o + UInt64.ofNat hdrN + 4 * UInt64.ofNat c.pubIoWords.length).toNat
      + (c.andRows.flatMap andRowBytes).length)).toNat
      = o.toNat + hdrN + 4 * c.pubIoWords.length + (c.andRows.flatMap andRowBytes).length := by
    have := at_len m hands
    simp only [List.length_append] at this
    rw [posHdrO o hdrN _ hhN hnp (by omega)] at this ⊢
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hmuls := (at_split m hands).2 _ (by rw [hp2, posHdrO o hdrN _ hhN hnp (by omega)])
  have hmul := at_mul m hb c.mulRows hmf hnm _ _ hmuls
  generalize hP3 : UInt64.ofNat ((UInt64.ofNat ((o + UInt64.ofNat hdrN + 4 * UInt64.ofNat c.pubIoWords.length).toNat
      + (c.andRows.flatMap andRowBytes).length)).toNat + (c.mulRows.flatMap mulRowBytes).length) = P3 at hmul
  have hp3 : P3.toNat = o.toNat + hdrN + 4 * c.pubIoWords.length + (c.andRows.flatMap andRowBytes).length
        + (c.mulRows.flatMap mulRowBytes).length := by
    have := at_len m hmuls
    simp only [List.length_append] at this
    rw [hp2] at this
    rw [← hP3, UInt64.toNat_ofNat', hp2, Nat.mod_eq_of_lt (by omega)]
  have htabs := (at_split m hmuls).2 P3 (by rw [hp3, hp2])
  have hts := at_tabSkip m hb c.shoutTables htf hnt c.shoutTables.length P3 _ (Nat.le_refl _) htabs
  rw [List.take_length] at hts
  have hrds := (at_split m htabs).2 _ hts
  have hrd := at_reads m hb 0 0 0 0 0 m.w (reads0 m) c.shoutTables htf hws hnt P3 _ htabs c.shoutReads hrf hnr _ _ hrds
  have hl4 := at_len m hrds
  simp only [List.length_append] at hl4
  have hp4 : (UInt64.ofNat ((tabSkip (M m) P3 (UInt64.ofNat c.shoutTables.length)).toNat
      + (c.shoutReads.flatMap readBytes).length)).toNat
      = P3.toNat + (c.shoutTables.flatMap tableBytes).length + (c.shoutReads.flatMap readBytes).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hts]
  have hblks := (at_split m hrds).2 _ (by rw [hp4, hts])
  have hblk := at_blocks m hb c.shoutTables htf hws hnt P3 _ htabs c.blocks hbf hnb _ _ hblks
  have hl := at_len m hblks
  simp only [List.length_append, List.length_nil, Nat.add_zero] at hl
  generalize hQ4 : UInt64.ofNat ((tabSkip (M m) P3 (UInt64.ofNat c.shoutTables.length)).toNat
      + (c.shoutReads.flatMap readBytes).length) = Q4 at hblk hblks hl hp4
  have hq5 : (UInt64.ofNat (Q4.toNat + (c.blocks.flatMap blockBytes).length)).toNat
      = Q4.toNat + (c.blocks.flatMap blockBytes).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hsums := (at_split m hblks).2 _ hq5
  have hsm := at_sums m hb sums hsf hns _ _ hsums
  have hl5 := at_len m hsums
  simp only [List.length_append, List.length_nil, Nat.add_zero] at hl5
  have hlenv : o.toNat + (specBytes4 c sums).length = P3.toNat + (c.shoutTables.flatMap tableBytes).length
      + (c.shoutReads.flatMap readBytes).length + (c.blocks.flatMap blockBytes).length
      + (sums.flatMap sumRowBytes).length := by
    unfold specBytes4; rw [hp3]; simp only [List.length_append, flatMap_u32_len, List.length_nil]; omega
  have hlenb : ¬ UInt64.ofNat (o.toNat + (specBytes4 c sums).length) = bad := by
    intro e; have := congrArg UInt64.toNat e; simp [bad] at this; omega
  have hbf' : (bad == UInt64.ofNat (o.toNat + (specBytes4 c sums).length)) = false := by
    rw [beq_eq_false_iff_ne]; exact fun e => hlenb e.symm
  have hP3b : (P3 == bad) = false := by
    rw [beq_eq_false_iff_ne]; intro e
    have h1 := congrArg UInt64.toNat e
    have hbt : bad.toNat = 2 ^ 64 - 1 := rfl
    rw [hbt] at h1
    have := hlenv
    omega
  -- the verdict
  show checkAt (M m) _ _ _ = true ↔ _
  unfold checkAt
  dsimp only
  rw [hvok, hhdr, hnbk, hnsm, r0, r12, r16, r20, r24, r28, u32_ne _ _ hnp hpub]
  simp only [show (UInt64.ofNat 1128418387 == magic) = true from rfl, Bool.true_and]
  rw [Dsig.Compiler.SlabGadgets.sat_iff_blocks, pub_map_iff]
  by_cases hpl : c.pubIoWords.length = pub.length
  · simp only [show pub.length = c.pubIoWords.length from hpl.symm, true_and]
    rw [show pubGo (M m) (o + UInt64.ofNat hdrN) 0 = pubGo (M m) (o + UInt64.ofNat hdrN) (UInt64.ofNat 0) from rfl,
      hpubs, hand]
    by_cases ha : ∀ r ∈ c.andRows, r.Sat w
    · rw [ite_t ha, hmul]
      by_cases hm : ∀ r ∈ c.mulRows, r.Sat w
      · rw [ite_t hm, hP3b]
        simp only [Bool.false_eq_true, ite_false]
        rw [hrd, hQ4]
        by_cases hr : ∀ rd ∈ c.shoutReads, rd.SatIn c.shoutTables w w
        · rw [ite_t hr, hblk]
          by_cases hk : ∀ b ∈ c.blocks, b.Sat c.shoutTables w
          · rw [ite_t hk, hsm]
            by_cases hs : ∀ r ∈ sums, r.Sat 320 w
            · rw [ite_t hs]
              have hpos : (UInt64.ofNat (Q4.toNat + (c.blocks.flatMap blockBytes).length)).toNat
                  + (sums.flatMap sumRowBytes).length = o.toNat + (specBytes4 c sums).length := by
                rw [hq5, hlenv, hp4]
              rw [hpos]
              simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq,
                true_and]
              exact ⟨fun h => ⟨⟨fun k hk' => h.1 k hk' (Nat.zero_le _), hk, ha, hm, hr⟩, hs⟩,
                fun h => ⟨fun k hk' _ => h.1.1 k hk', hlenb⟩⟩
            · rw [ite_f hs]
              simp only [hbf', Bool.false_and, Bool.and_false]
              exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 hs⟩
          · rw [ite_f hk, sumGo_bad]
            simp only [hbf', Bool.false_and, Bool.and_false]
            exact ⟨fun h => absurd h (by decide), fun h => absurd h.1.2.1 hk⟩
        · rw [ite_f hr, blockGo_bad, sumGo_bad]
          simp only [hbf', Bool.false_and, Bool.and_false]
          exact ⟨fun h => absurd h (by decide), fun h => absurd h.1.2.2.2.2 hr⟩
      · rw [ite_f hm]
        simp only [beq_self_eq_true, ite_true, readGo_bad, blockGo_bad, sumGo_bad, hbf', Bool.false_and,
          Bool.and_false]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h.1.2.2.2.1 hm⟩
    · rw [ite_f ha, mulGo_bad]
      simp only [beq_self_eq_true, ite_true, readGo_bad, blockGo_bad, sumGo_bad, hbf', Bool.false_and, Bool.and_false]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.1.2.2.1 ha⟩
  · simp only [hpl, decide_false, Bool.false_and]
    simp [Ne.symm hpl]

/-- `checkAt_iff` from the first byte: on the bytes of a circuit with sum rows `sums` (`SLBC` v4;
v1 or v2 without sum rows), every count and index within the format and every witness-slice table
inside the witness, `check` with the byte count and the number of public words decides
`SlabCircuit.Sat` and every sum row's congruence modulo `2^320 - 1`. -/
theorem check_iff_sat4 (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) (pub : List (BitVec 64))
    (w : Nat → BitVec 64) (hfit : c.FitsU32) (htw : ∀ t ∈ c.shoutTables, t.WF c.numWords)
    (hsf : ∀ r ∈ sums, SumFits r) (hns : sums.length < 2 ^ 32)
    (hlen : (specBytes4 c sums).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨specBytes4 c sums, w, pub⟩) (UInt64.ofNat (specBytes4 c sums).length) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w ∧ ∀ r ∈ sums, r.Sat 320 w := by
  have h := checkAt_iff (specBytes4 c sums) 0 c sums pub w ⟨[], [], by simp, rfl⟩ hfit htw hsf hns hlen hpub
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at h
  exact h

/-- `check_iff_sat4` without sum rows: on the bytes of an `SLBC` v1 or v2 circuit, every count and
index within the format and every witness-slice table inside the witness, `check` decides
`SlabCircuit.Sat`. -/
theorem check_iff_sat (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hfit : c.FitsU32)
    (htw : ∀ t ∈ c.shoutTables, t.WF c.numWords)
    (hlen : (specBytes c).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨specBytes c, w, pub⟩) (UInt64.ofNat (specBytes c).length) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w := by
  have h := check_iff_sat4 c [] pub w hfit htw (by simp) (by simp) (by rw [specBytes4_nil]; exact hlen) hpub
  rw [specBytes4_nil] at h
  simpa using h

/-- `check_iff_sat` on the encoder's bytes. -/
theorem check_encode_iff_sat (c : SlabCircuit) (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hfit : c.FitsU32)
    (htw : ∀ t ∈ c.shoutTables, t.WF c.numWords)
    (hlen : (toL (encodeSlabCircuitSlbc c)).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc c), w, pub⟩) (UInt64.ofNat (toL (encodeSlabCircuitSlbc c)).length)
        (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w := by
  rw [toL_encode] at hlen ⊢
  exact check_iff_sat c pub w hfit htw hlen hpub

section encode4
open Dsig.Compiler.SlabSum

theorem toL_pushWeight (buf : ByteArray) (v : Nat) : toL (pushWeight buf v) = toL buf ++ weightBytes v := by
  unfold pushWeight weightBytes weightWords
  rw [toL_foldl (fun i => u64Bytes (BitVec.ofNat 64 (v / 2 ^ (64 * i)))) (fun acc i => toL_pushU64 acc _)]
  simp [List.flatMap_map]

theorem toL_encodeRun (buf : ByteArray) (r : BitRun) : toL (encodeRun buf r) = toL buf ++ runBytes r := by
  unfold encodeRun runBytes
  rw [toL_foldl u32Bytes toL_pushU32, toL_pushU32, toL_pushU32]
  simp [List.append_assoc]

theorem toL_encodeProd (buf : ByteArray) (t : ProdTerm) : toL (encodeProd buf t) = toL buf ++ prodBytes t := by
  simp [encodeProd, prodBytes, toL_encodeRun, toL_pushWeight, List.append_assoc]

theorem toL_encodeLinTerm (buf : ByteArray) (t : LinTerm) : toL (encodeLinTerm buf t) = toL buf ++ linTermBytes t := by
  simp [encodeLinTerm, linTermBytes, toL_encodeRun, toL_pushWeight, List.append_assoc]

theorem toL_encodeSumRow (buf : ByteArray) (row : SumRow) : toL (encodeSumRow buf row) = toL buf ++ sumRowBytes row := by
  unfold encodeSumRow sumRowBytes
  rw [toL_foldl linTermBytes toL_encodeLinTerm, toL_pushU32, toL_foldl prodBytes toL_encodeProd, toL_pushU32]
  simp [List.append_assoc]

/-- The bytes `encodeSlbc4` writes. -/
theorem toL_encodeSlbc4 (c : SlabCircuit) (sums : List SumRow) : toL (encodeSlbc4 c sums) = specBytes4 c sums := by
  cases hs : sums.isEmpty
  · have hne : sums ≠ [] := by intro e; simp [e] at hs
    unfold encodeSlbc4
    rw [if_neg (by simpa using hne)]
    simp only [toL_foldl sumRowBytes toL_encodeSumRow, toL_foldl blockBytes toL_encodeBlock,
      toL_foldl readBytes toL_encodeRead, toL_foldl tableBytes toL_encodeTable, toL_foldl mulRowBytes toL_encodeMulRow,
      toL_foldl andRowBytes toL_encodeAndRow, toL_foldl u32Bytes toL_pushU32, toL_magic]
    simp [specBytes4, hdrBytes4, hdrTail, verOf, hs, List.append_assoc]
  · have he : sums = [] := by simpa using hs
    subst he
    rw [specBytes4_nil, ← toL_encode]
    rfl

end encode4

/-- `check_iff_sat4` on the bytes `encodeSlbc4` writes (`Dsig.Curves.Circuits.encodeCurveCircuit`). -/
theorem check_encode_iff_sat4 (c : SlabCircuit) (sums : List Dsig.Compiler.SlabSum.SumRow) (pub : List (BitVec 64))
    (w : Nat → BitVec 64) (hfit : c.FitsU32) (htw : ∀ t ∈ c.shoutTables, t.WF c.numWords)
    (hsf : ∀ r ∈ sums, SumFits r) (hns : sums.length < 2 ^ 32)
    (hlen : (toL (Dsig.Compiler.SlabSum.encodeSlbc4 c sums)).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (Dsig.Compiler.SlabSum.encodeSlbc4 c sums), w, pub⟩)
        (UInt64.ofNat (toL (Dsig.Compiler.SlabSum.encodeSlbc4 c sums)).length) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w ∧ ∀ r ∈ sums, r.Sat 320 w := by
  rw [toL_encodeSlbc4] at hlen ⊢
  exact check_iff_sat4 c sums pub w hfit htw hsf hns hlen hpub

#assert_std_axioms check_iff_sat4 check_iff_sat check_encode_iff_sat check_encode_iff_sat4

/-! ## Calls: `Keccak-f[1600]` -/


section keccakProofs
open Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabCall

theorem ofNat_add_lit (x k : Nat) (h : x + k < 2 ^ 64) : UInt64.ofNat x + UInt64.ofNat k = UInt64.ofNat (x + k) := by
  apply UInt64.toNat_inj.1; simp <;> omega

theorem lt25 (l : Nat) (h : l < 25) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 ∨ l = 24 := by omega

theorem rotl_ok (x k : UInt64) (hk : k.toNat < 64) : (rotl x k).toBitVec = x.toBitVec.rotateLeft k.toNat := by
  unfold rotl
  by_cases h0 : k = 0
  · subst h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.rotateLeft_def, BitVec.getLsbD_ushiftRight]
  · have hb : (k == 0) = false := by simpa using h0
    have hk0 : k.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.1 (by simpa using e))
    have hsub : (64 - k).toNat = 64 - k.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; rfl
    rw [hb]; simp only [Bool.false_eq_true, ite_false]
    rw [UInt64.toBitVec_or, shl64 _ _ hk, shr64 _ _ (by rw [hsub]; omega), BitVec.rotateLeft_def, Nat.mod_eq_of_lt hk, hsub]

section st
variable (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64)

/-- The state as a function of the lane index. -/
def St : Nat → BitVec 64 := fun j => (lane (UInt64.ofNat j) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24).toBitVec

theorem colP_ok (x : Nat) (hx : x < 5) : (colP (UInt64.ofNat x) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24).toBitVec = colParity (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) x := by
  unfold colP colParity St
  simp only [UInt64.toBitVec_xor]
  simp only [show (5 : UInt64) = UInt64.ofNat 5 from rfl, show (10 : UInt64) = UInt64.ofNat 10 from rfl,
    show (15 : UInt64) = UInt64.ofNat 15 from rfl, show (20 : UInt64) = UInt64.ofNat 20 from rfl,
    ofNat_add_lit x 5 (by omega), ofNat_add_lit x 10 (by omega), ofNat_add_lit x 15 (by omega),
    ofNat_add_lit x 20 (by omega)]

theorem idx_ok (l : Nat) (hl : l < 25) (a : UInt64) (ha : a.toNat < 5) :
    (UInt64.ofNat l % 5 + a) % 5 = UInt64.ofNat ((l % 5 + a.toNat) % 5) := by
  apply UInt64.toNat_inj.1; simp; omega

theorem thetaL_ok (l : Nat) (hl : l < 25) : (thetaL (UInt64.ofNat l) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24).toBitVec = thetaLimb (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) l := by
  unfold thetaL thetaLimb
  rw [idx_ok l hl 4 (by decide), idx_ok l hl 1 (by decide)]
  simp only [UInt64.toBitVec_xor, show UInt64.toNat 4 = 4 from rfl, show UInt64.toNat 1 = 1 from rfl]
  rw [rotl_ok _ _ (by decide), colP_ok (x := (l % 5 + 4) % 5) (hx := by omega),
    colP_ok (x := (l % 5 + 1) % 5) (hx := by omega)]
  rfl

theorem piSrcU_ok (i : Nat) (hi : i < 25) : piSrcU (UInt64.ofNat i) = UInt64.ofNat (Dsig.Emit.MlDsa.piSrc i) := by
  rcases lt25 i hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

end st

theorem rhoOffU_ok (l : Nat) (hl : l < 25) : (rhoOffU (UInt64.ofNat l)).toNat = rhoOff l ∧ rhoOff l < 64 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨
    l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 ∨ l = 24 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> decide

section st2
variable (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64)

theorem rhoPiL_ok (i : Nat) (hi : i < 25) :
    (rhoPiL (UInt64.ofNat i) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24).toBitVec = rhoPiLimb (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) i := by
  unfold rhoPiL rhoPiLimb
  have hp := piSrc_lt i
  obtain ⟨e1, e2⟩ := rhoOffU_ok (Dsig.Emit.MlDsa.piSrc i) hp
  rw [piSrcU_ok i hi, rotl_ok _ _ (by rw [e1]; exact e2), e1, thetaL_ok (l := Dsig.Emit.MlDsa.piSrc i) (hl := hp)]

theorem chiIdx (i : Nat) (hi : i < 25) (a : UInt64) (ha : a.toNat < 5) :
    (UInt64.ofNat i + a) % 5 + 5 * (UInt64.ofNat i / 5) = UInt64.ofNat ((i + a.toNat) % 5 + 5 * (i / 5)) := by
  apply UInt64.toNat_inj.1; simp; omega

/-- `kround` is lane `i` of `keccakRoundBV`. -/
theorem kround_ok (i : Nat) (hi : i < 25) (rc : UInt64) :
    (kround (UInt64.ofNat i) rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24).toBitVec = keccakRoundBV rc.toBitVec (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) i := by
  unfold kround keccakRoundBV
  rw [chiIdx i hi 1 (by decide), chiIdx i hi 2 (by decide)]
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, show UInt64.toNat 1 = 1 from rfl,
    show UInt64.toNat 2 = 2 from rfl]
  rw [rhoPiL_ok (i := i) (hi := hi), rhoPiL_ok (i := (i + 1) % 5 + 5 * (i / 5)) (hi := by omega),
    rhoPiL_ok (i := (i + 2) % 5 + 5 * (i / 5)) (hi := by omega)]
  congr 1
  by_cases h0 : i = 0
  · subst h0; rfl
  · have : (UInt64.ofNat i == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e; have := congrArg UInt64.toNat e; simp at this; omega
    rw [this]; simp [h0]

end st2

theorem rcU_ok (k : Nat) (hk : k < 24) : (rcU (UInt64.ofNat k)).toBitVec = rcF k := by
  have : k < 25 := by omega
  rcases lt25 k this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> first | decide | omega

theorem lane_get (f : Nat → UInt64) (j : Nat) (hj : j < 25) : lane (UInt64.ofNat j) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) (f 24) = f j := by
  rcases lt25 j hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- Rounds `k0 .. k0 + n - 1`. -/
def roundsFrom (k0 n : Nat) (s : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range n).foldl (fun st k => keccakRoundBV (rcF (k0 + k)) st) s

theorem roundsFrom_zero (k0 : Nat) (s : Nat → BitVec 64) : roundsFrom k0 0 s = s := rfl

theorem roundsFrom_succ (k0 n : Nat) (s : Nat → BitVec 64) :
    roundsFrom k0 (n + 1) s = roundsFrom (k0 + 1) n (keccakRoundBV (rcF k0) s) := by
  unfold roundsFrom
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem roundsFrom_congr (k0 : Nat) : ∀ (n : Nat) {s t : Nat → BitVec 64}, (∀ j, j < 25 → s j = t j) →
    ∀ i, i < 25 → roundsFrom k0 n s i = roundsFrom k0 n t i := by
  intro n
  induction n generalizing k0 with
  | zero => intro s t h i hi; exact h i hi
  | succ n ih =>
    intro s t h i hi
    rw [roundsFrom_succ, roundsFrom_succ]
    exact ih (k0 + 1) (fun j hj => keccakRoundBV_congr _ h j) i hi

section st3
variable (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64)

open Classical in
theorem outsOk_ok (C : Type) [Src C] (q r : UInt64) : ∀ m j, j + m = 25 →
    outsOk C q r (UInt64.ofNat j) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 = decide (∀ k, j ≤ k → k < 25 → St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 k = (portW C q r (UInt64.ofNat k)).toBitVec) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj' : j = 25 := by simpa using hj
    subst hj'
    rw [outsOk, dite_f (by decide)]
    symm; apply decide_eq_true; intro k h1 h2; omega
  | succ m ih =>
    intro j hj
    rw [outsOk, dite_eq_left_iff.2 (fun h => absurd (by rw [UInt64.lt_iff_toNat_lt]; simp; omega) h)]
    rw [show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) from by apply UInt64.toNat_inj.1; simp <;> omega,
      ih (j + 1) (by omega)]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
    constructor
    · rintro ⟨h0, h⟩ k h1 h2
      by_cases e : k = j
      · subst e; unfold St; rw [h0]
      · exact h k (by omega) h2
    · intro h
      refine ⟨?_, fun k h1 h2 => h k (by omega) h2⟩
      have := h j (Nat.le_refl _) (by omega)
      unfold St at this
      exact UInt64.toBitVec_inj.1 this

end st3

theorem kround_lanes (rc : UInt64) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) (j : Nat) (hj : j < 25) :
    St (kround 0 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 1 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 2 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 3 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 4 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 5 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 6 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 7 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 8 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 9 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 10 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 11 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 12 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 13 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 14 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 15 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 16 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 17 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 18 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 19 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 20 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 21 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 22 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 23 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 24 rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) j = keccakRoundBV rc.toBitVec (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) j := by
  have h := lane_get (fun i => kround (UInt64.ofNat i) rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) j hj
  unfold St
  exact (congrArg UInt64.toBitVec h).trans (kround_ok s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 j hj rc)

open Classical in
theorem kperm_ok (C : Type) [Src C] (q r : UInt64) : ∀ n, n ≤ 24 → ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64,
    kperm C q r (UInt64.ofNat n) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24
      = decide (∀ k, k < 25 → roundsFrom (24 - n) n (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) k = (portW C q r (UInt64.ofNat k)).toBitVec) := by
  intro n
  induction n with
  | zero =>
    intro _ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24
    rw [kperm, dite_cond_eq_true (by simp), show (0 : UInt64) = UInt64.ofNat 0 from rfl, outsOk_ok s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 C q r 25 0 (by omega)]
    rw [roundsFrom_zero]
    exact decide_eq_decide.2 ⟨fun h k hk => h k (Nat.zero_le _) hk, fun h k _ hk => h k hk⟩
  | succ n ih =>
    intro hn s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24
    rw [kperm, dite_f (ofNat_succ_ne n (by omega)), ofNat_succ_sub n (by omega), ih (by omega)]
    have hr : (24 : UInt64) - UInt64.ofNat (n + 1) = UInt64.ofNat (23 - n) := by
      apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    rw [hr]
    apply decide_eq_decide.2
    have hrc := rcU_ok (23 - n) (by omega)
    have key : ∀ k, k < 25 → roundsFrom (24 - n) n (St (kround 0 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 1 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 2 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 3 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 4 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 5 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 6 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 7 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 8 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 9 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 10 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 11 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 12 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 13 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 14 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 15 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 16 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 17 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 18 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 19 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 20 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 21 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 22 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 23 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 24 (rcU (UInt64.ofNat (23 - n))) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24)) k
        = roundsFrom (24 - (n + 1)) (n + 1) (St s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) k := by
      intro k hk
      rw [roundsFrom_congr (24 - n) n (fun j hj => kround_lanes _ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 j hj) k hk, hrc,
        show 24 - (n + 1) = 23 - n by omega, roundsFrom_succ, show 23 - n + 1 = 24 - n by omega]
    exact ⟨fun h k hk => (key k hk) ▸ h k hk, fun h k hk => (key k hk).symm ▸ h k hk⟩


theorem roundsFrom_keccakF (s : Nat → BitVec 64) : roundsFrom 0 24 s = keccakF s := by
  unfold roundsFrom keccakF keccakFRounds; simp only [Nat.zero_add]

end keccakProofs

/-! ### The call section in place -/

section slclBytes
open Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak

def pairBytes (p : Nat × Nat) : List UInt8 := u32Bytes p.1 ++ u32Bytes p.2

def famBytes (f : Family) : List UInt8 := u32Bytes f.count ++ (f.ins ++ f.outs).flatMap pairBytes

def callBytes (b : CallBlock) : List UInt8 :=
  u32Bytes b.co.tag.toUTF8.size ++ b.co.tag.toUTF8.toList ++ u32Bytes b.co.params.length ++ b.co.params
    ++ u32Bytes b.co.ins ++ u32Bytes b.co.outs ++ u32Bytes b.families.length ++ b.families.flatMap famBytes

/-- The bytes `SlabCall.encode` writes. -/
def slclBytes (c : Circuit) : List UInt8 :=
  u32Bytes 1279478867 ++ (u32Bytes 1 ++ (u32Bytes (specBytes c.base).length ++ (specBytes c.base
    ++ (u32Bytes c.calls.length ++ (c.calls.flatMap callBytes ++ [])))))

/-- A `Keccak-f` block within the format. -/
def KeccakFits (b : CallBlock) : Prop :=
  b.co = keccakFCo ∧ b.families.length < 2 ^ 32 ∧
    ∀ f ∈ b.families, f.count < 2 ^ 32 ∧ f.ins.length = 25 ∧ f.outs.length = 25 ∧
      ∀ p ∈ f.ins ++ f.outs, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32

end slclBytes

theorem flatMap_pair_len (ps : List (Nat × Nat)) : (ps.flatMap pairBytes).length = 8 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pairBytes]; omega

section model10
open Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak

variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_pair (ps : List (Nat × Nat)) (hp : ∀ p ∈ ps, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (q : UInt64) (l : List UInt8)
    (h : At m q (ps.flatMap pairBytes ++ l)) (j : Nat) (hj : j < ps.length) (r : Nat) (hr : r < 2 ^ 32) :
    (portW (M m) q (UInt64.ofNat r) (UInt64.ofNat j)).toBitVec = m.w (portWord r ps[j]) := by
  have hl := at_len m h
  rw [List.length_append, flatMap_pair_len] at hl
  have hsplit : ps.flatMap pairBytes ++ l
      = (ps.take j).flatMap pairBytes ++ (pairBytes ps[j] ++ ((ps.drop (j + 1)).flatMap pairBytes ++ l)) := by
    have e : ps = ps.take j ++ ps[j] :: ps.drop (j + 1) := by
      have e' := List.take_append_drop j ps
      rw [List.drop_eq_getElem_cons (by omega)] at e'
      exact e'.symm
    have e2 : ps.flatMap pairBytes = (ps.take j ++ ps[j] :: ps.drop (j + 1)).flatMap pairBytes :=
      congrArg (List.flatMap pairBytes) e
    rw [e2, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
  rw [hsplit] at h
  have hjn : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h8 : (8 * UInt64.ofNat j).toNat = 8 * j := by rw [UInt64.toNat_mul, hjn]; simp; omega
  have hq1 : (q + 8 * UInt64.ofNat j).toNat = q.toNat + 8 * j := by rw [UInt64.toNat_add, h8]; omega
  have hq2 : (q + 8 * UInt64.ofNat j + 4).toNat = q.toNat + 8 * j + 4 := by rw [UInt64.toNat_add, hq1]; simp; omega
  have htl : ((ps.take j).flatMap pairBytes).length = 8 * j := by rw [flatMap_pair_len]; simp; omega
  have h1 := (at_split m h).2 (q + 8 * UInt64.ofNat j) (by rw [hq1, htl])
  unfold pairBytes at h1
  simp only [List.append_assoc] at h1
  obtain ⟨hp1, hp2⟩ := hp _ (List.getElem_mem hj)
  have e1 := at_u32 m hb hp1 h1
  have e2 := at_u32 m hb hp2 ((at_split m (l1 := u32Bytes ps[j].1) h1).2 (q + 8 * UInt64.ofNat j + 4)
    (by rw [hq2, hq1]; simp))
  unfold portW
  rw [e1, e2]
  show (UInt64.ofBitVec (m.w (UInt64.ofNat ps[j].1 + UInt64.ofNat r * UInt64.ofNat ps[j].2).toNat)).toBitVec = _
  have hrp := prod_le r ps[j].2 hr hp2
  rw [UInt64.toBitVec_ofBitVec]
  congr 1
  unfold portWord
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

omit hb in
theorem getD_map_w (ps : List (Nat × Nat)) (r : Nat) (j : Nat) (hj : j < ps.length) :
    ((ps.map (portWord r)).map m.w).getD j 0 = m.w (portWord r ps[j]) := by
  simp [List.getD_eq_getElem?_getD, hj]

open Classical in
/-- One instance of a `Keccak-f` family in place. -/
theorem at_keccakInst (f : Family) (hi : f.ins.length = 25) (ho : f.outs.length = 25)
    (hp : ∀ p ∈ f.ins ++ f.outs, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (q : UInt64) (l : List UInt8)
    (h : At m q (famBytes f ++ l)) (r : Nat) (hr : r < 2 ^ 32) :
    kperm (M m) (q + 204) (UInt64.ofNat r) 24
      (portW (M m) (q + 4) (UInt64.ofNat r) 0) (portW (M m) (q + 4) (UInt64.ofNat r) 1)
      (portW (M m) (q + 4) (UInt64.ofNat r) 2) (portW (M m) (q + 4) (UInt64.ofNat r) 3)
      (portW (M m) (q + 4) (UInt64.ofNat r) 4) (portW (M m) (q + 4) (UInt64.ofNat r) 5)
      (portW (M m) (q + 4) (UInt64.ofNat r) 6) (portW (M m) (q + 4) (UInt64.ofNat r) 7)
      (portW (M m) (q + 4) (UInt64.ofNat r) 8) (portW (M m) (q + 4) (UInt64.ofNat r) 9)
      (portW (M m) (q + 4) (UInt64.ofNat r) 10) (portW (M m) (q + 4) (UInt64.ofNat r) 11)
      (portW (M m) (q + 4) (UInt64.ofNat r) 12) (portW (M m) (q + 4) (UInt64.ofNat r) 13)
      (portW (M m) (q + 4) (UInt64.ofNat r) 14) (portW (M m) (q + 4) (UInt64.ofNat r) 15)
      (portW (M m) (q + 4) (UInt64.ofNat r) 16) (portW (M m) (q + 4) (UInt64.ofNat r) 17)
      (portW (M m) (q + 4) (UInt64.ofNat r) 18) (portW (M m) (q + 4) (UInt64.ofNat r) 19)
      (portW (M m) (q + 4) (UInt64.ofNat r) 20) (portW (M m) (q + 4) (UInt64.ofNat r) 21)
      (portW (M m) (q + 4) (UInt64.ofNat r) 22) (portW (M m) (q + 4) (UInt64.ofNat r) 23)
      (portW (M m) (q + 4) (UInt64.ofNat r) 24)
      = decide (keccakFCo.Rel ((f.inWords r).map m.w) ((f.outWords r).map m.w)) := by
  have hl := at_len m h
  unfold famBytes at h hl
  simp only [List.length_append, len_u32, flatMap_pair_len, hi, ho] at hl
  simp only [List.append_assoc] at h
  have e4 := pos_add q 4 4 rfl (by omega)
  have hps := (at_split m (l1 := u32Bytes f.count) h).2 (q + 4) (by rw [e4]; simp)
  erw [kperm_ok (M m) (q + 204) (UInt64.ofNat r) 24 (Nat.le_refl _)]
  -- the input lanes
  have hin : ∀ j, j < 25 → St (portW (M m) (q + 4) (UInt64.ofNat r) 0) (portW (M m) (q + 4) (UInt64.ofNat r) 1)
      (portW (M m) (q + 4) (UInt64.ofNat r) 2) (portW (M m) (q + 4) (UInt64.ofNat r) 3)
      (portW (M m) (q + 4) (UInt64.ofNat r) 4) (portW (M m) (q + 4) (UInt64.ofNat r) 5)
      (portW (M m) (q + 4) (UInt64.ofNat r) 6) (portW (M m) (q + 4) (UInt64.ofNat r) 7)
      (portW (M m) (q + 4) (UInt64.ofNat r) 8) (portW (M m) (q + 4) (UInt64.ofNat r) 9)
      (portW (M m) (q + 4) (UInt64.ofNat r) 10) (portW (M m) (q + 4) (UInt64.ofNat r) 11)
      (portW (M m) (q + 4) (UInt64.ofNat r) 12) (portW (M m) (q + 4) (UInt64.ofNat r) 13)
      (portW (M m) (q + 4) (UInt64.ofNat r) 14) (portW (M m) (q + 4) (UInt64.ofNat r) 15)
      (portW (M m) (q + 4) (UInt64.ofNat r) 16) (portW (M m) (q + 4) (UInt64.ofNat r) 17)
      (portW (M m) (q + 4) (UInt64.ofNat r) 18) (portW (M m) (q + 4) (UInt64.ofNat r) 19)
      (portW (M m) (q + 4) (UInt64.ofNat r) 20) (portW (M m) (q + 4) (UInt64.ofNat r) 21)
      (portW (M m) (q + 4) (UInt64.ofNat r) 22) (portW (M m) (q + 4) (UInt64.ofNat r) 23)
      (portW (M m) (q + 4) (UInt64.ofNat r) 24) j = ((f.inWords r).map m.w).getD j 0 := by
    intro j hj
    have hg := lane_get (fun i => portW (M m) (q + 4) (UInt64.ofNat r) (UInt64.ofNat i)) j hj
    have hjl : j < (f.ins ++ f.outs).length := by simp; omega
    have hw := at_pair m hb (f.ins ++ f.outs) hp (q + 4) l hps j hjl r hr
    unfold St
    rw [show (f.inWords r) = f.ins.map (portWord r) from rfl, getD_map_w m f.ins r j (by omega)]
    rw [List.getElem_append_left (by omega)] at hw
    exact (congrArg UInt64.toBitVec hg).trans hw
  have hout : ∀ k, k < 25 → (portW (M m) (q + 204) (UInt64.ofNat r) (UInt64.ofNat k)).toBitVec
      = ((f.outWords r).map m.w).getD k 0 := by
    intro k hk
    have hjl : 25 + k < (f.ins ++ f.outs).length := by simp; omega
    have hw := at_pair m hb (f.ins ++ f.outs) hp (q + 4) l hps (25 + k) hjl r hr
    have hpos : portW (M m) (q + 4) (UInt64.ofNat r) (UInt64.ofNat (25 + k)) = portW (M m) (q + 204) (UInt64.ofNat r) (UInt64.ofNat k) := by
      unfold portW
      have e : q + 4 + 8 * UInt64.ofNat (25 + k) = q + 204 + 8 * UInt64.ofNat k := by
        apply UInt64.toNat_inj.1
        have a1 : (UInt64.ofNat (25 + k)).toNat = 25 + k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have a2 : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, a1, UInt64.toNat_add, UInt64.toNat_add,
          UInt64.toNat_mul, a2]
        simp; omega
      rw [e]
    rw [← hpos, hw, show (f.outWords r) = f.outs.map (portWord r) from rfl, getD_map_w m f.outs r k (by omega),
      List.getElem_append_right (by omega)]
    congr 2; simp [hi]
  rw [Nat.sub_self]
  apply decide_eq_decide.2
  unfold keccakFCo
  simp only [List.length_map]
  have hlen : (f.inWords r).length = 25 ∧ (f.outWords r).length = 25 := by
    simp [Family.inWords, Family.outWords, hi, ho]
  constructor
  · intro h'
    refine ⟨hlen.1, hlen.2, fun k hk => ?_⟩
    rw [← hout k hk, ← h' k hk, roundsFrom_congr 0 24 hin k hk, roundsFrom_keccakF]
  · rintro ⟨-, -, h'⟩ k hk
    rw [hout k hk, h' k hk, roundsFrom_congr 0 24 hin k hk, roundsFrom_keccakF]

open Classical in
theorem at_keccakGo (f : Family) (hc : f.count < 2 ^ 32) (hi : f.ins.length = 25) (ho : f.outs.length = 25)
    (hp : ∀ p ∈ f.ins ++ f.outs, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (q : UInt64) (l : List UInt8)
    (h : At m q (famBytes f ++ l)) : ∀ j r, r + j = f.count →
      keccakGo (M m) q (UInt64.ofNat r) (UInt64.ofNat f.count)
        = decide (∀ r', r ≤ r' → r' < f.count → keccakFCo.Rel ((f.inWords r').map m.w) ((f.outWords r').map m.w)) := by
  intro j
  induction j with
  | zero =>
    intro r hr
    rw [keccakGo, dite_f (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro r' h1 h2; omega
  | succ j ih =>
    intro r hr
    have hlt : UInt64.ofNat r < UInt64.ofNat f.count := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [keccakGo, dite_eq_left_iff.2 (fun h => absurd hlt h), at_keccakInst m hb f hi ho hp q l h r (by omega)]
    have hr1 : UInt64.ofNat r + 1 = UInt64.ofNat (r + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    by_cases hk : keccakFCo.Rel ((f.inWords r).map m.w) ((f.outWords r).map m.w)
    · rw [decide_eq_true hk, ite_t rfl, hr1, ih (r + 1) (by omega)]
      apply decide_eq_decide.2
      constructor
      · intro h' r' h1 h2
        by_cases e : r' = r
        · subst e; exact hk
        · exact h' r' (by omega) h2
      · intro h' r' h1 h2; exact h' r' (by omega) h2
    · rw [decide_eq_false hk, ite_f (by simp)]
      symm; apply decide_eq_false; intro h'; exact hk (h' r (Nat.le_refl _) (by omega))

omit hb in
theorem famBytes_len (f : Family) (hi : f.ins.length = 25) (ho : f.outs.length = 25) : (famBytes f).length = 404 := by
  unfold famBytes; rw [List.length_append, flatMap_pair_len]; simp [hi, ho]

omit hb in
theorem keccakFams_zero (C : Type) [Src C] (p : UInt64) (hp : ¬ p = bad) : keccakFams C p 0 = p := by
  rw [keccakFams]; simp [hp]

omit hb in
theorem keccakFams_bad (C : Type) [Src C] (k : UInt64) : keccakFams C bad k = bad := by
  rw [keccakFams]; simp

open Classical in
theorem at_keccakFams (fs : List Family) (hf : ∀ f ∈ fs, f.count < 2 ^ 32 ∧ f.ins.length = 25 ∧ f.outs.length = 25 ∧
      ∀ p ∈ f.ins ++ f.outs, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (hn : fs.length < 2 ^ 32) :
    ∀ (p : UInt64) (l : List UInt8), At m p (fs.flatMap famBytes ++ l) →
      keccakFams (M m) p (UInt64.ofNat fs.length)
        = if ∀ f ∈ fs, ∀ r, r < f.count → keccakFCo.Rel ((f.inWords r).map m.w) ((f.outWords r).map m.w)
          then UInt64.ofNat (p.toNat + (fs.flatMap famBytes).length) else bad := by
  induction fs with
  | nil =>
    intro p l h
    have hl := at_len m h
    simp [keccakFams_zero _ p (not_bad_of_lt p (by simp at hl; omega))]
  | cons f fs ih =>
    intro p l h
    obtain ⟨hc, hi, ho, hp⟩ := hf f (by simp)
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    have hfl := famBytes_len f hi ho
    simp only [List.length_append, hfl] at hl
    have hlen : (f :: fs).length = fs.length + 1 := rfl
    have hcnt : u32At (M m) p = UInt64.ofNat f.count := by
      have h' := h
      unfold famBytes at h'
      simp only [List.append_assoc] at h'
      exact at_u32 m hb hc h'
    rw [hlen, keccakFams, ite_f (by simpa using not_bad_of_lt p (by omega)),
      dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega), hcnt,
      show (0 : UInt64) = UInt64.ofNat 0 from rfl, at_keccakGo m hb f hc hi ho hp p _ h f.count 0 (by omega)]
    have e404 := pos_add p 404 404 rfl (by omega)
    by_cases hk : ∀ r, r < f.count → keccakFCo.Rel ((f.inWords r).map m.w) ((f.outWords r).map m.w)
    · rw [decide_eq_true (fun r _ hr => hk r hr), ite_t rfl,
        ih (fun f' hf' => hf f' (by simp [hf'])) (by simp at hn; omega) _ l ((at_split m h).2 _ (by rw [e404, hfl]))]
      by_cases ha : ∀ f' ∈ fs, ∀ r, r < f'.count → keccakFCo.Rel ((f'.inWords r).map m.w) ((f'.outWords r).map m.w)
      · have : ∀ f' ∈ f :: fs, ∀ r, r < f'.count → keccakFCo.Rel ((f'.inWords r).map m.w) ((f'.outWords r).map m.w) :=
          fun f' hf' => by
            rcases List.mem_cons.1 hf' with e | e
            · rw [e]; exact hk
            · exact ha f' e
        rw [ite_t ha, ite_t this, e404]
        congr 1; rw [List.flatMap_cons, List.length_append, hfl]; omega
      · have : ¬ ∀ f' ∈ f :: fs, ∀ r, r < f'.count → keccakFCo.Rel ((f'.inWords r).map m.w) ((f'.outWords r).map m.w) :=
          fun h' => ha (fun f' e => h' f' (List.mem_cons_of_mem _ e))
        rw [ite_f ha, ite_f this]
    · have : ¬ ∀ f' ∈ f :: fs, ∀ r, r < f'.count → keccakFCo.Rel ((f'.inWords r).map m.w) ((f'.outWords r).map m.w) :=
        fun h' => hk (h' f List.mem_cons_self)
      rw [decide_eq_false (fun h' => hk (fun r hr => h' r (Nat.zero_le _) hr)), ite_f (by simp), ite_f this]


omit hb in
theorem keccakTag_bytes : keccakFCo.tag.toUTF8.toList
    = u32Bytes 1667458411 ++ u32Bytes 1714252641 ++ u32Bytes 808465969 := by decide +kernel

end model10

/-! ## Calls: add-rotate-xor programs, the values -/

section arxValues

/-- `x` holds the `w`-bit value `v`. -/
def Rep {w : Nat} (x : UInt64) (v : BitVec w) : Prop := x.toNat = v.toNat

theorem wmask_nat (w : Nat) (hw : w = 32 ∨ w = 64) : (wmask (UInt64.ofNat w)).toNat = 2 ^ w - 1 := by
  rcases hw with rfl | rfl <;> rfl

theorem and_wmask (w : Nat) (hw : w = 32 ∨ w = 64) (x : UInt64) :
    (x &&& wmask (UInt64.ofNat w)).toNat = x.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, wmask_nat w hw, Nat.and_two_pow_sub_one_eq_mod]

theorem pow_dvd64 (w : Nat) (hw : w = 32 ∨ w = 64) : 2 ^ w ∣ 2 ^ 64 := by
  rcases hw with rfl | rfl <;> decide

theorem rep_lt {w : Nat} {x : UInt64} {v : BitVec w} (h : Rep x v) : x.toNat < 2 ^ w := by
  unfold Rep at h; rw [h]; exact v.isLt

theorem rep_add (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep ((a + b) &&& wmask (UInt64.ofNat w)) (va + vb) := by
  unfold Rep at *
  rw [and_wmask w hw, UInt64.toNat_add, BitVec.toNat_add, ha, hb, Nat.mod_mod_of_dvd _ (pow_dvd64 w hw)]

theorem rep_sub (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep ((a - b) &&& wmask (UInt64.ofNat w)) (va - vb) := by
  have hb' := rep_lt hb
  unfold Rep at *
  rw [and_wmask w hw, UInt64.toNat_sub, BitVec.toNat_sub, ha, hb]
  have := va.isLt; have := vb.isLt
  rcases hw with rfl | rfl <;> omega

theorem rep_mul (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep ((a * b) &&& wmask (UInt64.ofNat w)) (va * vb) := by
  unfold Rep at *
  rw [and_wmask w hw, UInt64.toNat_mul, BitVec.toNat_mul, ha, hb, Nat.mod_mod_of_dvd _ (pow_dvd64 w hw)]

theorem rep_xor {w : Nat} {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) : Rep (a ^^^ b) (va ^^^ vb) := by
  unfold Rep at *; rw [UInt64.toNat_xor, BitVec.toNat_xor, ha, hb]

theorem rep_and {w : Nat} {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) : Rep (a &&& b) (va &&& vb) := by
  unfold Rep at *; rw [UInt64.toNat_and, BitVec.toNat_and, ha, hb]

theorem rep_ofNat (w : Nat) (hw : w = 32 ∨ w = 64) (c : BitVec w) : Rep (UInt64.ofNat c.toNat) c := by
  unfold Rep; have := c.isLt; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]; rcases hw with rfl | rfl <;> omega

theorem rep_mulhi (w : Nat) (hw : w = 32 ∨ w = 64) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) :
    Rep (if UInt64.ofNat w == 32 then (a * b) >>> 32 else mulHi a b) (Dsig.Compiler.Arx.mulHigh va vb) := by
  have h1 := rep_lt ha; have h2 := rep_lt hb
  unfold Rep at *
  unfold Dsig.Compiler.Arx.mulHigh
  rcases hw with rfl | rfl
  · simp only [show (UInt64.ofNat 32 == 32) = true from rfl, ite_true]
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.mod_eq_of_lt (by
      calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ 64 := by decide), BitVec.toNat_ofNat, ha, hb]
    simp [Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    calc va.toNat * vb.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' va.isLt vb.isLt
      _ = 2 ^ 32 * 2 ^ 32 := rfl
  · simp only [show (UInt64.ofNat 64 == 32) = false from rfl, Bool.false_eq_true, ite_false]
    rw [mulHi_ok, BitVec.toNat_ofNat, ha, hb, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' va.isLt vb.isLt

theorem rep_ltu (w : Nat) {a b : UInt64} {va vb : BitVec w} (ha : Rep a va) (hb : Rep b vb) (hw : w = 32 ∨ w = 64) :
    Rep (if a < b then 1 else 0) (Dsig.Compiler.Arx.ltWord va vb) := by
  unfold Rep at *
  unfold Dsig.Compiler.Arx.ltWord
  have e : (a < b) ↔ va.ult vb = true := by rw [UInt64.lt_iff_toNat_lt, ha, hb, BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases h : a < b
  · rw [if_pos h, if_pos (e.1 h)]; rcases hw with rfl | rfl <;> rfl
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]; rfl

theorem sar32_gen (x u : UInt32) (hu : u.toNat < 32) : (sar32 x u).toBitVec = x.toBitVec.sshiftRight u.toNat := by
  unfold sar32
  by_cases hm : x ≥ 0x80000000
  · have hmsb : x.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]; simp; have := UInt32.le_iff_toNat_le.1 hm; simpa using this
    rw [if_pos hm, BitVec.sshiftRight_eq_of_msb_true hmsb, UInt32.toBitVec_not, shr32 _ _ hu, UInt32.toBitVec_not]
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]; simp
      have : ¬ (2147483648 : UInt32).toNat ≤ x.toNat := fun h' => hm (UInt32.le_iff_toNat_le.2 h')
      simp at this; omega
    rw [if_neg hm, BitVec.sshiftRight_eq_of_msb_false hmsb, shr32 _ _ hu]

theorem rep_sar (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep (sarW (UInt64.ofNat w) a (UInt64.ofNat k)) (va.sshiftRight k) := by
  have h1 := rep_lt ha
  unfold Rep at *
  unfold sarW
  rcases hw with rfl | rfl
  · simp only [show (UInt64.ofNat 32 == 32) = true from rfl, ite_true]
    have hx : a.toUInt32.toBitVec = va := by
      apply BitVec.eq_of_toNat_eq; simp; rw [Nat.mod_eq_of_lt h1, ha]
    have hk' : (UInt64.ofNat k).toUInt32.toNat = k := by simp; omega
    rw [UInt32.toNat_toUInt64, ← UInt32.toNat_toBitVec, sar32_gen _ _ (by omega), hx, hk']
  · simp only [show (UInt64.ofNat 64 == 32) = false from rfl, Bool.false_eq_true, ite_false]
    have hx : a.toBitVec = va := by apply BitVec.eq_of_toNat_eq; simpa using ha
    have hk' : (UInt64.ofNat k).toNat = k := by simp; omega
    rw [← UInt64.toNat_toBitVec, sar_gen _ _ (by omega), hx, hk']

theorem rep_rotr (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep (rotrW (UInt64.ofNat w) a (UInt64.ofNat k)) (va.rotateRight k) := by
  have h1 := rep_lt ha
  unfold Rep at *
  unfold rotrW
  rcases hw with rfl | rfl
  · simp only [show (UInt64.ofNat 32 == 32) = true from rfl, ite_true]
    have hx : a.toUInt32.toBitVec = va := by
      apply BitVec.eq_of_toNat_eq; simp; rw [Nat.mod_eq_of_lt h1, ha]
    have hk' : (UInt64.ofNat k).toUInt32.toNat = k := by simp; omega
    rw [UInt32.toNat_toUInt64, ← UInt32.toNat_toBitVec, rot32_gen _ _ (by omega), hx, hk']
  · simp only [show (UInt64.ofNat 64 == 32) = false from rfl, Bool.false_eq_true, ite_false]
    have hx : a.toBitVec = va := by apply BitVec.eq_of_toNat_eq; simpa using ha
    have hk' : (UInt64.ofNat k).toNat = k := by simp; omega
    rw [← UInt64.toNat_toBitVec, rot_gen _ _ (by omega), hx, hk']

theorem rep_shr (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep (a >>> UInt64.ofNat k) (va >>> k) := by
  unfold Rep at *
  have hk' : (UInt64.ofNat k).toNat = k := by simp; rcases hw with rfl | rfl <;> omega
  rw [← UInt64.toNat_toBitVec, shr64 _ _ (by rw [hk']; rcases hw with rfl | rfl <;> omega), hk', BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, ha]

theorem rep_shl (w : Nat) (hw : w = 32 ∨ w = 64) {a : UInt64} {va : BitVec w} (ha : Rep a va) (k : Nat) (hk : k < w) :
    Rep ((a <<< UInt64.ofNat k) &&& wmask (UInt64.ofNat w)) (va <<< k) := by
  unfold Rep at *
  have hk' : (UInt64.ofNat k).toNat = k := by simp; rcases hw with rfl | rfl <;> omega
  rw [and_wmask w hw, ← UInt64.toNat_toBitVec, shl64 _ _ (by rw [hk']; rcases hw with rfl | rfl <;> omega), hk',
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec, ha, Nat.mod_mod_of_dvd _ (pow_dvd64 w hw)]

end arxValues

/-! ## Calls: add-rotate-xor programs, the bytes -/

section arxBytes
open Dsig.Compiler.Arx

theorem u32le_eq (n : Nat) : u32le n = u32Bytes n := by
  simp [u32le, u32Bytes, List.range_succ]

theorem u64le_split (n : Nat) : u64le n = u32Bytes (n % 4294967296) ++ u32Bytes (n / 4294967296) := by
  simp only [u64le, u32Bytes, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceMul, Nat.reducePow, Nat.div_one, List.cons.injEq, and_true]
  refine ⟨congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega),
    trivial, congrArg _ (by omega), congrArg _ (by omega), congrArg _ (by omega)⟩

end arxBytes

section model11
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_u64le {p : UInt64} {n : Nat} {l : List UInt8} (hn : n < 2 ^ 64) (h : At m p (u64le n ++ l)) :
    u64At (M m) p = UInt64.ofNat n := by
  rw [u64le_split, List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  unfold u64At
  rw [at_u32 m hb (by omega) h, at_u32 m hb (by omega) ((at_split m h).2 (p + 4) (by rw [UInt64.toNat_add]; simp; omega))]
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', show (4294967296 : UInt64).toNat = 4294967296 from rfl,
    Nat.reducePow]
  omega

end model11

/-! ## Calls: add-rotate-xor programs, the ops -/

section model12
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

theorem at_f32 {o : UInt64} {pre post : List UInt8} {v : Nat} (hv : v < 2 ^ 32) (h : At m o (pre ++ (u32Bytes v ++ post))) :
    u32At (M m) (o + UInt64.ofNat pre.length) = UInt64.ofNat v := by
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  exact at_u32 m hb hv ((at_split m h).2 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem at_f64 {o : UInt64} {pre post : List UInt8} {n : Nat} (hn : n < 2 ^ 64) (h : At m o (pre ++ (u64le n ++ post))) :
    u64At (M m) (o + UInt64.ofNat pre.length) = UInt64.ofNat n := by
  have hl := at_len m h
  simp only [List.length_append, u64le, List.length_map, List.length_range] at hl
  exact at_u64le m hb hn ((at_split m h).2 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem at_b8 {o : UInt64} {pre post : List UInt8} {b : UInt8} (h : At m o (pre ++ (b :: post))) :
    byte (M m) (o + UInt64.ofNat pre.length) = b.toUInt64 := by
  have hl := at_len m h
  simp only [List.length_append, List.length_cons] at hl
  exact at_byte m ((at_split m h).2 _ (by rw [UInt64.toNat_add]; simp; omega))

theorem at_f32k {o : UInt64} {pre post : List UInt8} {v : Nat} (k : UInt64) (hk : k.toNat = pre.length) (hv : v < 2 ^ 32)
    (h : At m o (pre ++ (u32Bytes v ++ post))) : u32At (M m) (o + k) = UInt64.ofNat v := by
  have := at_f32 m hb hv h; rwa [show UInt64.ofNat pre.length = k by rw [← hk]; simp] at this

theorem at_f64k {o : UInt64} {pre post : List UInt8} {n : Nat} (k : UInt64) (hk : k.toNat = pre.length) (hn : n < 2 ^ 64)
    (h : At m o (pre ++ (u64le n ++ post))) : u64At (M m) (o + k) = UInt64.ofNat n := by
  have := at_f64 m hb hn h; rwa [show UInt64.ofNat pre.length = k by rw [← hk]; simp] at this

/-- What the registers of an instance read: `regW` of index `i < n` holds register `i` of `vs`. -/
def RegsOk {w : Nat} (pk q f r ad : UInt64) (vs : List (BitVec w)) (n : Nat) : Prop :=
  ∀ i, i < n → Rep (regW (M m) pk q f r ad (UInt64.ofNat i)) (vs.getD i 0)

omit hb in
theorem byte_ofNat_lt (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toUInt64 = UInt64.ofNat k := by
  apply UInt64.toNat_inj.1; simp; omega

theorem at_sh {w : Nat} (hw : w = 32 ∨ w = 64) (sh : Sh) (hs : sh.below w = true) {q : UInt64} {l : List UInt8}
    (h : At m q ([sh.code.1, UInt8.ofNat sh.code.2] ++ l)) {x : UInt64} {v : BitVec w} (hx : Rep x v) :
    Rep (shW (M m) (UInt64.ofNat w) q x) (sh.eval v) := by
  have h0 := at_b8 m hb (pre := []) h
  have h1 := at_b8 m hb (pre := [sh.code.1]) (by simpa using h)
  simp only [List.length_nil, List.length_singleton, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
    show UInt64.ofNat 1 = 1 from rfl] at h0 h1
  have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> omega
  unfold shW
  cases sh with
  | id => simp only [Sh.code] at h0; rw [h0]; simpa [Sh.eval] using hx
  | rotr k =>
    simp only [Sh.below, decide_eq_true_eq] at hs
    simp only [Sh.code] at h0 h1
    rw [h0, h1, byte_ofNat_lt k (by omega)]
    simp only [show ((1 : UInt8).toUInt64 == 1) = true from rfl, ite_true, Sh.eval]
    exact rep_rotr w hw hx k hs
  | shr k =>
    simp only [Sh.below, decide_eq_true_eq] at hs
    simp only [Sh.code] at h0 h1
    rw [h0, h1, byte_ofNat_lt k (by omega)]
    simp only [show ((2 : UInt8).toUInt64 == 1) = false from rfl, show ((2 : UInt8).toUInt64 == 2) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true, Sh.eval]
    exact rep_shr w hw hx k hs
  | shl k =>
    simp only [Sh.below, decide_eq_true_eq] at hs
    simp only [Sh.code] at h0 h1
    rw [h0, h1, byte_ofNat_lt k (by omega)]
    simp only [show ((3 : UInt8).toUInt64 == 1) = false from rfl, show ((3 : UInt8).toUInt64 == 2) = false from rfl,
      show ((3 : UInt8).toUInt64 == 3) = true from rfl, Bool.false_eq_true, ite_false, ite_true, Sh.eval]
    exact rep_shl w hw hx k hs

end model12

section model13
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem linArx_zero (C : Type) [Src C] (pk q f r ad w t acc : UInt64) : linArx C pk q f r ad w t acc 0 = acc := by
  rw [linArx]; simp

/-- The terms of a `lin` op in place. -/
theorem at_linArx {w : Nat} (hw : w = 32 ∨ w = 64) (pk q f r ad : UInt64) (vs : List (BitVec w)) (n : Nat)
    (hr : RegsOk m pk q f r ad vs n) :
    ∀ (ts : List (Nat × Sh)), (∀ t ∈ ts, t.1 < n ∧ t.1 < 2 ^ 32 ∧ t.2.below w = true) → ts.length < 2 ^ 32 →
    ∀ (t : UInt64) (l : List UInt8) (acc : UInt64) (c : BitVec w),
      At m t ((ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l) → Rep acc c →
      Rep (linArx (M m) pk q f r ad (UInt64.ofNat w) t acc (UInt64.ofNat ts.length))
        (ts.foldl (fun a t => a ^^^ t.2.eval (vs.getD t.1 0)) c) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ t l acc c _ hc
    rw [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, linArx_zero]; exact hc
  | cons e ts ih =>
    intro hts hn t l acc c h hc
    obtain ⟨he1, he2, he3⟩ := hts e (by simp)
    simp only [List.flatMap_cons, List.append_assoc] at h
    rw [u32le_eq e.1] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32, List.length_cons, List.length_nil] at hl
    have hi := at_f32 m hb (pre := []) he2 (by simpa using h)
    simp only [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hi
    have hsh := at_split m (l1 := u32Bytes e.1) h
    have h4 := hsh.2 (t + 4) (by rw [UInt64.toNat_add]; simp; omega)
    have hs := at_sh m hb hw e.2 he3 (l := (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l)
      (by simpa [List.append_assoc] using h4) (hr e.1 he1)
    have h6 := (at_split m (l1 := [e.2.code.1, UInt8.ofNat e.2.code.2]) (by simpa [List.append_assoc] using h4)).2
      (t + 6) (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    have hn' : ts.length + 1 < 2 ^ 64 := by simp at hn; omega
    rw [List.length_cons, linArx, dite_f (ofNat_succ_ne _ hn'), ofNat_succ_sub _ hn', hi]
    rw [show (t + 4 : UInt64) = t + 4 from rfl] at hs
    exact ih (fun t' ht' => hts t' (by simp [ht'])) (by simp at hn; omega) _ l _ _ h6
      (rep_xor hc hs)

end model13

section model14
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem lin_terms_len {w : Nat} (ts : List (Nat × Sh)) :
    (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]).length = 6 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons, List.length_append, ih]; simp [u32le]; omega

/-- What the format carries of an op: a `lin` op's term count fits a `u32`. -/
def OpFits {w : Nat} : Op w → Prop
  | .lin _ ts => ts.length < 2 ^ 32
  | _ => True

/-- **An op in place is `evalOp` of the registers**, and `opLenA` its byte count. -/
theorem at_opVal {w : Nat} (hw : w = 32 ∨ w = 64) (pk q f r ad : UInt64) (vs : List (BitVec w)) (n : Nat)
    (hn : n < 2 ^ 32) (hr : RegsOk m pk q f r ad vs n) (hq : u32At (M m) (q + 8) = UInt64.ofNat w)
    (op : Op w) (hop : op.WF n) (hfit : OpFits op) (o : UInt64) (l : List UInt8) (h : At m o (encodeOp op ++ l)) :
    Rep (opVal (M m) pk q f r ad o) (evalOp vs op) ∧ (opLenA (M m) o).toNat = (encodeOp op).length := by
  have hw64 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by rcases hw with rfl | rfl <;> omega)
  have hl := at_len m h
  unfold opVal opLenA
  dsimp only
  rw [hq]
  cases op with
  | add i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [0]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [0] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_add w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | addc i c =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [1]) (v := i) 1 rfl (by omega) h,
      at_f64k m hb (pre := [1] ++ u32Bytes i) (n := c.toNat) 5 rfl (by have := c.isLt; omega)
        (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_add w hw (hr i hop) (rep_ofNat w hw c), by simp [encodeOp, u32le_eq, u64le]⟩
  | lin c ts =>
    simp only [Op.WF] at hop
    simp only [OpFits] at hfit
    have hE : (encodeOp (Op.lin c ts)).length = 13 + 6 * ts.length := by
      simp only [encodeOp, List.length_append, List.length_singleton]
      rw [lin_terms_len]; simp [u32le, u64le]; omega
    simp only [encodeOp, List.append_assoc] at h
    rw [u32le_eq ts.length] at h
    have hl8 : (u64le c.toNat).length = 8 := by simp [u64le]
    have hlen := at_len m h
    simp only [List.length_append, hl8, len_u32, lin_terms_len, List.length_singleton] at hlen
    rw [at_byte m h, at_f64k m hb (pre := [2]) (n := c.toNat) 1 rfl (by have := c.isLt; omega) h,
      at_f32k m hb (pre := [2] ++ u64le c.toNat) (v := ts.length) 9 (by simp [hl8]) hfit
        (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    have h13 : At m (o + 13) ((ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l) :=
      (at_split m (l1 := [2] ++ (u64le c.toNat ++ u32Bytes ts.length))
        (l2 := (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ l)
        (by simpa only [List.append_assoc] using h)).2 (o + 13)
        (by rw [UInt64.toNat_add]; simp only [List.length_append, hl8, len_u32, List.length_singleton]; simp; omega)
    refine ⟨at_linArx m hb hw pk q f r ad vs n hr ts (fun t ht => ⟨(hop t ht).1, by have := (hop t ht).1; omega,
      (hop t ht).2⟩) hfit (o + 13) l _ c h13 (rep_ofNat w hw c), ?_⟩
    rw [hE, UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  | andx i j k =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [3]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [3] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h),
      at_f32k m hb (pre := [3] ++ u32Bytes i ++ u32Bytes j) (v := k) 9 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_xor (rep_and (hr i hop.1) (hr j hop.2.1)) (hr k hop.2.2), by simp [encodeOp, u32le_eq]⟩
  | mul i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [4]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [4] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_mul w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | mulhi i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [5]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [5] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_mulhi w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | copy i =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [6]) (v := i) 1 rfl (by omega) h]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨hr i hop, by simp [encodeOp, u32le_eq]⟩
  | sub i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [7]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [7] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_sub w hw (hr i hop.1) (hr j hop.2), by simp [encodeOp, u32le_eq]⟩
  | ltu i j =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [8]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [8] ++ u32Bytes i) (v := j) 5 rfl (by omega) (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_ltu w (hr i hop.1) (hr j hop.2) hw, by simp [encodeOp, u32le_eq]⟩
  | andc i c =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    rw [at_byte m h, at_f32k m hb (pre := [9]) (v := i) 1 rfl (by omega) h,
      at_f64k m hb (pre := [9] ++ u32Bytes i) (n := c.toNat) 5 rfl (by have := c.isLt; omega)
        (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_and (hr i hop) (rep_ofNat w hw c), by simp [encodeOp, u32le_eq, u64le]⟩
  | sar i k =>
    simp only [Op.WF] at hop
    simp only [encodeOp, u32le_eq, List.append_assoc] at h hl
    have hk64 : k < 2 ^ 32 := by rcases hw with rfl | rfl <;> omega
    rw [at_byte m h, at_f32k m hb (pre := [10]) (v := i) 1 rfl (by omega) h,
      at_f32k m hb (pre := [10] ++ u32Bytes i) (v := k) 5 rfl hk64 (by simp only [List.append_assoc]; exact h)]
    simp (config := { decide := true }) only [ite_true, ite_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
    exact ⟨rep_sar w hw (hr i hop.1) k hop.2, by simp [encodeOp, u32le_eq]⟩

end model14

section model15
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem getD_append_len' {w : Nat} (vs : List (BitVec w)) (x : BitVec w) (i : Nat) (hi : i = vs.length) :
    (vs ++ [x]).getD i 0 = x := by
  subst hi; simp [List.getD_eq_getElem?_getD]

omit hb in
theorem arxOps_zero (C : Type) [Src C] (pk q f r ad o j : UInt64) : arxOps C pk q f r ad o j 0 = o := by
  rw [arxOps]; simp

/-- What an instance's input registers read: register `i < ni` holds input `i`. -/
def InOk {w : Nat} (pk q f r ad : UInt64) (inp : List (BitVec w)) (ni : Nat) : Prop :=
  ∀ i, i < ni → Rep (regW (M m) pk q f r ad (UInt64.ofNat i)) (inp.getD i 0)

omit hb in
theorem regW_adv (pk q f r ad : UInt64) (ni i : Nat) (hq : u32At (M m) (q + 12) = UInt64.ofNat ni) (hni : ni ≤ i)
    (hi : i < 2 ^ 32) : regW (M m) pk q f r ad (UInt64.ofNat i) = Src.wit (M m) (ad + UInt64.ofNat (i - ni)) := by
  unfold regW
  dsimp only
  rw [hq, if_neg (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)]
  congr 2
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega

open Classical in
/-- **The ops of an instance in place**: every advice word is checked against its op on the
registers before it, so the check passes exactly when the advice words are the registers
`evalOps` writes. -/
theorem at_arxOps {w : Nat} (hw : w = 32 ∨ w = 64) (pk q f r ad : UInt64) (ni : Nat) (hni : ni < 2 ^ 32)
    (hq8 : u32At (M m) (q + 8) = UInt64.ofNat w) (hq12 : u32At (M m) (q + 12) = UInt64.ofNat ni)
    (inp : List (BitVec w)) (hil : inp.length = ni) (hin : InOk m pk q f r ad inp ni) :
    ∀ (ops : List (Op w)) (j : Nat) (vs : List (BitVec w)) (o : UInt64) (l : List UInt8),
      vs.length = ni + j → ni + j + ops.length < 2 ^ 32 → (∀ i, i < ni → vs.getD i 0 = inp.getD i 0) →
      (∀ k, k < j → Rep (Src.wit (M m) (ad + UInt64.ofNat k)) (vs.getD (ni + k) 0)) →
      OpsWF (ni + j) ops → (∀ op ∈ ops, OpFits op) → At m o (ops.flatMap encodeOp ++ l) →
      arxOps (M m) pk q f r ad o (UInt64.ofNat j) (UInt64.ofNat ops.length)
        = if ∀ k, k < ops.length → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + k))) ((evalOps vs ops).getD (ni + j + k) 0)
          then UInt64.ofNat (o.toNat + (ops.flatMap encodeOp).length) else bad := by
  intro ops
  induction ops with
  | nil =>
    intro j vs o l _ _ _ _ _ _ h
    have hl := at_len m h
    rw [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, arxOps_zero]
    simp only [List.flatMap_nil, List.length_nil, Nat.add_zero]
    rw [if_pos (fun k hk => absurd hk (Nat.not_lt_zero _))]; simp
  | cons op ops ih =>
    intro j vs o l hvl hbig hpre hadv hwf hfit h
    obtain ⟨hwf1, hwf2⟩ := hwf
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append] at hl
    have hregs : RegsOk m pk q f r ad vs (ni + j) := by
      intro i hi
      by_cases hii : i < ni
      · rw [hpre i hii]; exact hin i hii
      · rw [regW_adv m pk q f r ad ni i hq12 (by omega) (by simp at hbig; omega)]
        have := hadv (i - ni) (by omega)
        rwa [show ni + (i - ni) = i by omega] at this
    obtain ⟨hv, hlen⟩ := at_opVal m hb hw pk q f r ad vs (ni + j) (by simp at hbig; omega) hregs hq8 op hwf1
      (hfit op (by simp)) o _ h
    have hn' : ops.length + 1 < 2 ^ 64 := by simp at hbig; omega
    rw [List.length_cons, arxOps, dite_f (ofNat_succ_ne _ hn'), ofNat_succ_sub _ hn']
    have hq : (o + opLenA (M m) o).toNat = o.toNat + (encodeOp op).length := by
      rw [UInt64.toNat_add, hlen, Nat.mod_eq_of_lt (by omega)]
    have hrest := (at_split m h).2 _ hq
    have hj1 : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by apply UInt64.toNat_inj.1; simp at hbig ⊢ <;> omega
    have heq : (Src.wit (M m) (ad + UInt64.ofNat j) == opVal (M m) pk q f r ad o) = true
        ↔ Rep (Src.wit (M m) (ad + UInt64.ofNat j)) (evalOp vs op) := by
      rw [beq_iff_eq]; unfold Rep at hv ⊢; constructor
      · intro e; rw [e, hv]
      · intro e; exact UInt64.toNat_inj.1 (e.trans hv.symm)
    have hev : (evalOps vs (op :: ops)) = evalOps (vs ++ [evalOp vs op]) ops := rfl
    have hlast : (evalOps (vs ++ [evalOp vs op]) ops).getD (ni + j) 0 = evalOp vs op := by
      obtain ⟨t, ht, -⟩ := evalOps_prefix ops (vs ++ [evalOp vs op])
      rw [ht, getD_append_lt (by simp; omega)]
      exact getD_append_len' vs (evalOp vs op) (ni + j) hvl.symm
    by_cases hk0 : Rep (Src.wit (M m) (ad + UInt64.ofNat j)) (evalOp vs op)
    · rw [if_pos (heq.2 hk0), hj1, ih (j + 1) (vs ++ [evalOp vs op]) _ l (by simp; omega) (by simp at hbig; omega)
        (fun i hi => by rw [getD_append_lt (by omega)]; exact hpre i hi)
        (fun k hk => by
          by_cases e : k = j
          · subst e; rw [getD_append_len' vs (evalOp vs op) (ni + k) (by omega)]; exact hk0
          · rw [getD_append_lt (by omega)]; exact hadv k (by omega))
        (by simpa [Nat.add_assoc] using hwf2) (fun op' h' => hfit op' (by simp [h'])) hrest, hev]
      have hiff : (∀ k, k < ops.length → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + 1 + k)))
            ((evalOps (vs ++ [evalOp vs op]) ops).getD (ni + (j + 1) + k) 0))
          ↔ ∀ k, k < ops.length + 1 → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + k)))
            ((evalOps (vs ++ [evalOp vs op]) ops).getD (ni + j + k) 0) := by
        constructor
        · intro hall k hk
          cases k with
          | zero => rw [Nat.add_zero, Nat.add_zero, hlast]; exact hk0
          | succ k =>
            have := hall k (by omega)
            rwa [show j + 1 + k = j + (k + 1) by omega, show ni + (j + 1) + k = ni + j + (k + 1) by omega] at this
        · intro hall k hk
          have := hall (k + 1) (by omega)
          rwa [show j + (k + 1) = j + 1 + k by omega, show ni + j + (k + 1) = ni + (j + 1) + k by omega] at this
      by_cases ha : ∀ k, k < ops.length → Rep (Src.wit (M m) (ad + UInt64.ofNat (j + 1 + k)))
            ((evalOps (vs ++ [evalOp vs op]) ops).getD (ni + (j + 1) + k) 0)
      · rw [if_pos ha, if_pos (hiff.1 ha), hq]; congr 1; simp; omega
      · rw [if_neg ha, if_neg (fun h' => ha (hiff.2 h'))]
    · rw [if_neg (fun h' => hk0 (heq.1 h')), hev, if_neg]
      intro hall
      have := hall 0 (by simp)
      rw [Nat.add_zero, Nat.add_zero, hlast] at this
      exact hk0 this

end model15

section model16
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem arxOuts_stop (C : Type) [Src C] (pk q f fo r ad o j n : UInt64) (h : ¬ j < n) :
    arxOuts C pk q f fo r ad o j n = true := by
  rw [arxOuts]; simp [h]

omit hb in
theorem arxOuts_step (C : Type) [Src C] (pk q f fo r ad o j n : UInt64) (h : j < n) :
    arxOuts C pk q f fo r ad o j n
      = ((if pk == 1 then
            portW C fo r j == (regW C pk q f r ad (u32At C (o + 8 * j))
              ||| ((if 2 * j + 1 < u32At C (q + 20) then regW C pk q f r ad (u32At C (o + 8 * j + 4)) else 0) <<< 32))
          else (portW C fo r j &&& wmask (u32At C (q + 8))) == regW C pk q f r ad (u32At C (o + 4 * j)))
        && arxOuts C pk q f fo r ad o (j + 1) n) := by
  rw [arxOuts, dif_pos h]
  dsimp only
  generalize (if pk == 1 then
            portW C fo r j == (regW C pk q f r ad (u32At C (o + 8 * j))
              ||| ((if 2 * j + 1 < u32At C (q + 20) then regW C pk q f r ad (u32At C (o + 8 * j + 4)) else 0) <<< 32))
          else (portW C fo r j &&& wmask (u32At C (q + 8))) == regW C pk q f r ad (u32At C (o + 4 * j))) = b
  cases b <;> rfl

open Classical in
/-- **The outputs of an `arx` instance in place**: the low `w` bits of each output word are the
register the program names. -/
theorem at_arxOuts0 {w : Nat} (hw : w = 32 ∨ w = 64) (q f fo r ad : UInt64) (R : List (BitVec w)) (nR : Nat)
    (hR : RegsOk m 0 q f r ad R nR) (hq8 : u32At (M m) (q + 8) = UInt64.ofNat w)
    (outs : List Nat) (ho : ∀ x ∈ outs, x < nR ∧ x < 2 ^ 32) (hn : outs.length < 2 ^ 32)
    (ow : Nat → BitVec 64) (how : ∀ j, j < outs.length → (portW (M m) fo r (UInt64.ofNat j)).toBitVec = ow j)
    (o : UInt64) (l : List UInt8) (h : At m o (outs.flatMap u32Bytes ++ l)) :
    ∀ e j, j + e = outs.length →
      arxOuts (M m) 0 q f fo r ad o (UInt64.ofNat j) (UInt64.ofNat outs.length)
        = decide (∀ k, j ≤ k → (hk : k < outs.length) → (ow k).setWidth w = R.getD outs[k] 0) := by
  have hl := at_len m h
  rw [List.length_append, flatMap_u32_len] at hl
  intro e
  induction e with
  | zero =>
    intro j hj
    rw [arxOuts_stop _ _ _ _ _ _ _ _ _ _ (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro k h1 hk; omega
  | succ e ih =>
    intro j hj
    have hlt : UInt64.ofNat j < UInt64.ofNat outs.length := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [arxOuts_step _ _ _ _ _ _ _ _ _ _ hlt]
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have hj1 : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    rw [hj1, ih (j + 1) (by omega), hq8]
    have hjl : j < outs.length := by omega
    have hidx := at_u32s m hb outs (fun x hx => (ho x hx).2) o l h j hjl (o + 4 * UInt64.ofNat j)
      (by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp <;> omega)
    rw [hidx]
    have hreg := hR outs[j] (ho _ (List.getElem_mem hjl)).1
    have hcur : ((portW (M m) fo r (UInt64.ofNat j) &&& wmask (UInt64.ofNat w)) == regW (M m) 0 q f r ad (UInt64.ofNat outs[j]))
        = decide ((ow j).setWidth w = R.getD outs[j] 0) := by
      apply Bool.eq_iff_iff.2
      rw [beq_iff_eq, decide_eq_true_iff]
      unfold Rep at hreg
      constructor
      · intro e; apply BitVec.eq_of_toNat_eq
        rw [← hreg, ← e, and_wmask w hw, BitVec.toNat_setWidth, ← how j hjl, UInt64.toNat_toBitVec]
      · intro e; apply UInt64.toNat_inj.1
        rw [hreg, ← e, and_wmask w hw, BitVec.toNat_setWidth, ← how j hjl, UInt64.toNat_toBitVec]
    rw [hcur]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨h0, hrest⟩ k h1 hk
      by_cases e : k = j
      · subst e; exact h0
      · exact hrest k (by omega) hk
    · intro hall; exact ⟨hall j (Nat.le_refl _) hjl, fun k h1 hk => hall k (by omega) hk⟩

end model16

section model17
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem pack_or (lo hi : UInt64) (vlo vhi : BitVec 32) (hlo : Rep lo vlo) (hhi : Rep hi vhi) :
    (lo ||| (hi <<< 32)).toBitVec = Dsig.Compiler.SlabCall.pack2 vlo vhi := by
  unfold Rep at hlo hhi
  unfold Dsig.Compiler.SlabCall.pack2
  apply BitVec.eq_of_toNat_eq
  have h1 := vlo.isLt; have h2 := vhi.isLt
  rw [UInt64.toNat_toBitVec, UInt64.toNat_or, UInt64.toNat_shiftLeft, BitVec.toNat_append_eq_mul_add, hlo, hhi]
  simp only [show (32 : UInt64).toNat % 64 = 32 from rfl]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; calc vhi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
      _ = 2 ^ 64 := by decide), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]

/-- The value word `j` of a packed output list holds: its two registers, the high one `0` past the end. -/
def packAt (R : List (BitVec 32)) (outs : List Nat) (j : Nat) : BitVec 64 :=
  Dsig.Compiler.SlabCall.pack2 (R.getD (outs.getD (2 * j) 0) 0)
    (if 2 * j + 1 < outs.length then R.getD (outs.getD (2 * j + 1) 0) 0 else 0)

open Classical in
/-- **The outputs of an `arx2` instance in place**: every output word is its two registers. -/
theorem at_arxOuts1 (q f fo r ad : UInt64) (R : List (BitVec 32)) (nR : Nat)
    (hR : RegsOk m 1 q f r ad R nR) (outs : List Nat) (hq20 : u32At (M m) (q + 20) = UInt64.ofNat outs.length)
    (ho : ∀ x ∈ outs, x < nR ∧ x < 2 ^ 32) (hn : outs.length < 2 ^ 32) (no : Nat)
    (hno : no < 2 ^ 32) (hno2 : outs.length = 2 * no)
    (ow : Nat → BitVec 64) (how : ∀ j, j < no → (portW (M m) fo r (UInt64.ofNat j)).toBitVec = ow j)
    (o : UInt64) (l : List UInt8) (h : At m o (outs.flatMap u32Bytes ++ l)) :
    ∀ e j, j + e = no →
      arxOuts (M m) 1 q f fo r ad o (UInt64.ofNat j) (UInt64.ofNat no)
        = decide (∀ k, j ≤ k → k < no → ow k = packAt R outs k) := by
  have hl := at_len m h
  rw [List.length_append, flatMap_u32_len] at hl
  intro e
  induction e with
  | zero =>
    intro j hj
    rw [arxOuts_stop _ _ _ _ _ _ _ _ _ _ (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro k h1 hk; omega
  | succ e ih =>
    intro j hj
    have hlt : UInt64.ofNat j < UInt64.ofNat no := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [arxOuts_step _ _ _ _ _ _ _ _ _ _ hlt]
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    have hj1 : UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    rw [hj1, ih (j + 1) (by omega), hq20]
    have hjn : (UInt64.ofNat j).toNat = j := by simp; omega
    -- the low register
    have hlo : Rep (regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j))) (R.getD (outs.getD (2 * j) 0) 0) := by
      by_cases h2j : 2 * j < outs.length
      · rw [at_u32s m hb outs (fun x hx => (ho x hx).2) o l h (2 * j) h2j _
          (by rw [UInt64.toNat_add, UInt64.toNat_mul, hjn]; simp <;> omega)]
        rw [show outs.getD (2 * j) 0 = outs[2 * j] by simp [List.getD_eq_getElem?_getD, h2j]]
        exact hR _ (ho _ (List.getElem_mem h2j)).1
      · omega
    have hc : (2 * UInt64.ofNat j + 1 < UInt64.ofNat outs.length) ↔ 2 * j + 1 < outs.length := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul, hjn]; simp <;> omega
    have hhi : Rep (if 2 * UInt64.ofNat j + 1 < UInt64.ofNat outs.length then
          regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j + 4)) else 0)
        (if 2 * j + 1 < outs.length then R.getD (outs.getD (2 * j + 1) 0) 0 else 0) := by
      by_cases h2 : 2 * j + 1 < outs.length
      · rw [if_pos (hc.2 h2), if_pos h2]
        rw [at_u32s m hb outs (fun x hx => (ho x hx).2) o l h (2 * j + 1) h2 _
          (by rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hjn]; simp <;> omega)]
        rw [show outs.getD (2 * j + 1) 0 = outs[2 * j + 1] by simp [List.getD_eq_getElem?_getD, h2]]
        exact hR _ (ho _ (List.getElem_mem h2)).1
      · rw [if_neg (fun h' => h2 (hc.1 h')), if_neg h2]; rfl
    have hcur : (portW (M m) fo r (UInt64.ofNat j) == (regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j))
          ||| ((if 2 * UInt64.ofNat j + 1 < UInt64.ofNat outs.length then
            regW (M m) 1 q f r ad (u32At (M m) (o + 8 * UInt64.ofNat j + 4)) else 0) <<< 32)))
        = decide (ow j = packAt R outs j) := by
      apply Bool.eq_iff_iff.2
      rw [beq_iff_eq, decide_eq_true_iff]
      have hp := pack_or _ _ _ _ hlo hhi
      have hw := how j (by omega)
      constructor
      · intro e; rw [← hw, e, hp]; rfl
      · intro e; apply UInt64.toBitVec_inj.1; rw [hw, e, hp]; rfl
    rw [hcur]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨h0, hrest⟩ k h1 hk
      by_cases e : k = j
      · subst e; exact h0
      · exact hrest k (by omega) hk
    · intro hall; exact ⟨hall j (Nat.le_refl _) (by omega), fun k h1 hk => hall k (by omega) hk⟩

end model17

section model18
open Dsig.Compiler.Arx
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem arxp_magic : "ARXP".toUTF8.toList = u32Bytes 1347965505 := by decide +kernel

omit hb in
theorem encode_bytes {w : Nat} (p : Prog w) : (encode p).data.toList
    = u32Bytes 1347965505 ++ (u32Bytes 1 ++ (u32Bytes w ++ (u32Bytes p.inputs ++ (u32Bytes p.ops.length
      ++ (u32Bytes p.outputs.length ++ (p.ops.flatMap encodeOp ++ p.outputs.flatMap u32Bytes)))))) := by
  simp only [encode, arxp_magic, u32le_eq, List.append_assoc]
  have : p.outputs.flatMap u32le = p.outputs.flatMap u32Bytes := by
    congr 1; funext x; exact u32le_eq x
  rw [this]

/-- A program's header in place, and where its ops and outputs stand. -/
theorem at_prog {w : Nat} (p : Prog w) (hw : w < 2 ^ 32) (hi : p.inputs < 2 ^ 32) (ho : p.ops.length < 2 ^ 32)
    (hr : p.outputs.length < 2 ^ 32) (q : UInt64) (l : List UInt8) (h : At m q ((encode p).data.toList ++ l)) :
    u32At (M m) (q + 8) = UInt64.ofNat w ∧ u32At (M m) (q + 12) = UInt64.ofNat p.inputs
      ∧ u32At (M m) (q + 16) = UInt64.ofNat p.ops.length ∧ u32At (M m) (q + 20) = UInt64.ofNat p.outputs.length
      ∧ At m (q + 24) (p.ops.flatMap encodeOp ++ (p.outputs.flatMap u32Bytes ++ l)) := by
  rw [encode_bytes] at h
  simp only [List.append_assoc] at h
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  refine ⟨at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1) (v := w) 8 rfl hw (by simpa only [List.append_assoc] using h),
    at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w) (v := p.inputs) 12 rfl hi
      (by simpa only [List.append_assoc] using h),
    at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w ++ u32Bytes p.inputs) (v := p.ops.length) 16 rfl ho
      (by simpa only [List.append_assoc] using h),
    at_f32k m hb (pre := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w ++ u32Bytes p.inputs ++ u32Bytes p.ops.length)
      (v := p.outputs.length) 20 rfl hr (by simpa only [List.append_assoc] using h), ?_⟩
  exact (at_split m (l1 := u32Bytes 1347965505 ++ u32Bytes 1 ++ u32Bytes w ++ u32Bytes p.inputs ++ u32Bytes p.ops.length
    ++ u32Bytes p.outputs.length) (by simpa only [List.append_assoc] using h)).2 (q + 24)
    (by rw [UInt64.toNat_add]; simp; omega)

end model18

section model19
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

/-- A program within the format: counts within a `u32`, its ops and outputs well formed. -/
def ProgFits {w : Nat} (p : Prog w) : Prop :=
  (w = 32 ∨ w = 64) ∧ p.WF ∧ (∀ op ∈ p.ops, OpFits op) ∧ p.inputs + p.ops.length < 2 ^ 32 ∧ p.outputs.length < 2 ^ 32

/-- The advice of an instance at `a` is the registers its ops write. -/
def AdvOk {w : Nat} (p : Prog w) (inp : List (BitVec w)) (a : UInt64) : Prop :=
  ∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat k)) ((evalOps inp p.ops).getD (p.inputs + k) 0)

omit hb in
theorem portW_shift (fo r : UInt64) (ni k : Nat) (hk : 8 * (ni + k) < 2 ^ 64) :
    portW (M m) (fo + 8 * UInt64.ofNat ni) r (UInt64.ofNat k) = portW (M m) fo r (UInt64.ofNat (ni + k)) := by
  unfold portW
  have e : fo + 8 * UInt64.ofNat ni + 8 * UInt64.ofNat k = fo + 8 * UInt64.ofNat (ni + k) := by
    apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
    simp; omega
  rw [e]

open Classical in
/-- **One instance of an `arx` family**: its check passes exactly when its advice is the
registers the program writes and its outputs are `arxCo`'s relation of its inputs. -/
theorem at_arxInst0 {w : Nat} (p : Prog w) (hp : ProgFits p) (q : UInt64) (lq : List UInt8)
    (hq : At m q ((encode p).data.toList ++ lq)) (fam : Family) (hfi : fam.ins.length = p.inputs)
    (hfo : fam.outs.length = p.outputs.length) (hpf : ∀ x ∈ fam.ins ++ fam.outs, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32)
    (f : UInt64) (lf : List UInt8) (hf : At m f (famBytes fam ++ lf)) (r : Nat) (hr : r < 2 ^ 32) (a : UInt64) :
    (arxOps (M m) 0 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length) != bad
      && arxOuts (M m) 0 q (f + 4) (f + 4 + 8 * UInt64.ofNat p.inputs) (UInt64.ofNat r) a
        (arxOps (M m) 0 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)) 0
        (UInt64.ofNat p.outputs.length))
      = decide (AdvOk m p ((((fam.inWords r).map m.w).map (·.setWidth w))) a
          ∧ (arxCo w p).Rel ((fam.inWords r).map m.w) ((fam.outWords r).map m.w)) := by
  obtain ⟨hw, ⟨hwf, hout⟩, hfit, hn1, hn2⟩ := hp
  have hw32 : w < 2 ^ 32 := by rcases hw with rfl | rfl <;> omega
  obtain ⟨hq8, hq12, hq16, hq20, hops⟩ := at_prog m hb p hw32 (by omega) (by omega) hn2 q lq hq
  have hfl := at_len m hf
  unfold famBytes at hf hfl
  simp only [List.length_append, len_u32, flatMap_pair_len] at hfl
  have hf4 := (at_split m (l1 := u32Bytes fam.count) hf).2 (f + 4) (by rw [UInt64.toNat_add]; simp; omega)
  let inp := ((fam.inWords r).map m.w).map (·.setWidth w)
  have hinl : inp.length = p.inputs := by simp [inp, Family.inWords, hfi]
  have hin : InOk m 0 q (f + 4) (UInt64.ofNat r) a inp p.inputs := by
    intro i hi
    unfold regW
    dsimp only
    rw [hq12, if_pos (by rw [UInt64.lt_iff_toNat_lt]; simp; omega), hq8]
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 i (by simp; omega) r hr
    rw [List.getElem_append_left (by omega)] at hpw
    unfold Rep
    rw [and_wmask w hw, ← UInt64.toNat_toBitVec, hpw]
    simp [inp, Family.inWords, List.getD_eq_getElem?_getD, hfi, hi, BitVec.toNat_setWidth]
  have hopsr := at_arxOps m hb hw (0 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs (by omega) hq8 hq12 inp hinl hin
    p.ops 0 inp (q + 24) _ (by simp [hinl]) (by omega) (fun i _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero _))
    (by simpa using hwf) hfit hops
  have hopsr' : arxOps (M m) 0 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)
      = if ∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat (0 + k))) ((evalOps inp p.ops).getD (p.inputs + 0 + k) 0)
        then UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length) else bad := hopsr
  rw [hopsr']
  have hA_iff : (∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat (0 + k)))
      ((evalOps inp p.ops).getD (p.inputs + 0 + k) 0)) ↔ AdvOk m p inp a := by
    simp only [AdvOk, Nat.zero_add, Nat.add_zero]
  by_cases hA : AdvOk m p inp a
  · rw [if_pos (hA_iff.2 hA)]
    have hol := at_len m hops
    simp only [List.length_append, flatMap_u32_len] at hol
    have hX : (UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length)).toNat
        = (q + 24).toNat + (p.ops.flatMap encodeOp).length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hnb : (UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length) != bad) = true := by
      rw [bne_iff_ne, ne_eq]; intro e; have := congrArg UInt64.toNat e; rw [hX] at this
      have : bad.toNat = 2 ^ 64 - 1 := rfl; omega
    rw [hnb, Bool.true_and]
    let R := evalOps inp p.ops
    have hRl : R.length = p.inputs + p.ops.length := by simp [R, evalOps_length, hinl]
    have hR : RegsOk m 0 q (f + 4) (UInt64.ofNat r) a R (p.inputs + p.ops.length) := by
      intro i hi
      by_cases hii : i < p.inputs
      · obtain ⟨t, ht, -⟩ := evalOps_prefix p.ops inp
        have : R.getD i 0 = inp.getD i 0 := by
          show (evalOps inp p.ops).getD i 0 = _; rw [ht, getD_append_lt (by omega)]
        rw [this]; exact hin i hii
      · rw [regW_adv m (0 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs i hq12 (by omega) (by omega)]
        have := hA (i - p.inputs) (by omega)
        rwa [show p.inputs + (i - p.inputs) = i by omega] at this
    have houts := (at_split m hops).2 _ hX
    have hres := at_arxOuts0 m hb hw q (f + 4) (f + 4 + 8 * UInt64.ofNat p.inputs) (UInt64.ofNat r) a R
      (p.inputs + p.ops.length) hR hq8 p.outputs (fun x hx => ⟨hout x hx, by have := hout x hx; omega⟩) hn2
      (fun k => m.w (portWord r (fam.outs.getD k (0, 0))))
      (fun j hj => by
        rw [portW_shift m (f + 4) (UInt64.ofNat r) p.inputs j (by rw [hfi, hfo] at hfl; omega)]
        have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 (p.inputs + j) (by simp; omega) r hr
        rw [List.getElem_append_right (by omega)] at hpw
        rw [hpw]; congr 2; simp [List.getD_eq_getElem?_getD, hfi, show j < fam.outs.length by omega])
      _ lq houts p.outputs.length 0 (by omega)
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl] at hres
    erw [hres]
    apply decide_eq_decide.2
    refine Iff.trans ?_ (and_iff_right hA).symm
    unfold arxCo
    dsimp only
    rw [show ((fam.inWords r).map m.w).map (·.setWidth w) = inp from rfl]
    unfold Prog.eval
    constructor
    · intro h'
      apply List.ext_getElem (by simp [Family.outWords, hfo])
      intro k h1 h2
      simp only [List.getElem_map, Family.outWords]
      have := h' k (Nat.zero_le _) (by simp at h2; omega)
      rw [← this]; simp [List.getD_eq_getElem?_getD, show k < fam.outs.length by simp [Family.outWords] at h1; omega]
    · intro h' k _ hk
      have := congrArg (fun l => l.getD k 0) h'
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Family.outWords] at this
      simp [List.getD_eq_getElem?_getD, show k < fam.outs.length by omega, hk] at this ⊢
      exact this
  · rw [if_neg (fun h' => hA (hA_iff.1 h'))]
    simp only [bne_self_eq_false, Bool.false_and]
    symm; apply decide_eq_false; exact fun h' => hA h'.1

end model19

section packLists
open Dsig.Compiler.SlabCall

theorem unpackList_length (ws : List (BitVec 64)) : (unpackList ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x ws ih => simp [unpackList] at ih ⊢; omega

theorem unpackList_getD : ∀ (ws : List (BitVec 64)) (i : Nat), i < 2 * ws.length →
    (unpackList ws).getD i 0 = ((ws.getD (i / 2) 0) >>> (32 * (i % 2))).setWidth 32
  | [], i, h => by simp at h
  | x :: ws, i, h => by
    have e : unpackList (x :: ws) = x.setWidth 32 :: (x >>> 32).setWidth 32 :: unpackList ws := by
      simp [unpackList]
    rw [e]
    match i, h with
    | 0, _ => simp
    | 1, _ => simp
    | i + 2, h =>
      simp only [List.getD_cons_succ]
      rw [unpackList_getD ws i (by simp at h; omega)]
      congr 2 <;> simp [show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega]

theorem packList_length : ∀ vs : List (BitVec 32), vs.length % 2 = 0 → (packList vs).length = vs.length / 2
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: vs, h => by simp [packList] at h ⊢; rw [packList_length vs (by omega)]; omega

theorem packList_getD : ∀ (vs : List (BitVec 32)) (k : Nat), vs.length % 2 = 0 → 2 * k + 1 < vs.length →
    (packList vs).getD k 0 = pack2 (vs.getD (2 * k) 0) (vs.getD (2 * k + 1) 0)
  | [], _, _, h => by simp at h
  | [_], _, h, _ => by simp at h
  | a :: b :: vs, k, h, hk => by
    cases k with
    | zero => simp [packList]
    | succ k =>
      simp only [packList, List.getD_cons_succ]
      rw [packList_getD vs k (by simp at h; omega) (by simp at hk; omega)]
      congr 1 <;> simp [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega]

theorem ext_getD {α : Type} (d : α) : ∀ (l1 l2 : List α), l1.length = l2.length →
    (∀ k, k < l1.length → l1.getD k d = l2.getD k d) → l1 = l2 := by
  intro l1 l2 hl h
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

end packLists

section model20
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

open Classical in
/-- **One instance of an `arx2` family**: its check passes exactly when its advice is the
registers the program writes and its output words are `arxCoPacked`'s relation of its input words. -/
theorem at_arxInst1 (p : Prog 32) (hp : ProgFits p) (q : UInt64) (lq : List UInt8)
    (hq : At m q ((encode p).data.toList ++ lq)) (fam : Family) (hfi : p.inputs = 2 * fam.ins.length)
    (hfo : p.outputs.length = 2 * fam.outs.length) (hpf : ∀ x ∈ fam.ins ++ fam.outs, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32)
    (f : UInt64) (lf : List UInt8) (hf : At m f (famBytes fam ++ lf)) (r : Nat) (hr : r < 2 ^ 32) (a : UInt64) :
    (arxOps (M m) 1 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length) != bad
      && arxOuts (M m) 1 q (f + 4) (f + 4 + 8 * UInt64.ofNat fam.ins.length) (UInt64.ofNat r) a
        (arxOps (M m) 1 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)) 0
        (UInt64.ofNat fam.outs.length))
      = decide (AdvOk m p (unpackList ((fam.inWords r).map m.w)) a
          ∧ (arxCoPacked p).Rel ((fam.inWords r).map m.w) ((fam.outWords r).map m.w)) := by
  obtain ⟨hw, ⟨hwf, hout⟩, hfit, hn1, hn2⟩ := hp
  obtain ⟨hq8, hq12, hq16, hq20, hops⟩ := at_prog m hb p (by decide) (by omega) (by omega) hn2 q lq hq
  have hfl := at_len m hf
  unfold famBytes at hf hfl
  simp only [List.length_append, len_u32, flatMap_pair_len] at hfl
  have hf4 := (at_split m (l1 := u32Bytes fam.count) hf).2 (f + 4) (by rw [UInt64.toNat_add]; simp; omega)
  let inp := unpackList ((fam.inWords r).map m.w)
  have hinl : inp.length = p.inputs := by simp [inp, unpackList_length, Family.inWords, hfi]
  have hin : InOk m 1 q (f + 4) (UInt64.ofNat r) a inp p.inputs := by
    intro i hi
    unfold regW
    dsimp only
    rw [hq12, if_pos (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)]
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    have hin2 : (UInt64.ofNat i / 2) = UInt64.ofNat (i / 2) := by apply UInt64.toNat_inj.1; simp; omega
    have hsh : (32 * (UInt64.ofNat i % 2)).toNat = 32 * (i % 2) := by simp; omega
    have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 (i / 2) (by simp; omega) r hr
    rw [List.getElem_append_left (by omega)] at hpw
    rw [hin2]
    unfold Rep
    rw [UInt64.toNat_and, ← UInt64.toNat_toBitVec, shr64 _ _ (by rw [hsh]; omega), hpw, hsh]
    rw [show inp.getD i 0 = _ from unpackList_getD _ i (by simp [Family.inWords]; omega)]
    simp [List.getD_eq_getElem?_getD, Family.inWords, show i / 2 < fam.ins.length by omega, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hopsr := at_arxOps m hb (Or.inl rfl) (1 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs (by omega) hq8 hq12
    inp hinl hin p.ops 0 inp (q + 24) _ (by simp [hinl]) (by omega) (fun i _ => rfl)
    (fun k hk => absurd hk (Nat.not_lt_zero _)) (by simpa using hwf) hfit hops
  have hopsr' : arxOps (M m) 1 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)
      = if ∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat (0 + k))) ((evalOps inp p.ops).getD (p.inputs + 0 + k) 0)
        then UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length) else bad := hopsr
  rw [hopsr']
  have hA_iff : (∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat (0 + k)))
      ((evalOps inp p.ops).getD (p.inputs + 0 + k) 0)) ↔ AdvOk m p inp a := by
    simp only [AdvOk, Nat.zero_add, Nat.add_zero]
  by_cases hA : AdvOk m p inp a
  · rw [if_pos (hA_iff.2 hA)]
    have hol := at_len m hops
    simp only [List.length_append, flatMap_u32_len] at hol
    have hX : (UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length)).toNat
        = (q + 24).toNat + (p.ops.flatMap encodeOp).length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hnb : (UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length) != bad) = true := by
      rw [bne_iff_ne, ne_eq]; intro e; have := congrArg UInt64.toNat e; rw [hX] at this
      have : bad.toNat = 2 ^ 64 - 1 := rfl; omega
    rw [hnb, Bool.true_and]
    let R := evalOps inp p.ops
    have hR : RegsOk m 1 q (f + 4) (UInt64.ofNat r) a R (p.inputs + p.ops.length) := by
      intro i hi
      by_cases hii : i < p.inputs
      · obtain ⟨t, ht, -⟩ := evalOps_prefix p.ops inp
        have : R.getD i 0 = inp.getD i 0 := by
          show (evalOps inp p.ops).getD i 0 = _; rw [ht, getD_append_lt (by omega)]
        rw [this]; exact hin i hii
      · rw [regW_adv m (1 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs i hq12 (by omega) (by omega)]
        have := hA (i - p.inputs) (by omega)
        rwa [show p.inputs + (i - p.inputs) = i by omega] at this
    have houts := (at_split m hops).2 _ hX
    have hres := at_arxOuts1 m hb q (f + 4) (f + 4 + 8 * UInt64.ofNat fam.ins.length) (UInt64.ofNat r) a R
      (p.inputs + p.ops.length) hR p.outputs hq20 (fun x hx => ⟨hout x hx, by have := hout x hx; omega⟩) hn2
      fam.outs.length (by omega) hfo
      (fun k => m.w (portWord r (fam.outs.getD k (0, 0))))
      (fun j hj => by
        rw [portW_shift m (f + 4) (UInt64.ofNat r) fam.ins.length j (by omega)]
        have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 (fam.ins.length + j) (by simp; omega) r hr
        rw [List.getElem_append_right (by omega)] at hpw
        rw [hpw]; congr 2; simp [List.getD_eq_getElem?_getD, show j < fam.outs.length by omega])
      _ lq houts fam.outs.length 0 (by omega)
    erw [hres]
    apply decide_eq_decide.2
    refine Iff.trans ?_ (and_iff_right hA).symm
    unfold arxCoPacked
    dsimp only
    unfold Prog.eval
    have hev : (p.outputs.map fun o => (evalOps inp p.ops).getD o 0).length % 2 = 0 := by simp; omega
    have hlen : ((fam.outWords r).map m.w).length = fam.outs.length := by simp [Family.outWords]
    constructor
    · intro h'
      apply ext_getD 0 _ _ (by rw [hlen, packList_length _ hev]; simp; omega)
      intro k h1
      have hk : k < fam.outs.length := by omega
      rw [packList_getD _ k hev (by simp; omega)]
      have := h' k (Nat.zero_le _) hk
      unfold packAt at this
      rw [if_pos (by omega)] at this
      simp only [Family.outWords, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
      simp [hk, show 2 * k < p.outputs.length by omega, show 2 * k + 1 < p.outputs.length by omega] at this ⊢
      exact this
    · intro h' k _ hk
      have := congrArg (fun l => l.getD k 0) h'
      rw [packList_getD _ k hev (by simp; omega)] at this
      unfold packAt
      rw [if_pos (by omega)]
      simp only [Family.outWords, List.getD_eq_getElem?_getD, List.getElem?_map] at this
      simp [hk, show 2 * k < p.outputs.length by omega, show 2 * k + 1 < p.outputs.length by omega] at this ⊢
      exact this
  · rw [if_neg (fun h' => hA (hA_iff.1 h'))]
    simp only [bne_self_eq_false, Bool.false_and]
    symm; apply decide_eq_false; exact fun h' => hA h'.1

end model20

section model21
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall

open Classical in
/-- The instances of a family, each as its instance check decides it. -/
theorem at_arxGo (C : Type) [Src C] (pk q f ni no ad : UInt64) (count : Nat) (hc : count < 2 ^ 32) (P : Nat → Prop)
    (hinst : ∀ r, r < count →
      (arxOps C pk q (f + 4) (UInt64.ofNat r) (ad + UInt64.ofNat r * u32At C (q + 16)) (q + 24) 0 (u32At C (q + 16)) != bad
        && arxOuts C pk q (f + 4) (f + 4 + 8 * ni) (UInt64.ofNat r) (ad + UInt64.ofNat r * u32At C (q + 16))
          (arxOps C pk q (f + 4) (UInt64.ofNat r) (ad + UInt64.ofNat r * u32At C (q + 16)) (q + 24) 0 (u32At C (q + 16)))
          0 no) = decide (P r)) :
    ∀ e r, r + e = count → arxGo C pk q f ni no ad (UInt64.ofNat r) (UInt64.ofNat count)
      = decide (∀ r', r ≤ r' → r' < count → P r') := by
  intro e
  induction e with
  | zero =>
    intro r hr
    rw [arxGo, dite_f (by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega)]
    symm; apply decide_eq_true; intro r' h1 h2; omega
  | succ e ih =>
    intro r hr
    have hlt : UInt64.ofNat r < UInt64.ofNat count := by rw [UInt64.lt_iff_toNat_lt]; simp <;> omega
    rw [arxGo, dite_eq_left_iff.2 (fun h => absurd hlt h)]
    dsimp only
    have hr1 : UInt64.ofNat r + 1 = UInt64.ofNat (r + 1) := by apply UInt64.toNat_inj.1; simp <;> omega
    rw [hinst r (by omega), hr1, ih (r + 1) (by omega)]
    by_cases hp : P r
    · rw [decide_eq_true hp, ite_t rfl]
      apply decide_eq_decide.2
      constructor
      · intro h' r' h1 h2
        by_cases e : r' = r
        · subst e; exact hp
        · exact h' r' (by omega) h2
      · intro h' r' h1 h2; exact h' r' (by omega) h2
    · rw [decide_eq_false hp, ite_f (by simp)]
      symm; apply decide_eq_false; intro h'; exact hp (h' r (Nat.le_refl _) (by omega))

end model21

/-! ## Calls: the kinds of call block and the advice they read -/

section callKinds
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak

/-- What a call block runs, as `checkSlcl` reads its tag: the `Keccak-f[1600]` permutation, an
`arx` program of width `w`, or an `arx2` program (32-bit values two a word). -/
inductive CallKind
  | keccak
  | arx (w : Nat) (p : Prog w)
  | arx2 (p : Prog 32)

/-- The coprocessor of a kind. -/
def CallKind.co : CallKind → Coprocessor
  | .keccak => keccakFCo
  | .arx w p => arxCo w p
  | .arx2 p => arxCoPacked p

/-- Advice words an instance reads: one a program op. -/
def CallKind.nops : CallKind → Nat
  | .keccak => 0
  | .arx _ p => p.ops.length
  | .arx2 p => p.ops.length

/-- The registers an instance's ops write, on the instance's input words, as words: the advice
the check compares with each op. -/
def CallKind.adv : CallKind → List (BitVec 64) → List (BitVec 64)
  | .keccak, _ => []
  | .arx w p, ins => ((evalOps (ins.map (·.setWidth w)) p.ops).drop p.inputs).map (·.setWidth 64)
  | .arx2 p, ins => ((evalOps (unpackList ins) p.ops).drop p.inputs).map (·.setWidth 64)

/-- The advice of instance `r` of `f` at word `a` is the registers its ops write. -/
def InstAdv (w : Nat → BitVec 64) (k : CallKind) (f : Family) (r a : Nat) : Prop :=
  ∀ j, j < k.nops → w (a + j) = (k.adv ((f.inWords r).map w)).getD j 0

/-- Instance `r` of `f`, its advice at `a`: the advice and the coprocessor's relation. -/
def CallInstOk (w : Nat → BitVec 64) (k : CallKind) (f : Family) (r a : Nat) : Prop :=
  InstAdv w k f r a ∧ k.co.Rel ((f.inWords r).map w) ((f.outWords r).map w)

/-- Every instance of the families from advice word `A` on, in order, `nops` words each. -/
def FamsOk (w : Nat → BitVec 64) (k : CallKind) : List Family → Nat → Prop
  | [], _ => True
  | f :: fs, A => (∀ r, r < f.count → CallInstOk w k f r (A + r * k.nops)) ∧ FamsOk w k fs (A + f.count * k.nops)

/-- Every instance's advice, the families' from word `A` on. -/
def AdvFams (w : Nat → BitVec 64) (k : CallKind) : List Family → Nat → Prop
  | [], _ => True
  | f :: fs, A => (∀ r, r < f.count → InstAdv w k f r (A + r * k.nops)) ∧ AdvFams w k fs (A + f.count * k.nops)

/-- Instances of the families. -/
def famCount (fs : List Family) : Nat := (fs.map (·.count)).sum

/-- Every instance's advice, block by block from word `A` on (a block's kind beside it). -/
def AdvBlocks (w : Nat → BitVec 64) : List CallKind → List CallBlock → Nat → Prop
  | k :: ks, b :: bs, A => AdvFams w k b.families A ∧ AdvBlocks w ks bs (A + famCount b.families * k.nops)
  | _, _, _ => True

/-- The advice words of the blocks. -/
def advLen : List CallKind → List CallBlock → Nat
  | k :: ks, b :: bs => famCount b.families * k.nops + advLen ks bs
  | _, _ => 0

theorem famCount_cons (f : Family) (fs : List Family) : famCount (f :: fs) = f.count + famCount fs := by
  simp [famCount]

theorem famsOk_iff (w : Nat → BitVec 64) (k : CallKind) : ∀ (fs : List Family) (A : Nat),
    FamsOk w k fs A ↔ (∀ f ∈ fs, ∀ r, r < f.count → k.co.Rel ((f.inWords r).map w) ((f.outWords r).map w))
      ∧ AdvFams w k fs A
  | [], A => by simp [FamsOk, AdvFams]
  | f :: fs, A => by
    rw [FamsOk, AdvFams, famsOk_iff w k fs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun f' hf' r hr => ?_, fun r hr => (h1 r hr).1, h3⟩
      rcases List.mem_cons.1 hf' with e | e
      · subst e; exact (h1 r hr).2
      · exact h2 f' e r hr
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun r hr => ⟨h2 r hr, h1 f List.mem_cons_self r hr⟩, fun f' e r hr => h1 f' (List.mem_cons_of_mem _ e) r hr, h3⟩

/-- A family within the format with `ni` input and `no` output ports. -/
def FamFit (f : Family) (ni no : Nat) : Prop :=
  f.count < 2 ^ 32 ∧ f.ins.length = ni ∧ f.outs.length = no ∧ ∀ x ∈ f.ins ++ f.outs, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32

theorem famBytes_len' (f : Family) : (famBytes f).length = 4 + 8 * (f.ins.length + f.outs.length) := by
  unfold famBytes; rw [List.length_append, flatMap_pair_len]; simp

theorem getD_drop_map {w : Nat} (l : List (BitVec w)) (n j : Nat) :
    ((l.drop n).map (·.setWidth 64)).getD j 0 = (l.getD (n + j) 0).setWidth 64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  cases l[n + j]? <;> simp

end callKinds

section model22
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem rep_wit_iff {w : Nat} (hw : w ≤ 64) (i : UInt64) (v : BitVec w) :
    Rep (Src.wit (M m) i) v ↔ m.w i.toNat = v.setWidth 64 := by
  show (UInt64.ofBitVec (m.w i.toNat)).toNat = v.toNat ↔ _
  have hv : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hw)
  constructor
  · intro e; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv, ← e]; rfl
  · intro e; show (m.w i.toNat).toNat = _; rw [e, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv]

omit hb in
/-- An instance's advice, as the instance check reads it at `a`, is `InstAdv`. -/
theorem advOk_iff {w : Nat} (hw : w ≤ 64) (p : Prog w) (inp : List (BitVec w)) (a : Nat)
    (ha : a + p.ops.length < 2 ^ 64) :
    AdvOk m p inp (UInt64.ofNat a)
      ↔ ∀ j, j < p.ops.length → m.w (a + j) = (((evalOps inp p.ops).drop p.inputs).map (·.setWidth 64)).getD j 0 := by
  unfold AdvOk
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [rep_wit_iff m hw, getD_drop_map]
  have e : (UInt64.ofNat a + UInt64.ofNat j).toNat = a + j := by
    rw [UInt64.toNat_add]; simp; omega
  rw [e]

omit hb in
theorem arxFams_bad (C : Type) [Src C] (pk q ni no ad k : UInt64) : arxFams C pk q ni no bad ad k = bad := by
  rw [arxFams]; simp

omit hb in
theorem arxFams_zero (C : Type) [Src C] (pk q ni no p ad : UInt64) (hp : ¬ p = bad) : arxFams C pk q ni no p ad 0 = p := by
  rw [arxFams]; simp [hp]

omit hb in
theorem famsAd_zero (C : Type) [Src C] (ni no nops p ad : UInt64) : famsAd C ni no nops p ad 0 = ad := by
  rw [famsAd]; simp

omit hb in
theorem pos_fam (f0 : UInt64) (ni no : Nat) (h : f0.toNat + (4 + 8 * (ni + no)) < 2 ^ 64) :
    (f0 + 4 + 8 * (UInt64.ofNat ni + UInt64.ofNat no)).toNat = f0.toNat + (4 + 8 * (ni + no)) := by
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add]; simp; omega

open Classical in
/-- **The families of an add-rotate-xor block in place**, each instance as its instance check
decides it, the advice cursor advancing `nops` words an instance. -/
theorem at_arxFams (pk q : UInt64) (k : CallKind) (ni no : Nat) (hni : ni < 2 ^ 32) (hno : no < 2 ^ 32)
    (hq16 : u32At (M m) (q + 16) = UInt64.ofNat k.nops)
    (hinst : ∀ (f : Family) (f0 : UInt64) (lf : List UInt8), FamFit f ni no → At m f0 (famBytes f ++ lf) →
      ∀ r, r < f.count → ∀ a : Nat, a + k.nops < 2 ^ 64 →
        (arxOps (M m) pk q (f0 + 4) (UInt64.ofNat r) (UInt64.ofNat a) (q + 24) 0 (UInt64.ofNat k.nops) != bad
          && arxOuts (M m) pk q (f0 + 4) (f0 + 4 + 8 * UInt64.ofNat ni) (UInt64.ofNat r) (UInt64.ofNat a)
            (arxOps (M m) pk q (f0 + 4) (UInt64.ofNat r) (UInt64.ofNat a) (q + 24) 0 (UInt64.ofNat k.nops)) 0
            (UInt64.ofNat no))
          = decide (CallInstOk m.w k f r a)) :
    ∀ (fs : List Family), (∀ f ∈ fs, FamFit f ni no) → fs.length < 2 ^ 32 →
    ∀ (A : Nat) (f0 : UInt64) (l : List UInt8), A + famCount fs * k.nops < 2 ^ 64 →
      At m f0 (fs.flatMap famBytes ++ l) →
      arxFams (M m) pk q (UInt64.ofNat ni) (UInt64.ofNat no) f0 (UInt64.ofNat A) (UInt64.ofNat fs.length)
        = (if FamsOk m.w k fs A then UInt64.ofNat (f0.toNat + (fs.flatMap famBytes).length) else bad)
      ∧ famsAd (M m) (UInt64.ofNat ni) (UInt64.ofNat no) (UInt64.ofNat k.nops) f0 (UInt64.ofNat A) (UInt64.ofNat fs.length)
        = UInt64.ofNat (A + famCount fs * k.nops) := by
  intro fs
  induction fs with
  | nil =>
    intro _ _ A f0 l _ h
    have hl := at_len m h
    simp [arxFams_zero _ _ _ _ _ f0 _ (not_bad_of_lt f0 (by simp at hl; omega)), FamsOk, famsAd_zero, famCount]
  | cons f fs ih =>
    intro hf hn A f0 l hA h
    obtain ⟨hc, hi, ho, hp⟩ := hf f (by simp)
    simp only [List.flatMap_cons, List.append_assoc] at h
    have hl := at_len m h
    have hfl := famBytes_len' f
    rw [hi, ho] at hfl
    simp only [List.length_append, hfl] at hl
    have hlen : (f :: fs).length = fs.length + 1 := rfl
    have hcnt : u32At (M m) f0 = UInt64.ofNat f.count := by
      have h' := h
      unfold famBytes at h'
      simp only [List.append_assoc] at h'
      exact at_u32 m hb hc h'
    rw [famCount_cons] at hA
    have hrest := (at_split m h).2 (f0 + 4 + 8 * (UInt64.ofNat ni + UInt64.ofNat no))
      (by rw [pos_fam f0 ni no (by omega), hfl])
    have hA' : A + f.count * k.nops + famCount fs * k.nops < 2 ^ 64 := by
      rw [Nat.add_assoc, ← Nat.add_mul]; exact hA
    have hcur : UInt64.ofNat A + UInt64.ofNat f.count * UInt64.ofNat k.nops = UInt64.ofNat (A + f.count * k.nops) := by
      apply UInt64.toNat_inj.1
      have : f.count * k.nops < 2 ^ 64 := by
        have := Nat.mul_le_mul_right k.nops (Nat.le_add_right f.count (famCount fs)); rw [Nat.add_mul] at this; omega
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp <;> omega
    have ih' := ih (fun f' hf' => hf f' (by simp [hf'])) (by simp at hn; omega) (A + f.count * k.nops) _ l hA' hrest
    constructor
    · rw [hlen, arxFams, ite_f (by simpa using not_bad_of_lt f0 (by omega)),
        dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega)]
      dsimp only
      rw [hcnt, hq16, hcur]
      have hgo := at_arxGo (M m) pk q f0 (UInt64.ofNat ni) (UInt64.ofNat no) (UInt64.ofNat A) f.count hc
        (fun r => CallInstOk m.w k f r (A + r * k.nops))
        (fun r hr => by
          have e : UInt64.ofNat A + UInt64.ofNat r * u32At (M m) (q + 16) = UInt64.ofNat (A + r * k.nops) := by
            rw [hq16]; apply UInt64.toNat_inj.1
            have : r * k.nops ≤ f.count * k.nops := Nat.mul_le_mul_right _ (by omega)
            have : f.count * k.nops ≤ (f.count + famCount fs) * k.nops := Nat.mul_le_mul_right _ (by omega)
            rw [UInt64.toNat_add, UInt64.toNat_mul]; simp <;> omega
          rw [e, hq16]
          have : (r + 1) * k.nops ≤ (f.count + famCount fs) * k.nops := Nat.mul_le_mul_right _ (by omega)
          exact hinst f f0 _ ⟨hc, hi, ho, hp⟩ h r hr (A + r * k.nops) (by rw [Nat.add_mul] at this; omega))
        f.count 0 (by omega)
      rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hgo, ih'.1]
      by_cases hk : ∀ r, r < f.count → CallInstOk m.w k f r (A + r * k.nops)
      · rw [decide_eq_true (fun r _ hr => hk r hr), ite_t rfl]
        by_cases ha : FamsOk m.w k fs (A + f.count * k.nops)
        · rw [ite_t ha, ite_t (show FamsOk m.w k (f :: fs) A from ⟨hk, ha⟩)]
          congr 1; rw [pos_fam f0 ni no (by omega)]
          simp only [List.flatMap_cons, List.length_append, famBytes_len', hi, ho]; omega
        · rw [ite_f ha, ite_f (show ¬ FamsOk m.w k (f :: fs) A from fun h' => ha h'.2)]
      · rw [decide_eq_false (fun h' => hk (fun r hr => h' r (Nat.zero_le _) hr)), ite_f (by simp),
          ite_f (show ¬ FamsOk m.w k (f :: fs) A from fun h' => hk h'.1)]
    · rw [hlen, famsAd, dite_f (ofNat_succ_ne _ (by simp at hn; omega)), ofNat_succ_sub _ (by simp at hn; omega), hcnt,
        hcur, ih'.2, famCount_cons, Nat.add_mul, Nat.add_assoc]

end model22

/-! ## Calls: one block of any kind -/

section callFits
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak

/-- A call block of kind `k` within the format: its coprocessor is the kind's, the program within
the format (with an even number of inputs and outputs for `arx2`) and its bytes fewer than `2^32`,
and every family's counts, port counts and ports within a `u32`. -/
def CallKind.Fits : CallKind → CallBlock → Prop
  | .keccak, b => KeccakFits b
  | .arx w p, b => b.co = arxCo w p ∧ ProgFits p ∧ (encode p).data.toList.length < 2 ^ 32
      ∧ b.families.length < 2 ^ 32 ∧ ∀ f ∈ b.families, FamFit f p.inputs p.outputs.length
  | .arx2 p, b => b.co = arxCoPacked p ∧ ProgFits p ∧ (encode p).data.toList.length < 2 ^ 32
      ∧ p.inputs % 2 = 0 ∧ p.outputs.length % 2 = 0
      ∧ b.families.length < 2 ^ 32 ∧ ∀ f ∈ b.families, FamFit f (p.inputs / 2) (p.outputs.length / 2)

theorem advFams_keccak (w : Nat → BitVec 64) : ∀ (fs : List Family) (A : Nat), AdvFams w .keccak fs A
  | [], _ => trivial
  | _ :: fs, _ => ⟨fun _ _ j hj => absurd hj (Nat.not_lt_zero _), advFams_keccak w fs _⟩

theorem famsOk_keccak (w : Nat → BitVec 64) (fs : List Family) (A : Nat) :
    FamsOk w .keccak fs A ↔ ∀ f ∈ fs, ∀ r, r < f.count → keccakFCo.Rel ((f.inWords r).map w) ((f.outWords r).map w) := by
  rw [famsOk_iff]; exact ⟨fun h => h.1, fun h => ⟨h, advFams_keccak w fs A⟩⟩

theorem arxTag_bytes : "arx".toUTF8.toList = [97, 114, 120] := by decide +kernel
theorem arxTag_size : "arx".toUTF8.size = 3 := by decide +kernel
theorem arx2Tag_bytes : "arx2".toUTF8.toList = u32Bytes 846754401 := by decide +kernel
theorem arx2Tag_size : "arx2".toUTF8.size = 4 := by decide +kernel

end callFits

section model23
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

omit hb in
theorem callsGo_zero (C : Type) [Src C] (ad p : UInt64) (hp : ¬ p = bad) : callsGo C ad p 0 = p := by
  rw [callsGo]; simp [hp]

omit hb in
theorem callsGo_bad (C : Type) [Src C] (ad k : UInt64) : callsGo C ad bad k = bad := by
  rw [callsGo]; simp

omit hb in
theorem u64_add_lit (p : UInt64) (a b c : UInt64) (h : a + b = c) : p + a + b = p + c := by
  rw [UInt64.add_assoc, h]

/-- The header and parameters of an add-rotate-xor block in place: where its program, port
counts and families stand. -/
theorem at_arxHead {w : Nat} (p : Prog w) (hp : ProgFits p) (hpl : (encode p).data.toList.length < 2 ^ 32)
    (ni no nf : Nat) (hni : ni < 2 ^ 32) (hno : no < 2 ^ 32) (hnf : nf < 2 ^ 32) (q : UInt64) (rest : List UInt8)
    (h : At m q (u32Bytes (encode p).data.toList.length ++ ((encode p).data.toList ++ (u32Bytes ni ++ (u32Bytes no
      ++ (u32Bytes nf ++ rest)))))) :
    u32At (M m) (q + 4 + 8) = UInt64.ofNat w ∧ u32At (M m) (q + 4 + 16) = UInt64.ofNat p.ops.length
      ∧ At m (q + 4) ((encode p).data.toList ++ (u32Bytes ni ++ (u32Bytes no ++ (u32Bytes nf ++ rest))))
      ∧ u32At (M m) q = UInt64.ofNat (encode p).data.toList.length
      ∧ u32At (M m) (q + 4 + UInt64.ofNat (encode p).data.toList.length) = UInt64.ofNat ni
      ∧ u32At (M m) (q + 4 + UInt64.ofNat (encode p).data.toList.length + 4) = UInt64.ofNat no
      ∧ u32At (M m) (q + 4 + UInt64.ofNat (encode p).data.toList.length + 8) = UInt64.ofNat nf
      ∧ At m (q + 4 + UInt64.ofNat (encode p).data.toList.length + 12) rest
      ∧ (q + 4 + UInt64.ofNat (encode p).data.toList.length + 12).toNat = q.toNat + 16 + (encode p).data.toList.length := by
  obtain ⟨hw, -, -, hn1, hn2⟩ := hp
  have hw32 : w < 2 ^ 32 := by rcases hw with rfl | rfl <;> omega
  have hl := at_len m h
  simp only [List.length_append, len_u32] at hl
  have h4 := (at_split m h).2 (q + 4) (by rw [UInt64.toNat_add]; simp; omega)
  obtain ⟨hq8, -, hq16, -, -⟩ := at_prog m hb p hw32 (by omega) (by omega) hn2 (q + 4) _ h4
  have hat := at_u32 m hb hpl h
  generalize hL : (encode p).data.toList.length = L at hl hat hpl ⊢
  have e0 : (q + 4 + UInt64.ofNat L).toNat = q.toNat + 4 + L := by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  have e4 : (q + 4).toNat = q.toNat + 4 := by rw [UInt64.toNat_add]; simp; omega
  have hh := (at_split m h4).2 (q + 4 + UInt64.ofNat L) (by rw [e0, hL, e4])
  have hh4 := (at_split m hh).2 (q + 4 + UInt64.ofNat L + 4) (by rw [UInt64.toNat_add, e0]; simp; omega)
  have hh8 := (at_split m hh4).2 (q + 4 + UInt64.ofNat L + 8) (by rw [UInt64.toNat_add, e0, UInt64.toNat_add, e0]; simp; omega)
  have e12 : (q + 4 + UInt64.ofNat L + 12).toNat = q.toNat + 16 + L := by rw [UInt64.toNat_add, e0]; simp; omega
  have hh12 := (at_split m hh8).2 (q + 4 + UInt64.ofNat L + 12) (by rw [e12, UInt64.toNat_add, e0]; simp; omega)
  exact ⟨hq8, hq16, h4, hat, at_u32 m hb hni hh, at_u32 m hb hno hh4, at_u32 m hb hnf hh8, hh12, e12⟩

end model23

section model24
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

open Classical in
/-- **One call block in place, of any kind**: the check of the blocks from it is the check of the
blocks after it, from the position after it when every instance's advice and relation hold
(`FamsOk`) and from `bad` otherwise, the advice cursor past its instances. -/
theorem callsGo_step (k : CallKind) (b : CallBlock) (hk : k.Fits b) (n : Nat) (hn : n + 1 < 2 ^ 64) (A : Nat)
    (hA : A + famCount b.families * k.nops < 2 ^ 64) (p : UInt64) (l : List UInt8) (h : At m p (callBytes b ++ l)) :
    callsGo (M m) (UInt64.ofNat A) p (UInt64.ofNat (n + 1))
      = callsGo (M m) (UInt64.ofNat (A + famCount b.families * k.nops))
          (if FamsOk m.w k b.families A then UInt64.ofNat (p.toNat + (callBytes b).length) else bad) (UInt64.ofNat n) := by
  cases k with
  | keccak =>
    obtain ⟨hco, hnf, hff⟩ := hk
    have hcb : callBytes b = u32Bytes 12 ++ (u32Bytes 1667458411 ++ (u32Bytes 1714252641 ++ (u32Bytes 808465969
        ++ (u32Bytes 0 ++ (u32Bytes 25 ++ (u32Bytes 25 ++ (u32Bytes b.families.length ++ b.families.flatMap famBytes))))))) := by
      unfold callBytes
      rw [hco, keccakTag_bytes, show keccakFCo.tag.toUTF8.size = 12 from by decide +kernel]
      simp [keccakFCo, List.append_assoc]
    have hlb : (callBytes b).length = 32 + (b.families.flatMap famBytes).length := by
      rw [hcb]; simp only [List.length_append, len_u32]; omega
    rw [hcb] at h
    simp only [List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32] at hl
    have e4 := pos_add p 4 4 rfl (by omega)
    have e8 := pos_add p 8 8 rfl (by omega)
    have e12 := pos_add p 12 12 rfl (by omega)
    have e16 := pos_add p 16 16 rfl (by omega)
    have e20 := pos_add p 20 20 rfl (by omega)
    have e24 := pos_add p 24 24 rfl (by omega)
    have e28 := pos_add p 28 28 rfl (by omega)
    have e32 := pos_add p 32 32 rfl (by omega)
    have r0 := at_u32 m hb (by decide) h
    have h4 := (at_split m (l1 := u32Bytes 12) h).2 (p + 4) (by rw [e4]; simp)
    have r4 := at_u32 m hb (by decide) h4
    have h8 := (at_split m (l1 := u32Bytes 1667458411) h4).2 (p + 8) (by rw [e8, e4]; simp)
    have r8 := at_u32 m hb (by decide) h8
    have h12 := (at_split m (l1 := u32Bytes 1714252641) h8).2 (p + 12) (by rw [e12, e8]; simp)
    have r12 := at_u32 m hb (by decide) h12
    have h16 := (at_split m (l1 := u32Bytes 808465969) h12).2 (p + 16) (by rw [e16, e12]; simp)
    have r16 := at_u32 m hb (by decide) h16
    have h20 := (at_split m (l1 := u32Bytes 0) h16).2 (p + 20) (by rw [e20, e16]; simp)
    have r20 := at_u32 m hb (by decide) h20
    have h24 := (at_split m (l1 := u32Bytes 25) h20).2 (p + 24) (by rw [e24, e20]; simp)
    have r24 := at_u32 m hb (by decide) h24
    have h28 := (at_split m (l1 := u32Bytes 25) h24).2 (p + 28) (by rw [e28, e24]; simp)
    have r28 := at_u32 m hb hnf h28
    have h32 := (at_split m (l1 := u32Bytes b.families.length) h28).2 (p + 32) (by rw [e32, e28]; simp)
    rw [callsGo, ite_f (by simpa using not_bad_of_lt p (by omega)), dite_f (ofNat_succ_ne _ hn), ofNat_succ_sub _ hn]
    dsimp only
    rw [r0, r4, r8, r12, r16, r20, r24, r28]
    simp only [show (UInt64.ofNat 12 == 12) = true from rfl, show (UInt64.ofNat 1667458411 == 1667458411) = true from rfl,
      show (UInt64.ofNat 1714252641 == 1714252641) = true from rfl, show (UInt64.ofNat 808465969 == 808465969) = true from rfl,
      show (UInt64.ofNat 0 == 0) = true from rfl, show (UInt64.ofNat 25 == 25) = true from rfl, Bool.and_self, ite_true]
    rw [at_keccakFams m hb b.families hff hnf _ _ h32]
    have hA0 : A + famCount b.families * CallKind.nops .keccak = A := by simp [CallKind.nops]
    rw [hA0]
    by_cases hK : ∀ f ∈ b.families, ∀ r, r < f.count → keccakFCo.Rel ((f.inWords r).map m.w) ((f.outWords r).map m.w)
    · rw [ite_t hK, ite_t ((famsOk_keccak _ _ _).2 hK), e32, hlb]; congr 2; omega
    · rw [ite_f hK, ite_f (fun h' => hK ((famsOk_keccak _ _ _).1 h'))]
  | arx w pr =>
    obtain ⟨hco, hpf, hpl, hnf, hff⟩ := hk
    have hw := hpf.1
    have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> omega
    have hpf' := hpf
    obtain ⟨-, -, -, hn1, hn2⟩ := hpf'
    have hcb : callBytes b = u32Bytes 3 ++ ([97, 114, 120] ++ (u32Bytes (encode pr).data.toList.length
        ++ ((encode pr).data.toList ++ (u32Bytes pr.inputs ++ (u32Bytes pr.outputs.length
        ++ (u32Bytes b.families.length ++ b.families.flatMap famBytes)))))) := by
      unfold callBytes; rw [hco]; simp only [arxCo, arxTag_bytes, arxTag_size, List.append_assoc]
    have hlb : (callBytes b).length = 23 + (encode pr).data.toList.length + (b.families.flatMap famBytes).length := by
      rw [hcb]; simp only [List.length_append, len_u32, List.length_cons, List.length_nil]; omega
    rw [hcb] at h
    simp only [List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32, List.length_cons, List.length_nil] at hl
    have e4 := pos_add p 4 4 rfl (by omega)
    have e5 := pos_add p 5 5 rfl (by omega)
    have e6 := pos_add p 6 6 rfl (by omega)
    have e7 := pos_add p 7 7 rfl (by omega)
    have r0 := at_u32 m hb (by decide) h
    have h4 := (at_split m (l1 := u32Bytes 3) h).2 (p + 4) (by rw [e4]; simp)
    have b4 := at_byte m h4
    have h5 := (at_split m (l1 := [97]) h4).2 (p + 5) (by rw [e5, e4]; simp)
    have b5 := at_byte m h5
    have h6 := (at_split m (l1 := [114]) h5).2 (p + 6) (by rw [e6, e5]; simp)
    have b6 := at_byte m h6
    have h7 : At m (p + 7) (u32Bytes (encode pr).data.toList.length ++ ((encode pr).data.toList ++ (u32Bytes pr.inputs
        ++ (u32Bytes pr.outputs.length ++ (u32Bytes b.families.length ++ (b.families.flatMap famBytes ++ l)))))) :=
      (at_split m (l1 := [120]) h6).2 (p + 7) (by rw [e7, e6]; simp)
    obtain ⟨hq8, hq16, hparams, rL, rni, rno, rnf, hfams, epos⟩ := at_arxHead m hb pr hpf hpl pr.inputs pr.outputs.length
      b.families.length (by omega) (by omega) hnf (p + 7) _ h7
    have eq1 : p + 8 + UInt64.ofNat 3 = p + 7 + 4 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    have eq2 : p + 4 + UInt64.ofNat 3 = p + 7 := by rw [UInt64.add_assoc]; rfl
    rw [callsGo, ite_f (by simpa using not_bad_of_lt p (by omega)), dite_f (ofNat_succ_ne _ hn), ofNat_succ_sub _ hn]
    dsimp only
    rw [r0, b4, b5, b6, eq1, eq2, rL, rni, rno, rnf, hq8, hq16]
    have hwb : (UInt64.ofNat w == 32 || UInt64.ofNat w == 64) = true := by rcases hw with rfl | rfl <;> rfl
    simp only [show (UInt64.ofNat 3 == 12) = false from rfl, show (UInt64.ofNat 3 == 3) = true from rfl,
      show (UInt64.ofNat 3 == 4) = false from rfl, show ((97 : UInt8).toUInt64 == 97) = true from rfl,
      show ((114 : UInt8).toUInt64 == 114) = true from rfl, show ((120 : UInt8).toUInt64 == 120) = true from rfl,
      Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_eq_true, ite_false, ite_true, hwb]
    have hF := at_arxFams m hb 0 (p + 7 + 4) (.arx w pr) pr.inputs pr.outputs.length (by omega) (by omega) hq16
      (fun f f0 lf hfit hf r hr a ha => by
        obtain ⟨hc, hi, ho, hpp⟩ := hfit
        exact (at_arxInst0 m hb pr hpf (p + 7 + 4) _ hparams f hi ho hpp f0 lf hf r (by omega) (UInt64.ofNat a)).trans
          (decide_eq_decide.2 (and_congr (advOk_iff m hw64 pr _ a ha) Iff.rfl)))
      b.families hff hnf A _ l hA hfams
    simp only [CallKind.nops] at hF hA ⊢
    rw [hF.1, hF.2]
    by_cases hK : FamsOk m.w (.arx w pr) b.families A
    · rw [ite_t hK, ite_t hK, epos, hlb, e7]; congr 2; omega
    · rw [ite_f hK, ite_f hK]
  | arx2 pr =>
    obtain ⟨hco, hpf, hpl, hie, hoe, hnf, hff⟩ := hk
    have hpf' := hpf
    obtain ⟨-, -, -, hn1, hn2⟩ := hpf'
    have hcb : callBytes b = u32Bytes 4 ++ (u32Bytes 846754401 ++ (u32Bytes (encode pr).data.toList.length
        ++ ((encode pr).data.toList ++ (u32Bytes (pr.inputs / 2) ++ (u32Bytes (pr.outputs.length / 2)
        ++ (u32Bytes b.families.length ++ b.families.flatMap famBytes)))))) := by
      unfold callBytes; rw [hco]; simp only [arxCoPacked, arx2Tag_bytes, arx2Tag_size, List.append_assoc]
    have hlb : (callBytes b).length = 24 + (encode pr).data.toList.length + (b.families.flatMap famBytes).length := by
      rw [hcb]; simp only [List.length_append, len_u32]; omega
    rw [hcb] at h
    simp only [List.append_assoc] at h
    have hl := at_len m h
    simp only [List.length_append, len_u32] at hl
    have e4 := pos_add p 4 4 rfl (by omega)
    have e8 := pos_add p 8 8 rfl (by omega)
    have r0 := at_u32 m hb (by decide) h
    have h4 := (at_split m (l1 := u32Bytes 4) h).2 (p + 4) (by rw [e4]; simp)
    have r4 := at_u32 m hb (by decide) h4
    have h8 : At m (p + 8) (u32Bytes (encode pr).data.toList.length ++ ((encode pr).data.toList ++ (u32Bytes (pr.inputs / 2)
        ++ (u32Bytes (pr.outputs.length / 2) ++ (u32Bytes b.families.length ++ (b.families.flatMap famBytes ++ l)))))) :=
      (at_split m (l1 := u32Bytes 846754401) h4).2 (p + 8) (by rw [e8, e4]; simp)
    obtain ⟨hq8, hq16, hparams, rL, rni, rno, rnf, hfams, epos⟩ := at_arxHead m hb pr hpf hpl (pr.inputs / 2)
      (pr.outputs.length / 2) b.families.length (by omega) (by omega) hnf (p + 8) _ h8
    have eq1 : p + 8 + UInt64.ofNat 4 = p + 8 + 4 := rfl
    have eq2 : p + 4 + UInt64.ofNat 4 = p + 8 := by rw [UInt64.add_assoc]; rfl
    rw [callsGo, ite_f (by simpa using not_bad_of_lt p (by omega)), dite_f (ofNat_succ_ne _ hn), ofNat_succ_sub _ hn]
    dsimp only
    rw [r0, eq1, eq2, r4, rL, rni, rno, rnf, hq8, hq16]
    simp only [show (UInt64.ofNat 4 == 12) = false from rfl, show (UInt64.ofNat 4 == 3) = false from rfl,
      show (UInt64.ofNat 4 == 4) = true from rfl, show (UInt64.ofNat 846754401 == 846754401) = true from rfl,
      show (UInt64.ofNat 32 == 32) = true from rfl,
      Bool.false_and, Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.false_eq_true,
      ite_false, ite_true]
    have hF := at_arxFams m hb 1 (p + 8 + 4) (.arx2 pr) (pr.inputs / 2) (pr.outputs.length / 2) (by omega) (by omega) hq16
      (fun f f0 lf hfit hf r hr a ha => by
        obtain ⟨hc, hi, ho, hpp⟩ := hfit
        rw [← hi, ← ho]
        exact (at_arxInst1 m hb pr hpf (p + 8 + 4) _ hparams f (by omega) (by omega) hpp f0 lf hf r (by omega)
          (UInt64.ofNat a)).trans
          (decide_eq_decide.2 (and_congr (advOk_iff m (by decide) pr _ a ha) Iff.rfl)))
      b.families hff hnf A _ l hA hfams
    simp only [CallKind.nops] at hF hA ⊢
    rw [hF.1, hF.2]
    by_cases hK : FamsOk m.w (.arx2 pr) b.families A
    · rw [ite_t hK, ite_t hK, epos, hlb, e8]; congr 2; omega
    · rw [ite_f hK, ite_f hK]

end model24

section model25
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

/-- Block `i` is of kind `ks[i]`, within the format. -/
def KindsFit : List CallKind → List CallBlock → Prop
  | [], [] => True
  | k :: ks, b :: bs => k.Fits b ∧ KindsFit ks bs
  | _, _ => False

omit hb in
theorem fits_co {k : CallKind} {b : CallBlock} (h : k.Fits b) : b.co = k.co := by
  cases k with
  | keccak => exact h.1
  | arx w p => exact h.1
  | arx2 p => exact h.1

omit hb in
theorem famsOk_sat {k : CallKind} {b : CallBlock} (h : k.Fits b) (w : Nat → BitVec 64) (A : Nat) :
    FamsOk w k b.families A ↔ b.Sat w ∧ AdvFams w k b.families A := by
  rw [famsOk_iff]; unfold CallBlock.Sat; rw [fits_co h]

open Classical in
/-- **The call blocks in place**: the check passes them exactly when every block is satisfied and
every add-rotate-xor instance's advice, block by block from word `A`, is the registers its program
writes. -/
theorem at_calls : ∀ (ks : List CallKind) (bs : List CallBlock), KindsFit ks bs →
    bs.length < 2 ^ 32 → ∀ (A : Nat) (p : UInt64) (l : List UInt8), A + advLen ks bs < 2 ^ 64 →
      At m p (bs.flatMap callBytes ++ l) →
      callsGo (M m) (UInt64.ofNat A) p (UInt64.ofNat bs.length)
        = if (∀ b ∈ bs, b.Sat m.w) ∧ AdvBlocks m.w ks bs A
          then UInt64.ofNat (p.toNat + (bs.flatMap callBytes).length) else bad := by
  intro ks bs
  induction bs generalizing ks with
  | nil =>
    intro _ _ A p l _ h
    have hl := at_len m h
    simp [callsGo_zero _ _ p (not_bad_of_lt p (by simp at hl; omega)), AdvBlocks]
  | cons b bs ih =>
    intro hf hn A p l hA h
    match ks, hf with
    | k :: ks, ⟨hkb, hrest⟩ =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      have hl := at_len m h
      simp only [List.length_append] at hl
      simp only [advLen] at hA
      rw [show (b :: bs).length = bs.length + 1 from rfl,
        callsGo_step m hb k b hkb bs.length (by simp at hn; omega) A (by omega) p _ h]
      have hiff : ((∀ b' ∈ b :: bs, b'.Sat m.w) ∧ AdvBlocks m.w (k :: ks) (b :: bs) A)
          ↔ FamsOk m.w k b.families A
            ∧ ((∀ b' ∈ bs, b'.Sat m.w) ∧ AdvBlocks m.w ks bs (A + famCount b.families * k.nops)) := by
        rw [famsOk_sat hkb, AdvBlocks, List.forall_mem_cons]
        exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩, fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
      by_cases hK : FamsOk m.w k b.families A
      · have hq : (UInt64.ofNat (p.toNat + (callBytes b).length)).toNat = p.toNat + (callBytes b).length := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [ite_t hK, ih ks hrest (by simp at hn; omega) _ _ l (by omega) ((at_split m h).2 _ hq)]
        by_cases ha : (∀ b' ∈ bs, b'.Sat m.w) ∧ AdvBlocks m.w ks bs (A + famCount b.families * k.nops)
        · rw [ite_t ha, ite_t (hiff.2 ⟨hK, ha⟩), hq]
          congr 1; rw [List.flatMap_cons, List.length_append]; omega
        · rw [ite_f ha, ite_f (fun h' => ha (hiff.1 h').2)]
      · rw [ite_f hK, callsGo_bad, ite_f (fun h' => hK (hiff.1 h').1)]

end model25

/-! ### The check on a call circuit's bytes -/

open Classical in
/-- **On the bytes of a call circuit** whose call blocks are `Keccak-f[1600]` permutations and
add-rotate-xor programs (`arx`, `arx2`), each of the kind `ks` names within the format (its base
an `SLBC` v1 or v2 circuit within the format, every witness-slice table inside the witness, the
base's bytes fewer than `2^32`, the advice region below `2^64`), `checkSlcl` with the byte count
and the number of public words accepts exactly when `SlabCall.Circuit.Sat` holds and the witness
carries, after the base circuit's `numWords` words, every add-rotate-xor instance's registers
(`AdvBlocks`: block by block, family by family, instance by instance, one word an op). -/
theorem checkSlcl_iff (c : Dsig.Compiler.SlabCall.Circuit) (ks : List CallKind) (pub : List (BitVec 64))
    (w : Nat → BitVec 64) (hfit : c.base.FitsU32) (htw : ∀ t ∈ c.base.shoutTables, t.WF c.base.numWords)
    (hbase : (specBytes c.base).length < 2 ^ 32) (hk : KindsFit ks c.calls)
    (hn : c.calls.length < 2 ^ 32) (hadv : c.base.numWords + advLen ks c.calls < 2 ^ 64)
    (hlen : (slclBytes c).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) :
    checkSlcl (M ⟨slclBytes c, w, pub⟩) (UInt64.ofNat (slclBytes c).length) (UInt64.ofNat pub.length) = true
      ↔ c.Sat pub w ∧ AdvBlocks w ks c.calls c.base.numWords := by
  let m : Model := ⟨slclBytes c, w, pub⟩
  have hb : m.bytes.length < 2 ^ 64 - 1 := hlen
  have h0 : At m 0 (slclBytes c ++ []) := ⟨[], [], by rw [List.nil_append, List.append_nil, List.append_nil], rfl⟩
  unfold slclBytes at h0
  simp only [List.append_assoc, List.append_nil] at h0
  have hl := at_len m h0
  simp only [List.length_append, len_u32] at hl
  have r0 := at_u32 m hb (by decide) h0
  have h4 := (at_split m (l1 := u32Bytes 1279478867) h0).2 4 (by simp)
  have r4 := at_u32 m hb (by decide) h4
  have h8 := (at_split m (l1 := u32Bytes 1) h4).2 8 (by simp)
  have r8 := at_u32 m hb hbase h8
  have h12 := (at_split m (l1 := u32Bytes (specBytes c.base).length) h8).2 12 (by simp)
  have r20 : u32At (M m) 20 = UInt64.ofNat c.base.numWords := by
    have h12' := (at_split m h12).1
    rw [← specBytes4_nil] at h12'
    unfold specBytes4 hdrBytes4 at h12'
    simp only [List.append_assoc] at h12'
    have := at_f32k m hb (pre := u32Bytes 1128418387 ++ u32Bytes (verOf c.base [])) (v := c.base.numWords) 8
      (by simp) hfit.1 (by simpa only [List.append_assoc] using h12')
    exact this
  have hn12 : (12 + UInt64.ofNat (specBytes c.base).length).toNat = 12 + (specBytes c.base).length := by
    rw [UInt64.toNat_add]; simp; omega
  have hcn := (at_split m h12).2 (12 + UInt64.ofNat (specBytes c.base).length) (by rw [hn12]; simp)
  have rcn := at_u32 m hb hn hcn
  have hn16 : (16 + UInt64.ofNat (specBytes c.base).length).toNat = 16 + (specBytes c.base).length := by
    rw [UInt64.toNat_add]; simp; omega
  have hcalls := (at_split m (l1 := u32Bytes c.calls.length) hcn).2 (16 + UInt64.ofNat (specBytes c.base).length)
    (by rw [hn16, hn12]; simp; omega)
  have hcg := at_calls m hb ks c.calls hk hn c.base.numWords _ [] hadv (by simpa using hcalls)
  have hbase' : At ⟨slclBytes c, w, pub⟩ 12 (specBytes4 c.base []) := by
    rw [specBytes4_nil]; exact (at_split m h12).1
  have hchk := checkAt_iff (slclBytes c) 12 c.base [] pub w hbase' hfit htw (by simp) (by simp) hlen hpub
  rw [specBytes4_nil] at hchk
  have hlenb : ¬ UInt64.ofNat (slclBytes c).length = bad := by
    intro e; have := congrArg UInt64.toNat e; simp [bad] at this; omega
  have hbf' : (bad == UInt64.ofNat (slclBytes c).length) = false := by
    rw [beq_eq_false_iff_ne]; exact fun e => hlenb e.symm
  show checkSlcl (M m) _ _ = true ↔ _
  unfold checkSlcl
  dsimp only
  rw [r0, r4, r8, rcn, r20, hcg]
  simp only [show (UInt64.ofNat 1279478867 == 1279478867) = true from rfl, show (UInt64.ofNat 1 == 1) = true from rfl,
    Bool.true_and]
  have hend : (12 + UInt64.ofNat (specBytes c.base).length) = UInt64.ofNat ((12 : UInt64).toNat + (specBytes c.base).length) := by
    apply UInt64.toNat_inj.1; rw [hn12]; simp; omega
  rw [hend]
  unfold Dsig.Compiler.SlabCall.Circuit.Sat
  by_cases hs : c.base.Sat pub w
  · have hc : checkAt (M m) 12 (UInt64.ofNat ((12 : UInt64).toNat + (specBytes c.base).length)) (UInt64.ofNat pub.length) = true :=
      (hchk.2 ⟨hs, by simp⟩)
    rw [hc, Bool.true_and]
    by_cases hb' : (∀ b ∈ c.calls, b.Sat w) ∧ AdvBlocks w ks c.calls c.base.numWords
    · rw [ite_t hb']
      have : (16 + UInt64.ofNat (specBytes c.base).length).toNat + (c.calls.flatMap callBytes).length
          = (slclBytes c).length := by
        rw [hn16]; unfold slclBytes; simp only [List.length_append, len_u32, List.length_nil]; omega
      rw [this]
      simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]
      exact ⟨fun _ => ⟨⟨hs, hb'.1⟩, hb'.2⟩, fun _ => hlenb⟩
    · rw [ite_f hb']
      simp only [hbf', Bool.false_and]
      exact ⟨fun h => absurd h (by decide), fun h => absurd ⟨h.1.2, h.2⟩ hb'⟩
  · have hc : checkAt (M m) 12 (UInt64.ofNat ((12 : UInt64).toNat + (specBytes c.base).length)) (UInt64.ofNat pub.length) = false := by
      cases e : checkAt (M m) 12 (UInt64.ofNat ((12 : UInt64).toNat + (specBytes c.base).length)) (UInt64.ofNat pub.length)
      · rfl
      · exact absurd (hchk.1 e).1 hs
    rw [hc, Bool.false_and]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.1.1 hs⟩

#assert_std_axioms checkSlcl_iff checkAt_iff at_calls callsGo_step at_arxFams at_arxInst0 at_arxInst1 at_opVal kperm_ok kround_ok

/-! ## Calls: an honest witness is accepted

`advWit ks c w` is `w` below the base circuit's `numWords` words and, above them, every
add-rotate-xor instance's registers as `CallKind.adv` computes them from `w` (`blockFill`); past the
advice it is `w` again. `checkSlcl_complete`: for a well-formed call circuit (`Circuit.WF`, so every
port word lies below `numWords`) satisfied by `w`, `checkSlcl` accepts `advWit ks c w`, which agrees
with `w` on the circuit's words. -/

section complete
open Dsig.Compiler.SlabCall

/-- A word of the linear form's terms lies below `n` when the form is bounded by `n`. -/
theorem lin_words_lt {n : Nat} {l : SlabLin} (h : l.Bounded n) : ∀ i ∈ linWords l, i < n := by
  intro i hi
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
  exact h t ht

/-- **A well-formed circuit's satisfaction depends only on its words.** -/
theorem base_sat_agree (c : SlabCircuit) (hwf : c.WF) (pub : List (BitVec 64)) (w w' : Nat → BitVec 64)
    (h : ∀ i, i < c.numWords → w' i = w i) (hs : c.Sat pub w) : c.Sat pub w' := by
  obtain ⟨hpi, hand, hmul, htab, hrdw⟩ := hwf
  obtain ⟨hlen, hpub, hA, hM, hR⟩ := hs
  refine ⟨hlen, fun k hk hkw => ?_, fun r hr => ?_, fun r hr => ?_, fun rd hrd => ?_⟩
  · rw [h _ (hpi _ (List.getElem_mem hkw))]; exact hpub k hk hkw
  · obtain ⟨ha, hb, hc⟩ := hand r hr
    refine (row_sat_congr fun i hi => ?_).1 (hA r hr)
    simp only [rowWords, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact (h i (lin_words_lt ha i hi)).symm
    · exact (h i (lin_words_lt hb i hi)).symm
    · exact (h i (lin_words_lt hc i hi)).symm
  · obtain ⟨h1, h2, h3, h4⟩ := hmul r hr
    refine (mul_sat_congr fun i hi => ?_).1 (hM r hr)
    simp only [mulWords, List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact (h i (lin_words_lt h1 i hi)).symm
    · exact (h i (lin_words_lt h2 i hi)).symm
    · exact (h i (lin_words_lt h3 i hi)).symm
    · exact (h i (lin_words_lt h4 i hi)).symm
  · obtain ⟨-, hab, hvb⟩ := hrdw rd hrd
    refine read_sat_agree (fun i hi => ?_) (fun t ht i hi => ?_) (hR rd hrd)
    · simp only [readWordsOf, List.mem_append, List.mem_flatMap] at hi
      rcases hi with hi | ⟨v, hv, hi⟩
      · exact h i (lin_words_lt hab i hi)
      · exact h i (lin_words_lt (hvb v hv) i hi)
    · obtain ⟨-, hw⟩ := htab t ht
      obtain ⟨ab, tw, src⟩ := t
      cases src with
      | publicTable rows => simp [tableWords] at hi
      | witnessSlice off =>
        simp only [tableWords, List.mem_map, List.mem_range] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        exact h _ (by simp at hw; omega)

/-- The advice value an add-rotate-xor family list from word `A` holds at word `i`, if one does. -/
def famFill (w : Nat → BitVec 64) (k : CallKind) : List Family → Nat → Nat → Option (BitVec 64)
  | [], _, _ => none
  | f :: fs, A, i =>
    if A ≤ i ∧ i < A + f.count * k.nops then
      some ((k.adv ((f.inWords ((i - A) / k.nops)).map w)).getD ((i - A) % k.nops) 0)
    else famFill w k fs (A + f.count * k.nops) i

/-- The advice value the blocks from word `A` hold at word `i`, if one does. -/
def blockFill (w : Nat → BitVec 64) : List CallKind → List CallBlock → Nat → Nat → Option (BitVec 64)
  | k :: ks, b :: bs, A, i =>
    match famFill w k b.families A i with
    | some v => some v
    | none => blockFill w ks bs (A + famCount b.families * k.nops) i
  | _, _, _, _ => none

/-- `w` on the circuit's words, every add-rotate-xor instance's registers after them. -/
def advWit (ks : List CallKind) (c : Circuit) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  if i < c.base.numWords then w i else (blockFill w ks c.calls c.base.numWords i).getD (w i)

theorem famFill_above (w : Nat → BitVec 64) (k : CallKind) :
    ∀ (fs : List Family) (A i : Nat), A + famCount fs * k.nops ≤ i → famFill w k fs A i = none
  | [], _, _, _ => rfl
  | f :: fs, A, i, h => by
    rw [famCount_cons, Nat.add_mul] at h
    rw [famFill, if_neg (by omega)]
    exact famFill_above w k fs _ i (by omega)

theorem famFill_below (w : Nat → BitVec 64) (k : CallKind) :
    ∀ (fs : List Family) (A i : Nat), i < A → famFill w k fs A i = none
  | [], _, _, _ => rfl
  | f :: fs, A, i, h => by
    rw [famFill, if_neg (by omega)]
    exact famFill_below w k fs _ i (by omega)

theorem blockFill_below (w : Nat → BitVec 64) :
    ∀ (ks : List CallKind) (bs : List CallBlock) (A i : Nat), i < A → blockFill w ks bs A i = none
  | [], _, _, _, _ => by cases ‹List CallBlock› <;> rfl
  | _ :: _, [], _, _, _ => rfl
  | k :: ks, b :: bs, A, i, h => by
    rw [blockFill, famFill_below w k b.families A i h]
    exact blockFill_below w ks bs _ i (by omega)

/-- The families' advice, read off any witness that holds `famFill`'s values and agrees with `w` on
the instances' input words. -/
theorem advFams_of_fill (w v : Nat → BitVec 64) (k : CallKind) :
    ∀ (fs : List Family) (A : Nat),
      (∀ i x, famFill w k fs A i = some x → v i = x) →
      (∀ f ∈ fs, ∀ r, r < f.count → (f.inWords r).map v = (f.inWords r).map w) →
      AdvFams v k fs A
  | [], _, _, _ => trivial
  | f :: fs, A, hv, hin => by
    refine ⟨fun r hr j hj => ?_, advFams_of_fill w v k fs _ (fun i x hx => ?_) (fun f' hf' => hin f' (List.mem_cons_of_mem _ hf'))⟩
    · have hlt : A + r * k.nops + j < A + f.count * k.nops := by
        have : (r + 1) * k.nops ≤ f.count * k.nops := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hdiv : (A + r * k.nops + j - A) / k.nops = r := by
        rw [show A + r * k.nops + j - A = j + k.nops * r by rw [Nat.mul_comm]; omega,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (A + r * k.nops + j - A) % k.nops = j := by
        rw [show A + r * k.nops + j - A = j + k.nops * r by rw [Nat.mul_comm]; omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hj]
      have := hv (A + r * k.nops + j) _ (by rw [famFill, if_pos ⟨by omega, hlt⟩])
      rw [this, hdiv, hmod, hin f List.mem_cons_self r hr]
    · by_cases hi : A + f.count * k.nops ≤ i
      · exact hv i x (by rw [famFill, if_neg (by omega)]; exact hx)
      · rw [famFill_below w k fs _ i (by omega)] at hx; cases hx

/-- The blocks' advice, read off any witness that holds `blockFill`'s values and agrees with `w` on
the instances' input words. -/
theorem advBlocks_of_fill (w v : Nat → BitVec 64) :
    ∀ (ks : List CallKind) (bs : List CallBlock) (A : Nat),
      (∀ i x, blockFill w ks bs A i = some x → v i = x) →
      (∀ b ∈ bs, ∀ f ∈ b.families, ∀ r, r < f.count → (f.inWords r).map v = (f.inWords r).map w) →
      AdvBlocks v ks bs A
  | [], _, _, _, _ => by cases ‹List CallBlock› <;> trivial
  | _ :: _, [], _, _, _ => trivial
  | k :: ks, b :: bs, A, hv, hin => by
    refine ⟨advFams_of_fill w v k b.families A (fun i x hx => hv i x (by rw [blockFill, hx])) (hin b List.mem_cons_self),
      advBlocks_of_fill w v ks bs _ (fun i x hx => ?_) (fun b' hb' => hin b' (List.mem_cons_of_mem _ hb'))⟩
    by_cases hi : A + famCount b.families * k.nops ≤ i
    · exact hv i x (by rw [blockFill, famFill_above w k b.families A i hi]; exact hx)
    · rw [blockFill_below w ks bs _ i (by omega)] at hx; cases hx

/-- In a well-formed call circuit, a witness that agrees with `w` on the circuit's words reads
every instance's input and output words as `w` does. -/
theorem ports_agree (c : Circuit) (hwf : c.WF) (w v : Nat → BitVec 64) (h : ∀ i, i < c.base.numWords → v i = w i) :
    ∀ b ∈ c.calls, ∀ f ∈ b.families, ∀ r, r < f.count →
      (f.inWords r).map v = (f.inWords r).map w ∧ (f.outWords r).map v = (f.outWords r).map w := by
  intro b hb f hf r hr
  have hw := ((hwf.2 b hb) f hf).2.2 r hr
  exact ⟨List.map_congr_left fun i hi => h i (hw i (List.mem_append.2 (.inl hi))),
    List.map_congr_left fun i hi => h i (hw i (List.mem_append.2 (.inr hi)))⟩

theorem advWit_low (ks : List CallKind) (c : Circuit) (w : Nat → BitVec 64) :
    ∀ i, i < c.base.numWords → advWit ks c w i = w i := by
  intro i hi; simp [advWit, hi]

theorem advWit_fill (ks : List CallKind) (c : Circuit) (w : Nat → BitVec 64) :
    ∀ i x, blockFill w ks c.calls c.base.numWords i = some x → advWit ks c w i = x := by
  intro i x hx
  by_cases hi : i < c.base.numWords
  · rw [blockFill_below w ks c.calls _ i hi] at hx; cases hx
  · simp [advWit, hi, hx]

open Classical in
/-- **An honest witness is accepted.** For a well-formed call circuit within the format (the
hypotheses of `checkSlcl_iff`) satisfied by `w`, `checkSlcl` accepts `advWit ks c w`: `w` on the
circuit's words and every add-rotate-xor instance's registers after them. -/
theorem checkSlcl_complete (c : Circuit) (ks : List CallKind) (pub : List (BitVec 64)) (w : Nat → BitVec 64)
    (hwf : c.WF) (hfit : c.base.FitsU32) (hbase : (specBytes c.base).length < 2 ^ 32) (hk : KindsFit ks c.calls)
    (hn : c.calls.length < 2 ^ 32) (hadv : c.base.numWords + advLen ks c.calls < 2 ^ 64)
    (hlen : (slclBytes c).length < 2 ^ 64 - 1) (hpub : pub.length < 2 ^ 32) (hs : c.Sat pub w) :
    checkSlcl (M ⟨slclBytes c, advWit ks c w, pub⟩) (UInt64.ofNat (slclBytes c).length) (UInt64.ofNat pub.length) = true := by
  have hagree := advWit_low ks c w
  have hports := ports_agree c hwf w (advWit ks c w) hagree
  rw [checkSlcl_iff c ks pub _ hfit hwf.1.2.2.2.1 hbase hk hn hadv hlen hpub]
  refine ⟨⟨base_sat_agree c.base hwf.1 pub w _ hagree hs.1, fun b hb f hf r hr => ?_⟩,
    advBlocks_of_fill w _ ks c.calls _ (advWit_fill ks c w) (fun b hb f hf r hr => (hports b hb f hf r hr).1)⟩
  rw [(hports b hb f hf r hr).1, (hports b hb f hf r hr).2]
  exact hs.2 b hb f hf r hr

#assert_std_axioms checkSlcl_complete

end complete

end Dsig.Verifier.SlbcCheckCSound
