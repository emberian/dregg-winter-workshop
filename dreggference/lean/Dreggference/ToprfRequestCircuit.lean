-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabHashBank
import Dsig.Compiler.SlabGf64
import Dsig.Compiler.SlabRunArray
import Dsig.Tactics.StdAxioms

/-!
# `Dreggference.ToprfRequest`: the request circuit of the directory function (v4)

A reader who asks the directory for a handle sends `B = A r + e + H(seed)` over `Z_{2^64}` in
dimension `n` and proves that it knows `seed` and ternary `r`, `e`. The proof is this circuit.

The reader commits to `seed`, to one code `XI i < 16` per coordinate (bit 0: `r_i ≠ 0`, bit 1:
`r_i < 0`, bit 2: `e_i ≠ 0`, bit 3: `e_i < 0`) and to one byte `TB i` per coordinate (the carry of
that coordinate plus 128). A challenge `λ ∈ [0, 2^128)^n` is drawn from the commitment, and both
sides compute `μ = Mᵀ λ` and `ρ` from the request. The circuit checks

* the codes and bytes are in range and well formed,
* the commitment `C` is the sponge of `seed`, the packed codes and the packed bytes (`commitN`),
* `Σ_i [ λ_i (w0_i + 2^64 TB_i) + μ_i ⊙ r_i ] ≡ ρ (mod 2^192)` with `w0_i = H_i + e_i` modulo `2^64`
  and `H_i` lane `i mod 17` of the one-block `TurboSHAKE256` of the tag, `i / 17` and the seed.

`circuit_sound` states this for every `n`; `toprfRequestCircuit` is `n = 3072`.

## Shape

Every word has a fixed address (`pubN`, `xiAt`, `tbAt`, `bkBase`, `pkBase`, `win`). The rows that
repeat are uniform blocks, so the descriptor holds each template once:

* the bank (`SlabHashBank.bankBlock`): the twelve rounds of every permutation, `nH n` slots for
  `H` and `nC n` for the commitment sponge;
* `hAbsBlock`: slot `j` of `H` absorbs the tag, `j` (the block's index constant) and the seed;
* `mainBlock`: one instance per coordinate. It checks the code and the byte, masks `μ_i` by the
  sign of `r_i`, and adds the ten addend words of the coordinate into a carry-save sum of three
  64-bit limbs (`chainRows`): each addend costs one carry word, and the top bit of a limb's old
  carry word enters the next limb. The three partial sums are written out once per coordinate;
* `laneBlock t` (`t < 17`): `w0_i = H_i + e_i` for the coordinates `i ≡ t (mod 17)`, whose hash
  lanes are 325 words apart.

The four products of a coordinate (`λ_i` is two words, `w0_i + 2^64 TB_i` two) are multiplication
rows on bare words. Three carry rows at the end resolve the carry-save sum against `ρ`.
`order n` lists a definition for every word, in an order in which each reads only the inputs and
earlier words (`Circuit.runOkFast` checks it when the circuit is emitted).
-/

namespace Dreggference.ToprfRequest

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabHashBank Dsig.Compiler.SlabGf64
open Dsig.Compiler.SlabCall

set_option autoImplicit false

/-! ## Addresses -/

/-- The public words: `C[4]`, `RHO[3]`, `LAM[2n]`, `MU[3n]`. -/
def pubN (n : Nat) : Nat := 7 + 5 * n
/-- Word `h` (`h < 2`) of `λ_i`. -/
def lamAt (i h : Nat) : Nat := 7 + 2 * i + h
/-- Word `k` (`k < 3`) of `μ_i`. -/
def muAt (n i k : Nat) : Nat := 7 + 2 * n + 3 * i + k
def seedAt (n k : Nat) : Nat := pubN n + k
def xiAt (n i : Nat) : Nat := pubN n + 4 + i
def tbAt (n i : Nat) : Nat := pubN n + 4 + n + i
/-- The first word of the bank. -/
def bkBase (n : Nat) : Nat := pubN n + 4 + 2 * n
/-- Hash blocks of `H`: 17 coordinates each. -/
def nH (n : Nat) : Nat := (n + 16) / 17
/-- Limbs of the commitment's message: two of tag, four of seed, the packed codes and bytes. -/
def cmtLen (n : Nat) : Nat := 6 + n / 16 + n / 8
/-- Blocks of the commitment sponge. -/
def nC (n : Nat) : Nat := cmtLen n / 17 + 1
def nSlots (n : Nat) : Nat := nH n + nC n
/-- The packed codes (`n / 16` words), then the packed bytes (`n / 8` words). -/
def pkBase (n : Nat) : Nat := bkBase n + 325 * nSlots n
/-- The carry-save state before coordinate 0: six words. Coordinate `i` owns the 25 words after
the state it starts from. -/
def lcBase (n : Nat) : Nat := pkBase n + n / 16 + n / 8
/-- Word `q` of the window of coordinate `i`: `q < 6` the state it starts from (three carry words,
three sums), `6` is `w0`, `7 .. 14` the products, `15 .. 17` the masked `μ`, `18 .. 24` inner carry
words, `25 .. 30` the state it leaves. -/
def win (n i q : Nat) : Nat := lcBase n + 25 * i + q
/-- The three carry words of the final addition. -/
def finBase (n : Nat) : Nat := lcBase n + 25 * n + 6
def numW (n : Nat) : Nat := finBase n + 3
/-- Slot `m` of the commitment sponge. -/
def cSlot (n m : Nat) : Nat := slot (bkBase n) (nH n + m)

theorem win_succ (n i q : Nat) : win n (i + 1) q = win n i (25 + q) := by
  unfold win; omega

/-! ## Arithmetic -/

/-- A full adder on naturals: the sum of three is their XOR plus twice their majority. -/
theorem full_add : ∀ (f a b c : Nat), a + b + c ≤ f →
    a + b + c = (a ^^^ b ^^^ c) + 2 * (((a ^^^ c) &&& (b ^^^ c)) ^^^ c)
  | 0, a, b, c, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha hb hc
    decide
  | f + 1, a, b, c, h => by
    have ih := full_add f (a / 2) (b / 2) (c / 2) (by omega)
    have hx : (a ^^^ b ^^^ c) / 2 = a / 2 ^^^ b / 2 ^^^ c / 2 := by
      rw [Nat.xor_div_two, Nat.xor_div_two]
    have hm : (((a ^^^ c) &&& (b ^^^ c)) ^^^ c) / 2 = ((a / 2 ^^^ c / 2) &&& (b / 2 ^^^ c / 2)) ^^^ c / 2 := by
      rw [Nat.xor_div_two, Nat.and_div_two, Nat.xor_div_two, Nat.xor_div_two]
    rw [← hx, ← hm] at ih
    have x1 := @Nat.xor_mod_two_eq_one (a ^^^ b) c
    have x2 := @Nat.xor_mod_two_eq_one a b
    have m1 := @Nat.xor_mod_two_eq_one ((a ^^^ c) &&& (b ^^^ c)) c
    have m2 := @Nat.and_mod_two_eq_one (a ^^^ c) (b ^^^ c)
    have m3 := @Nat.xor_mod_two_eq_one a c
    have m4 := @Nat.xor_mod_two_eq_one b c
    omega

theorem full_add' (a b c : Nat) : a + b + c = (a ^^^ b ^^^ c) + 2 * (((a ^^^ c) &&& (b ^^^ c)) ^^^ c) :=
  full_add (a + b + c) a b c (Nat.le_refl _)

/-- An even number and a bit have no bit in common. -/
theorem xor_low (e u : Nat) (he : e % 2 = 0) (hu : u ≤ 1) : e ^^^ u = e + u := by
  have h := full_add' e u 0
  simp only [Nat.xor_zero, Nat.add_zero] at h
  have hz : e &&& u = 0 := by
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · exact Nat.and_zero e
    · rw [Nat.and_one_is_mod]; exact he
  omega

theorem shl1_toNat (x : BitVec 64) : (x <<< 1).toNat = 2 * x.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem shr63_toNat (x : BitVec 64) : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shr63_le (x : BitVec 64) : (x >>> 63).toNat ≤ 1 := by
  rw [shr63_toNat]
  have := x.isLt
  omega

/-- The low bit of a one-bit word is its value. -/
theorem bit0_shr63 (x : BitVec 64) : ((x >>> 63).getLsbD 0).toNat = (x >>> 63).toNat := by
  have h := shr63_le x
  have e : (x >>> 63).getLsbD 0 = decide ((x >>> 63).toNat % 2 = 1) := Nat.testBit_zero _
  rw [e]
  rcases (by omega : (x >>> 63).toNat = 0 ∨ (x >>> 63).toNat = 1) with e | e <;> rw [e] <;> rfl

/-- A shifted word and a top bit, as a number. -/
theorem shl_xor_top (x y : BitVec 64) :
    ((x <<< 1) ^^^ (y >>> 63)).toNat = 2 * x.toNat % 2 ^ 64 + y.toNat / 2 ^ 63 := by
  have he : (x <<< 1).toNat % 2 = 0 := by rw [shl1_toNat]; omega
  have hu := shr63_le y
  rw [BitVec.toNat_xor, xor_low _ _ he hu, shl1_toNat, shr63_toNat]

theorem csa_nat {S Kin x K' : BitVec 64} (hK : K' = ((S ^^^ x) &&& (Kin ^^^ x)) ^^^ x) :
    (S ^^^ Kin ^^^ x).toNat + 2 * K'.toNat = S.toNat + Kin.toNat + x.toNat := by
  rw [hK]
  simp only [BitVec.toNat_xor, BitVec.toNat_and]
  exact (full_add' S.toNat Kin.toNat x.toNat).symm

/-- One carry-save step on a limb held as `S + 2 K`: it takes in the addend `x` and the bit `u`, and
hands on the top bit of `K`. -/
theorem csa_step {S K x u K' : BitVec 64} (hu : u.toNat ≤ 1)
    (h : ((S ^^^ x) &&& (((K <<< 1) ^^^ u) ^^^ x)) ^^^ (x ^^^ K') = 0#64) :
    (S ^^^ ((K <<< 1) ^^^ u) ^^^ x).toNat + 2 * K'.toNat + 2 ^ 64 * (K >>> 63).toNat =
      S.toNat + 2 * K.toNat + x.toNat + u.toNat := by
  have hK : K' = ((S ^^^ x) &&& (((K <<< 1) ^^^ u) ^^^ x)) ^^^ x := by
    rw [BitVec.xor_eq_zero_iff.1 h, BitVec.xor_comm x K', BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]
  have he : (K <<< 1).toNat % 2 = 0 := by rw [shl1_toNat]; omega
  have hkin : ((K <<< 1) ^^^ u).toNat = 2 * K.toNat % 2 ^ 64 + u.toNat := by
    rw [BitVec.toNat_xor, xor_low _ _ he hu, shl1_toNat]
  have h1 := csa_nat hK
  rw [hkin] at h1
  rw [shr63_toNat]
  have := K.isLt
  omega

/-- A word whose bits from `k` on are zero is below `2 ^ k`. -/
theorem toNat_lt_of_bits (x : BitVec 64) (k : Nat) (h : ∀ i, k ≤ i → i < 64 → x.getLsbD i = false) :
    x.toNat < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hik
  by_cases hi : i < 64
  · exact h i hik hi
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem mul_expand (c l0 l1 x t : Nat) :
    (l0 + c * l1) * (x + c * t) = l0 * x + c * (l1 * x) + c * (l0 * t) + c * (c * (l1 * t)) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm l0 c t, Nat.mul_assoc c l1 x,
    Nat.mul_assoc c l1 (c * t), Nat.mul_left_comm l1 c t]
  omega

theorem xor4 (a p q s : BitVec 64) : (a ^^^ p) ^^^ (q ^^^ s) = q ^^^ ((a ^^^ s) ^^^ p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases p.getLsbD i <;> cases q.getLsbD i <;> cases s.getLsbD i <;> rfl

theorem foldl_range_congr {α : Type} (f g : α → Nat → α) (m : Nat) (h : ∀ a t, t < m → f a t = g a t) :
    ∀ a, (List.range m).foldl f a = (List.range m).foldl g a := by
  induction m with
  | zero => intro a; rfl
  | succ m ih =>
    intro a
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (fun a t ht => h a t (by omega))]
    exact h _ m (by omega)

/-! ## Operations that select bits -/

/-- Bit 1 alone, bit 3 alone, the bits from 4 on. -/
def keep1 : SlabShiftOp := .rsm 0 0 ⟨6, 1, 0⟩
def keep3 : SlabShiftOp := .rsm 0 0 ⟨6, 3, 0⟩
def keepHi : SlabShiftOp := .rsm 0 0 ⟨6, 4, 59⟩
/-- Bits 2 and 3 as a signed two-bit number, sign-extended: `0`, `1` or `2^64 - 1`. -/
def eOp : SlabShiftOp := .rsm 4 62 ⟨6, 0, 63⟩
/-- `eOp` shifted left by one. -/
def eOp1 : SlabShiftOp := .rsm 4 61 ⟨6, 1, 62⟩
/-- Bit 1 at bit 0. -/
def negOp : SlabShiftOp := .rsm 1 0 ⟨6, 0, 0⟩

theorem keep1_src : ∀ i, i < 64 → keep1.src i = if i = 1 then some 1 else none := by decide +kernel
theorem keep3_src : ∀ i, i < 64 → keep3.src i = if i = 3 then some 3 else none := by decide +kernel
theorem keepHi_src : ∀ i, i < 64 → keepHi.src i = if 4 ≤ i then some i else none := by decide +kernel
theorem eOp_src : ∀ i, i < 64 → eOp.src i = if i = 0 then some 2 else some 3 := by decide +kernel
theorem eOp1_src : ∀ i, i < 64 → eOp1.src i = if i = 0 then none else if i = 1 then some 2 else some 3 := by
  decide +kernel
theorem negOp_src : ∀ i, i < 64 → negOp.src i = if i = 0 then some 1 else none := by decide +kernel

theorem op_bit (op : SlabShiftOp) (x : BitVec 64) (i : Nat) (hi : i < 64) (f : Option Nat)
    (h : op.src i = f) : (op.eval x).getLsbD i = f.elim false x.getLsbD := by
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi, h]

/-- An operation that keeps bit `k` alone. -/
theorem keep_bit (op : SlabShiftOp) (k : Nat)
    (hsrc : ∀ i, i < 64 → op.src i = if i = k then some k else none)
    (x : BitVec 64) (i : Nat) (hi : i < 64) : (op.eval x).getLsbD i = (decide (i = k) && x.getLsbD k) := by
  rw [op_bit op x i hi _ (hsrc i hi)]
  by_cases e : i = k
  · rw [ite_eq_left e, decide_eq_true e]; rfl
  · rw [ite_eq_right e, decide_eq_false e]; rfl

theorem keepHi_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (keepHi.eval x).getLsbD i = (decide (4 ≤ i) && x.getLsbD i) := by
  rw [op_bit keepHi x i hi _ (keepHi_src i hi)]
  by_cases e : 4 ≤ i
  · rw [ite_eq_left e, decide_eq_true e]; rfl
  · rw [ite_eq_right e, decide_eq_false e]; rfl

theorem allOnes_bit (i : Nat) (hi : i < 64) : (BitVec.allOnes 64).getLsbD i = true := by
  rw [BitVec.getLsbD_allOnes]
  exact decide_eq_true hi

theorem one_bit (i : Nat) : (1#64).getLsbD i = decide (i = 0) := by
  rw [BitVec.getLsbD_one]
  rfl

theorem spread_eval (k : Nat) (hk : k < 64) (x : BitVec 64) :
    (spreadOp k).eval x = if x.getLsbD k then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [spreadOp_bit k hk x i hi]
  cases x.getLsbD k
  · show false = (0#64).getLsbD i
    rw [BitVec.getLsbD_zero]
  · show true = (BitVec.allOnes 64).getLsbD i
    rw [BitVec.getLsbD_allOnes]
    exact (decide_eq_true hi).symm

/-- `e_i ∈ {0, 1, -1}` as a word, from bits 2 (nonzero) and 3 (negative) of the code. -/
def eWord (xi : BitVec 64) : BitVec 64 :=
  if xi.getLsbD 3 then BitVec.allOnes 64 else if xi.getLsbD 2 then 1#64 else 0#64

theorem eOp_eval (x : BitVec 64) (h : x.getLsbD 3 = true → x.getLsbD 2 = true) : eOp.eval x = eWord x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [op_bit eOp x i hi _ (eOp_src i hi)]
  unfold eWord
  by_cases e : i = 0
  · rw [ite_eq_left e]
    show x.getLsbD 2 = _
    cases h3 : x.getLsbD 3
    · cases x.getLsbD 2
      · show false = (0#64).getLsbD i
        rw [BitVec.getLsbD_zero]
      · show true = (1#64).getLsbD i
        rw [one_bit]
        exact (decide_eq_true e).symm
    · rw [h h3]
      show true = (BitVec.allOnes 64).getLsbD i
      exact (allOnes_bit i hi).symm
  · rw [ite_eq_right e]
    show x.getLsbD 3 = _
    cases x.getLsbD 3
    · cases x.getLsbD 2
      · show false = (0#64).getLsbD i
        rw [BitVec.getLsbD_zero]
      · show false = (1#64).getLsbD i
        rw [one_bit]
        exact (decide_eq_false e).symm
    · show true = (BitVec.allOnes 64).getLsbD i
      exact (allOnes_bit i hi).symm

theorem eOp1_eval (x : BitVec 64) : eOp1.eval x = eOp.eval x <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [op_bit eOp1 x i hi _ (eOp1_src i hi), BitVec.getLsbD_shiftLeft]
  by_cases e0 : i = 0
  · subst e0; simp
  · rw [op_bit eOp x (i - 1) (by omega) _ (eOp_src (i - 1) (by omega))]
    by_cases e1 : i = 1
    · subst e1; simp
    · have e2 : ¬ i - 1 = 0 := by omega
      have e3 : ¬ i < 1 := by omega
      simp [e0, e1, e2, e3, hi]

theorem negOp_toNat (x : BitVec 64) : (negOp.eval x).toNat = (x.getLsbD 1).toNat := by
  have h : negOp.eval x = if x.getLsbD 1 then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [op_bit negOp x i hi _ (negOp_src i hi)]
    by_cases e : i = 0
    · subst e
      cases h1 : x.getLsbD 1 <;> simp_all
    · cases h1 : x.getLsbD 1 <;> simp_all
  rw [h]
  cases x.getLsbD 1 <;> rfl

/-! ## The rows of one coordinate -/

/-- The code is below 16, a negative `r_i` is nonzero, a negative `e_i` is nonzero. -/
def codeRow (xi : Nat) : SlabAndRow :=
  ⟨⟨0#64, [(xi, keep1), (xi, keep3)]⟩, ⟨BitVec.allOnes 64, [(xi, .sll 1)]⟩, ⟨0#64, [(xi, keepHi)]⟩⟩

theorem codeRow_sound {v : Nat → BitVec 64} {xi : Nat} (h : (codeRow xi).Sat v) :
    (v xi).toNat < 16 ∧ ((v xi).getLsbD 1 = true → (v xi).getLsbD 0 = true) ∧
      ((v xi).getLsbD 3 = true → (v xi).getLsbD 2 = true) := by
  have h' : (((0#64 ^^^ keep1.eval (v xi)) ^^^ keep3.eval (v xi)) &&&
      (BitVec.allOnes 64 ^^^ (SlabShiftOp.sll 1).eval (v xi))) ^^^ (0#64 ^^^ keepHi.eval (v xi)) = 0#64 := h
  rw [eval_sll 1 _ (by decide)] at h'
  have e1 : (1 : UInt8).toNat = 1 := rfl
  rw [e1] at h'
  generalize v xi = x at h' ⊢
  have hb : ∀ i, i < 64 → ((((keep1.eval x).getLsbD i ^^ (keep3.eval x).getLsbD i) &&
      !(x <<< 1).getLsbD i) ^^ (keepHi.eval x).getLsbD i) = false := by
    intro i hi
    have t := congrArg (fun z => z.getLsbD i) h'
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.false_xor,
      allOnes_bit i hi, Bool.true_xor] using t
  have b1 : x.getLsbD 1 = true → x.getLsbD 0 = true := by
    have t := hb 1 (by decide)
    rw [keep_bit keep1 1 keep1_src x 1 (by decide), keep_bit keep3 3 keep3_src x 1 (by decide),
      keepHi_bit x 1 (by decide), BitVec.getLsbD_shiftLeft, show (1 : Nat) - 1 = 0 from rfl] at t
    revert t
    cases x.getLsbD 1 <;> cases x.getLsbD 0 <;> cases x.getLsbD 3 <;> decide
  have b3 : x.getLsbD 3 = true → x.getLsbD 2 = true := by
    have t := hb 3 (by decide)
    rw [keep_bit keep1 1 keep1_src x 3 (by decide), keep_bit keep3 3 keep3_src x 3 (by decide),
      keepHi_bit x 3 (by decide), BitVec.getLsbD_shiftLeft, show (3 : Nat) - 1 = 2 from rfl] at t
    revert t
    cases x.getLsbD 1 <;> cases x.getLsbD 2 <;> cases x.getLsbD 3 <;> decide
  have bhi : ∀ i, 4 ≤ i → i < 64 → x.getLsbD i = false := by
    intro i h4 hi
    have n1 : ¬ i = 1 := by omega
    have n3 : ¬ i = 3 := by omega
    have t := hb i hi
    rw [keep_bit keep1 1 keep1_src x i hi, keep_bit keep3 3 keep3_src x i hi, keepHi_bit x i hi,
      decide_eq_false n1, decide_eq_false n3, decide_eq_true h4] at t
    revert t
    cases x.getLsbD i <;> cases (x <<< 1).getLsbD i <;> cases x.getLsbD 1 <;> cases x.getLsbD 3 <;> decide
  have hlt := toNat_lt_of_bits x 4 bhi
  exact ⟨by omega, b1, b3⟩

/-- The carry byte is below 256. -/
def tbRow (tb : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.shift tb (.srl (UInt8.ofNat 8))) SlabLin.zero

theorem tbRow_sound {v : Nat → BitVec 64} {tb : Nat} (h : (tbRow tb).Sat v) : (v tb).toNat < 256 := by
  rw [tbRow, eqLin_sat_iff, eval_shift, eval_zero] at h
  have hu8 : (UInt8.ofNat 8).toNat = 8 := u8_toNat_ofNat 8 (by omega)
  rw [eval_srl _ _ (by omega), hu8] at h
  have h0 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] at h0
  have := (v tb).isLt
  omega

/-- `t = μ`, its complement or zero, by bits 0 and 1 of the code. -/
def maskRow (mu xi t : Nat) : SlabAndRow :=
  ⟨(SlabLin.word mu).xor (SlabLin.shift xi (spreadOp 1)), SlabLin.shift xi (spreadOp 0), SlabLin.word t⟩

theorem maskRow_sound {v : Nat → BitVec 64} {mu xi t : Nat} (h : (maskRow mu xi t).Sat v) :
    v t = if (v xi).getLsbD 0 then (if (v xi).getLsbD 1 then ~~~(v mu) else v mu) else 0#64 := by
  have h' : ((v mu ^^^ (spreadOp 1).eval (v xi)) &&& (spreadOp 0).eval (v xi)) ^^^ v t = 0#64 := by
    simpa only [maskRow, SlabAndRow.Sat, eval_xor, eval_word, eval_shift] using h
  have e := BitVec.xor_eq_zero_iff.1 h'
  rw [← e, spread_eval 1 (by decide), spread_eval 0 (by decide)]
  cases (v xi).getLsbD 0
  · show (v mu ^^^ _) &&& 0#64 = 0#64
    exact BitVec.and_zero
  · cases (v xi).getLsbD 1
    · show (v mu ^^^ 0#64) &&& BitVec.allOnes 64 = v mu
      rw [BitVec.xor_zero, BitVec.and_allOnes]
    · show (v mu ^^^ BitVec.allOnes 64) &&& BitVec.allOnes 64 = ~~~(v mu)
      rw [BitVec.and_allOnes, BitVec.xor_allOnes]

/-- The three masked words and the sign bit are `μ ⊙ r_i` as a number. -/
theorem mask_total (b0 b1 : Bool) (m0 m1 m2 t0 t1 t2 : BitVec 64) (hc : b1 = true → b0 = true)
    (h0 : t0 = if b0 then (if b1 then ~~~m0 else m0) else 0#64)
    (h1 : t1 = if b0 then (if b1 then ~~~m1 else m1) else 0#64)
    (h2 : t2 = if b0 then (if b1 then ~~~m2 else m2) else 0#64) :
    t0.toNat + 2 ^ 64 * t1.toNat + 2 ^ 128 * t2.toNat + b1.toNat =
      if b0 then (if b1 then 2 ^ 192 - (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat)
        else m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat) else 0 := by
  subst h0 h1 h2
  have := m0.isLt
  have := m1.isLt
  have := m2.isLt
  cases b0 <;> cases b1 <;> simp [BitVec.toNat_not] at hc ⊢ <;> omega

/-- `s = h + e` modulo `2^64`, with `e` read from the code: the one-row adder. -/
def w0Row (h xi s : Nat) : SlabAndRow :=
  ⟨(SlabLin.shift xi eOp1).xor (sl1 s), (sl1 h).xor (sl1 s),
    (((sl1 h).xor (SlabLin.shift xi eOp1)).xor (sl1 s)).xor
      (((SlabLin.word h).xor (SlabLin.shift xi eOp)).xor (SlabLin.word s))⟩

theorem w0Row_sound {v : Nat → BitVec 64} {h xi s : Nat} (hr : (w0Row h xi s).Sat v)
    (hc : (v xi).getLsbD 3 = true → (v xi).getLsbD 2 = true) : v s = v h + eWord (v xi) := by
  have h' : carryEq (v h) (eOp.eval (v xi)) (v s) := by
    unfold carryEq
    simpa only [w0Row, SlabAndRow.Sat, eval_xor, eval_word, eval_shift, eval_sl1, eOp1_eval] using hr
  rw [carryEq_sum h', eOp_eval _ hc]

/-- `l * x = lo + 2^64 hi` on four words. -/
def mulRow (l x lo hi : Nat) : SlabMul64Row :=
  ⟨SlabLin.word l, SlabLin.word x, SlabLin.word lo, SlabLin.word hi⟩

theorem mulRow_sound {v : Nat → BitVec 64} {l x lo hi : Nat} (h : (mulRow l x lo hi).Sat v) :
    (v l).toNat * (v x).toNat = (v lo).toNat + 2 ^ 64 * (v hi).toNat := by
  simpa only [mulRow, SlabMul64Row.Sat, eval_word] using h

/-! ## The carry-save chain -/

/-- The carry into each bit: the carry word shifted, and one more bit. -/
def kinLin (K : Nat) (u : SlabLin) : SlabLin := (sl1 K).xor u

/-- `k' = maj(S, kin, x)`. -/
def csaRow (S kin : SlabLin) (x k' : Nat) : SlabAndRow :=
  ⟨S.xor (SlabLin.word x), kin.xor (SlabLin.word x), (SlabLin.word x).xor (SlabLin.word k')⟩

def csaSum (S kin : SlabLin) (x : Nat) : SlabLin := (S.xor kin).xor (SlabLin.word x)

theorem csaRow_sound {v : Nat → BitVec 64} {S u : SlabLin} {K x k' : Nat} (hu : (u.eval v).toNat ≤ 1)
    (h : (csaRow S (kinLin K u) x k').Sat v) :
    ((csaSum S (kinLin K u) x).eval v).toNat + 2 * (v k').toNat + 2 ^ 64 * (v K >>> 63).toNat =
      (S.eval v).toNat + 2 * (v K).toNat + (v x).toNat + (u.eval v).toNat := by
  have h' : ((S.eval v ^^^ v x) &&& (((v K <<< 1) ^^^ u.eval v) ^^^ v x)) ^^^ (v x ^^^ v k') = 0#64 := by
    simpa only [csaRow, kinLin, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1] using h
  have := csa_step hu h'
  simpa only [csaSum, kinLin, eval_xor, eval_word, eval_sl1] using this

/-- An addend word, the bit that comes in with it, and the carry word the step defines. -/
abbrev CsaStep := Nat × SlabLin × Nat

def chainRows (S : SlabLin) (K : Nat) : List CsaStep → List SlabAndRow
  | [] => []
  | (x, u, k') :: rest => csaRow S (kinLin K u) x k' :: chainRows (csaSum S (kinLin K u) x) k' rest

def chainSum (S : SlabLin) (K : Nat) : List CsaStep → SlabLin
  | [] => S
  | (x, u, k') :: rest => chainSum (csaSum S (kinLin K u) x) k' rest

def chainLast (K : Nat) : List CsaStep → Nat
  | [] => K
  | (_, _, k') :: rest => chainLast k' rest

/-- What the chain takes in. -/
def chainIn (v : Nat → BitVec 64) : List CsaStep → Nat
  | [] => 0
  | (x, u, _) :: rest => (v x).toNat + (u.eval v).toNat + chainIn v rest

/-- The top bits the chain hands on. -/
def chainOut (v : Nat → BitVec 64) (K : Nat) : List CsaStep → Nat
  | [] => 0
  | (_, _, k') :: rest => (v K >>> 63).toNat + chainOut v k' rest

theorem chain_sound (v : Nat → BitVec 64) : ∀ (steps : List CsaStep) (S : SlabLin) (K : Nat),
    (∀ r ∈ chainRows S K steps, r.Sat v) → (∀ st ∈ steps, (st.2.1.eval v).toNat ≤ 1) →
    ((chainSum S K steps).eval v).toNat + 2 * (v (chainLast K steps)).toNat + 2 ^ 64 * chainOut v K steps =
      (S.eval v).toNat + 2 * (v K).toNat + chainIn v steps
  | [], S, K, _, _ => by
    show (S.eval v).toNat + 2 * (v K).toNat + 2 ^ 64 * 0 = (S.eval v).toNat + 2 * (v K).toNat + 0
    omega
  | (x, u, k') :: rest, S, K, hr, hu => by
    have hr' : ∀ r ∈ csaRow S (kinLin K u) x k' :: chainRows (csaSum S (kinLin K u) x) k' rest, r.Sat v := hr
    have hu1 : (u.eval v).toNat ≤ 1 := hu (x, u, k') List.mem_cons_self
    have h1 := csaRow_sound hu1 (hr' _ List.mem_cons_self)
    have h2 := chain_sound v rest (csaSum S (kinLin K u) x) k'
      (fun r h => hr' r (List.mem_cons_of_mem _ h)) (fun st h => hu st (List.mem_cons_of_mem _ h))
    show ((chainSum (csaSum S (kinLin K u) x) k' rest).eval v).toNat +
        2 * (v (chainLast k' rest)).toNat + 2 ^ 64 * ((v K >>> 63).toNat + chainOut v k' rest) =
      (S.eval v).toNat + 2 * (v K).toNat + ((v x).toNat + (u.eval v).toNat + chainIn v rest)
    omega

/-! ## The template of a coordinate

Codes: `0` the code word, `1` the carry byte, `2 .. 4` the words of `μ_i`, `5 + q` word `q` of the
coordinate's window (`win`). -/

/-- Limb 0 takes the low word of `λ₀ w0` with the sign bit of `r_i`, then the low masked word. -/
def limb0 : List CsaStep := [(12, SlabLin.shift 0 negOp, 23), (20, SlabLin.zero, 30)]
/-- Limb 1 takes four words; the two top bits of limb 0 come in with the first two. -/
def limb1 : List CsaStep :=
  [(13, sr63 5, 24), (14, sr63 23, 25), (16, SlabLin.zero, 26), (21, SlabLin.zero, 31)]
/-- Limb 2 takes four words and the four top bits of limb 1; its own top bits are dropped. -/
def limb2 : List CsaStep :=
  [(15, sr63 6, 27), (17, sr63 24, 28), (18, sr63 25, 29), (22, sr63 26, 32)]

def coordRows : List SlabAndRow :=
  [codeRow 0, tbRow 1, maskRow 2 0 20, maskRow 3 0 21, maskRow 4 0 22] ++
    (chainRows (SlabLin.word 8) 5 limb0 ++ (chainRows (SlabLin.word 9) 6 limb1 ++
      (chainRows (SlabLin.word 10) 7 limb2 ++
        [SlabAndRow.eqLin (SlabLin.word 33) (chainSum (SlabLin.word 8) 5 limb0),
         SlabAndRow.eqLin (SlabLin.word 34) (chainSum (SlabLin.word 9) 6 limb1),
         SlabAndRow.eqLin (SlabLin.word 35) (chainSum (SlabLin.word 10) 7 limb2)])))

/-- The number a carry-save state holds: carry words at `k0 k1 k2`, sums at `s0 s1 s2`. -/
def valAt (v : Nat → BitVec 64) (k0 k1 k2 s0 s1 s2 : Nat) : Nat :=
  (v s0).toNat + 2 * (v k0).toNat + 2 ^ 64 * ((v s1).toNat + 2 * (v k1).toNat) +
    2 ^ 128 * ((v s2).toNat + 2 * (v k2).toNat)

theorem bit_zero (v : Nat → BitVec 64) : (SlabLin.zero.eval v).toNat ≤ 1 := by
  rw [eval_zero]; decide

theorem bit_sr63 (v : Nat → BitVec 64) (K : Nat) : ((sr63 K).eval v).toNat ≤ 1 := by
  rw [eval_sr63]; exact shr63_le _

theorem bit_neg (v : Nat → BitVec 64) (xi : Nat) : ((SlabLin.shift xi negOp).eval v).toNat ≤ 1 := by
  rw [eval_shift, negOp_toNat]
  cases (v xi).getLsbD 1 <;> decide

/-- **One coordinate.** With the four products of the coordinate given, the template's rows check
the code and the byte and move the carry-save state by the coordinate's term, modulo `2^192`. -/
theorem coord_sound {v : Nat → BitVec 64} (hrows : ∀ r ∈ coordRows, r.Sat v) {l0 l1 : Nat}
    (m1 : l0 * (v 11).toNat = (v 12).toNat + 2 ^ 64 * (v 13).toNat)
    (m2 : l1 * (v 11).toNat = (v 14).toNat + 2 ^ 64 * (v 15).toNat)
    (m3 : l0 * (v 1).toNat = (v 16).toNat + 2 ^ 64 * (v 17).toNat)
    (m4 : l1 * (v 1).toNat = (v 18).toNat + 2 ^ 64 * (v 19).toNat) :
    ((v 0).toNat < 16 ∧ ((v 0).getLsbD 1 = true → (v 0).getLsbD 0 = true) ∧
      ((v 0).getLsbD 3 = true → (v 0).getLsbD 2 = true) ∧ (v 1).toNat < 256) ∧
    valAt v 30 31 32 33 34 35 % 2 ^ 192 =
      (valAt v 5 6 7 8 9 10 + ((l0 + 2 ^ 64 * l1) * ((v 11).toNat + 2 ^ 64 * (v 1).toNat) +
        (if (v 0).getLsbD 0 then
          (if (v 0).getLsbD 1 then 2 ^ 192 - ((v 2).toNat + 2 ^ 64 * (v 3).toNat + 2 ^ 128 * (v 4).toNat)
            else (v 2).toNat + 2 ^ 64 * (v 3).toNat + 2 ^ 128 * (v 4).toNat) else 0))) % 2 ^ 192 := by
  have hA : ∀ r ∈ [codeRow 0, tbRow 1, maskRow 2 0 20, maskRow 3 0 21, maskRow 4 0 22], r.Sat v :=
    fun r hr => hrows r (List.mem_append_left _ hr)
  have hC0 : ∀ r ∈ chainRows (SlabLin.word 8) 5 limb0, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_left _ hr))
  have hC1 : ∀ r ∈ chainRows (SlabLin.word 9) 6 limb1, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
  have hC2 : ∀ r ∈ chainRows (SlabLin.word 10) 7 limb2, r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hr))))
  have hS : ∀ r ∈ [SlabAndRow.eqLin (SlabLin.word 33) (chainSum (SlabLin.word 8) 5 limb0),
      SlabAndRow.eqLin (SlabLin.word 34) (chainSum (SlabLin.word 9) 6 limb1),
      SlabAndRow.eqLin (SlabLin.word 35) (chainSum (SlabLin.word 10) 7 limb2)], r.Sat v :=
    fun r hr => hrows r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hr))))
  obtain ⟨hlt, hneg, hene⟩ := codeRow_sound (hA _ List.mem_cons_self)
  have htb := tbRow_sound (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have t0 := maskRow_sound (hA (maskRow 2 0 20) (by simp))
  have t1 := maskRow_sound (hA (maskRow 3 0 21) (by simp))
  have t2 := maskRow_sound (hA (maskRow 4 0 22) (by simp))
  have hT := mask_total _ _ _ _ _ _ _ _ hneg t0 t1 t2
  have u0 : ∀ st ∈ limb0, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [limb0, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact bit_neg v 0
    · exact bit_zero v
  have u1 : ∀ st ∈ limb1, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [limb1, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl
    · exact bit_sr63 v 5
    · exact bit_sr63 v 23
    · exact bit_zero v
    · exact bit_zero v
  have u2 : ∀ st ∈ limb2, (st.2.1.eval v).toNat ≤ 1 := by
    intro st hst
    simp only [limb2, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl
    · exact bit_sr63 v 6
    · exact bit_sr63 v 24
    · exact bit_sr63 v 25
    · exact bit_sr63 v 26
  have e0 := chain_sound v limb0 (SlabLin.word 8) 5 hC0 u0
  have e1 := chain_sound v limb1 (SlabLin.word 9) 6 hC1 u1
  have e2 := chain_sound v limb2 (SlabLin.word 10) 7 hC2 u2
  have s33 : v 33 = (chainSum (SlabLin.word 8) 5 limb0).eval v := by
    have := (eqLin_sat_iff v _ _).1 (hS _ List.mem_cons_self)
    rwa [eval_word] at this
  have s34 : v 34 = (chainSum (SlabLin.word 9) 6 limb1).eval v := by
    have := (eqLin_sat_iff v _ _).1 (hS _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [eval_word] at this
  have s35 : v 35 = (chainSum (SlabLin.word 10) 7 limb2).eval v := by
    have := (eqLin_sat_iff v _ _).1
      (hS _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rwa [eval_word] at this
  rw [← s33] at e0
  rw [← s34] at e1
  rw [← s35] at e2
  simp only [limb0, chainIn, chainOut, chainLast, eval_word, eval_zero, eval_shift,
    BitVec.toNat_zero, negOp_toNat] at e0
  simp only [limb1, chainIn, chainOut, chainLast, eval_word, eval_zero, eval_sr63,
    BitVec.toNat_zero] at e1
  simp only [limb2, chainIn, chainOut, chainLast, eval_word, eval_sr63] at e2
  have hP := mul_expand (2 ^ 64) l0 l1 (v 11).toNat (v 1).toNat
  rw [m1, m2, m3, m4] at hP
  refine ⟨⟨hlt, hneg, hene, htb⟩, ?_⟩
  have key : valAt v 30 31 32 33 34 35 + 2 ^ 192 * ((v 7 >>> 63).toNat + (v 27 >>> 63).toNat +
      (v 28 >>> 63).toNat + (v 29 >>> 63).toNat + (v 19).toNat) =
      valAt v 5 6 7 8 9 10 + ((l0 + 2 ^ 64 * l1) * ((v 11).toNat + 2 ^ 64 * (v 1).toNat) +
        (if (v 0).getLsbD 0 then
          (if (v 0).getLsbD 1 then 2 ^ 192 - ((v 2).toNat + 2 ^ 64 * (v 3).toNat + 2 ^ 128 * (v 4).toNat)
            else (v 2).toNat + 2 ^ 64 * (v 3).toNat + 2 ^ 128 * (v 4).toNat) else 0)) := by
    unfold valAt
    omega
  rw [← key, Nat.add_mul_mod_self_left]

/-! ## The blocks -/

theorem view_of_map (b : UniformRowBlock) (N : Nat) (f : Nat → BlockRef)
    (hrefs : b.refs = (List.range N).map f) (r : Nat) (w : Nat → BitVec 64) (c : Nat) (hc : c < N) :
    b.view r w c = (f c).value b.idxBase r w := by
  unfold UniformRowBlock.view
  rw [hrefs, List.getElem?_map, List.getElem?_range hc]
  rfl

def mainRef (n c : Nat) : BlockRef :=
  if c = 0 then .affine (xiAt n 0) 1 else if c = 1 then .affine (tbAt n 0) 1
  else if c < 5 then .affine (muAt n 0 (c - 2)) 3 else .affine (lcBase n + (c - 5)) 25

/-- One instance per coordinate. -/
def mainBlock (n : Nat) : UniformRowBlock where
  count := n
  idxBase := 0
  refs := (List.range 36).map (mainRef n)
  templateAndRows := coordRows

/-- The four products of coordinate `i`. -/
def coordMuls (n i : Nat) : List SlabMul64Row :=
  [mulRow (lamAt i 0) (win n i 6) (win n i 7) (win n i 8),
   mulRow (lamAt i 1) (win n i 6) (win n i 9) (win n i 10),
   mulRow (lamAt i 0) (tbAt n i) (win n i 11) (win n i 12),
   mulRow (lamAt i 1) (tbAt n i) (win n i 13) (win n i 14)]

def mulRowsOf (n : Nat) : List SlabMul64Row := (List.range n).flatMap (coordMuls n)

/-- The request's term of one coordinate: `λ (w0 + 2^64 T') + μ ⊙ r`, with `w0 = h + e`. -/
def term (lam mu : Nat) (h xi tb : BitVec 64) : Nat :=
  lam * ((h + eWord xi).toNat + 2 ^ 64 * tb.toNat) +
    (if xi.getLsbD 0 then (if xi.getLsbD 1 then 2 ^ 192 - mu else mu) else 0)

/-- **Coordinate `i` in the circuit's words.** -/
theorem main_step (n i : Nat) (hi : i < n) (w : Nat → BitVec 64) (hmain : (mainBlock n).Sat [] w)
    (hmul : ∀ r ∈ coordMuls n i, r.Sat w) (h : BitVec 64) :
    ((w (xiAt n i)).toNat < 16 ∧ ((w (xiAt n i)).getLsbD 1 = true → (w (xiAt n i)).getLsbD 0 = true) ∧
      ((w (xiAt n i)).getLsbD 3 = true → (w (xiAt n i)).getLsbD 2 = true) ∧ (w (tbAt n i)).toNat < 256) ∧
    (w (win n i 6) = h + eWord (w (xiAt n i)) →
      valAt w (win n i 25) (win n i 26) (win n i 27) (win n i 28) (win n i 29) (win n i 30) % 2 ^ 192 =
        (valAt w (win n i 0) (win n i 1) (win n i 2) (win n i 3) (win n i 4) (win n i 5) +
          term ((w (lamAt i 0)).toNat + 2 ^ 64 * (w (lamAt i 1)).toNat)
            ((w (muAt n i 0)).toNat + 2 ^ 64 * (w (muAt n i 1)).toNat + 2 ^ 128 * (w (muAt n i 2)).toNat)
            h (w (xiAt n i)) (w (tbAt n i))) % 2 ^ 192) := by
  have hvm : ∀ c, c < 36 → (mainBlock n).view i w c = (mainRef n c).value 0 i w :=
    fun c hc => view_of_map (mainBlock n) 36 (mainRef n) rfl i w c hc
  generalize hv : (mainBlock n).view i w = v at hvm
  have hrows : ∀ r ∈ coordRows, r.Sat v := by
    rw [← hv]; exact (hmain i hi).1
  have x0 : v 0 = w (xiAt n i) := by
    rw [hvm 0 (by decide)]
    show w (xiAt n 0 + i * 1) = _
    congr 1; unfold xiAt; omega
  have x1 : v 1 = w (tbAt n i) := by
    rw [hvm 1 (by decide)]
    show w (tbAt n 0 + i * 1) = _
    congr 1; unfold tbAt; omega
  have x2 : v 2 = w (muAt n i 0) := by
    rw [hvm 2 (by decide)]
    show w (muAt n 0 0 + i * 3) = _
    congr 1; unfold muAt; omega
  have x3 : v 3 = w (muAt n i 1) := by
    rw [hvm 3 (by decide)]
    show w (muAt n 0 1 + i * 3) = _
    congr 1; unfold muAt; omega
  have x4 : v 4 = w (muAt n i 2) := by
    rw [hvm 4 (by decide)]
    show w (muAt n 0 2 + i * 3) = _
    congr 1; unfold muAt; omega
  have hq : ∀ q, q < 31 → v (5 + q) = w (win n i q) := by
    intro q hq
    rw [hvm (5 + q) (by omega)]
    unfold mainRef
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    show w (lcBase n + (5 + q - 5) + i * 25) = _
    congr 1; unfold win; omega
  have q0 : v 5 = w (win n i 0) := hq 0 (by decide)
  have q1 : v 6 = w (win n i 1) := hq 1 (by decide)
  have q2 : v 7 = w (win n i 2) := hq 2 (by decide)
  have q3 : v 8 = w (win n i 3) := hq 3 (by decide)
  have q4 : v 9 = w (win n i 4) := hq 4 (by decide)
  have q5 : v 10 = w (win n i 5) := hq 5 (by decide)
  have q6 : v 11 = w (win n i 6) := hq 6 (by decide)
  have q7 : v 12 = w (win n i 7) := hq 7 (by decide)
  have q8 : v 13 = w (win n i 8) := hq 8 (by decide)
  have q9 : v 14 = w (win n i 9) := hq 9 (by decide)
  have q10 : v 15 = w (win n i 10) := hq 10 (by decide)
  have q11 : v 16 = w (win n i 11) := hq 11 (by decide)
  have q12 : v 17 = w (win n i 12) := hq 12 (by decide)
  have q13 : v 18 = w (win n i 13) := hq 13 (by decide)
  have q14 : v 19 = w (win n i 14) := hq 14 (by decide)
  have q25 : v 30 = w (win n i 25) := hq 25 (by decide)
  have q26 : v 31 = w (win n i 26) := hq 26 (by decide)
  have q27 : v 32 = w (win n i 27) := hq 27 (by decide)
  have q28 : v 33 = w (win n i 28) := hq 28 (by decide)
  have q29 : v 34 = w (win n i 29) := hq 29 (by decide)
  have q30 : v 35 = w (win n i 30) := hq 30 (by decide)
  have m1 : (w (lamAt i 0)).toNat * (v 11).toNat = (v 12).toNat + 2 ^ 64 * (v 13).toNat := by
    rw [q6, q7, q8]; exact mulRow_sound (hmul _ List.mem_cons_self)
  have m2 : (w (lamAt i 1)).toNat * (v 11).toNat = (v 14).toNat + 2 ^ 64 * (v 15).toNat := by
    rw [q6, q9, q10]; exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have m3 : (w (lamAt i 0)).toNat * (v 1).toNat = (v 16).toNat + 2 ^ 64 * (v 17).toNat := by
    rw [x1, q11, q12]
    exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have m4 : (w (lamAt i 1)).toNat * (v 1).toNat = (v 18).toNat + 2 ^ 64 * (v 19).toNat := by
    rw [x1, q13, q14]
    exact mulRow_sound (hmul _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have C := coord_sound hrows m1 m2 m3 m4
  simp only [valAt] at C
  rw [q25, q26, q27, q28, q29, q30, q0, q1, q2, q3, q4, q5, x0, x1, x2, x3, x4, q6] at C
  refine ⟨C.1, fun he => ?_⟩
  have C2 := C.2
  rw [he] at C2
  simp only [valAt, term]
  exact C2

/-- The coordinates `i ≡ t (mod 17)`: `w0_i = H_i + e_i`. -/
def laneBlock (n t : Nat) : UniformRowBlock where
  count := (n + 16 - t) / 17
  idxBase := 0
  refs := [.affine (slot (bkBase n) 0 + 300 + t) 325, .affine (xiAt n t) 17, .affine (win n t 6) 425]
  templateAndRows := [w0Row 0 1 2]

theorem lane_step (n i : Nat) (hi : i < n) (w : Nat → BitVec 64)
    (hlane : (laneBlock n (i % 17)).Sat [] w)
    (hc : (w (xiAt n i)).getLsbD 3 = true → (w (xiAt n i)).getLsbD 2 = true) :
    w (win n i 6) = w (slot (bkBase n) (i / 17) + 300 + i % 17) + eWord (w (xiAt n i)) := by
  have hj : i / 17 < (laneBlock n (i % 17)).count := by
    show i / 17 < (n + 16 - i % 17) / 17
    omega
  have hrow := (hlane (i / 17) hj).1 (w0Row 0 1 2) (List.mem_singleton.2 rfl)
  generalize hv : (laneBlock n (i % 17)).view (i / 17) w = v at hrow
  have v0 : v 0 = w (slot (bkBase n) (i / 17) + 300 + i % 17) := by
    rw [← hv]
    show w (slot (bkBase n) 0 + 300 + i % 17 + i / 17 * 325) = _
    congr 1; unfold slot; omega
  have v1 : v 1 = w (xiAt n i) := by
    rw [← hv]
    show w (xiAt n (i % 17) + i / 17 * 17) = _
    congr 1; unfold xiAt; omega
  have v2 : v 2 = w (win n i 6) := by
    rw [← hv]
    show w (win n (i % 17) 6 + i / 17 * 425) = _
    congr 1; unfold win; omega
  have := w0Row_sound hrow (by rw [v1]; exact hc)
  rw [v0, v1, v2] at this
  exact this

/-- The tag of `H`. -/
def hTag : List UInt8 := "DRGTOPRF/H/v4".toUTF8.toList

def hAbsRef (n c : Nat) : BlockRef :=
  if c < 25 then .affine (bkBase n + c) 325 else if c = 25 then .index
  else .affine (seedAt n (c - 26)) 0

/-- Slot `j` of `H` starts from the padded block of the tag, `j` and the seed. -/
def hAbsBlock (n : Nat) : UniformRowBlock where
  count := nH n
  idxBase := 0
  refs := (List.range 30).map (hAbsRef n)
  templateAndRows := (List.range 25).map (absorbRow 0 hTag [25, 26, 27, 28, 29] 0x1F)

/-- Lane `i % 17` of block `i / 17`: `TurboSHAKE256("DRGTOPRF/H/v4" ‖ le64(i / 17) ‖ le(seed))`, one block. -/
def hashLane (seed : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  turboShakeOut (hTag ++ le8 (BitVec.ofNat 64 (i / 17)) ++ seed.flatMap le8) 0x1F (i % 17)

theorem hAbs_step (n j : Nat) (hj : j < nH n) (w : Nat → BitVec 64) (habs : (hAbsBlock n).Sat [] w)
    (l : Nat) (hl : l < 25) :
    w (slot (bkBase n) j + l) = limbOfBytes (padBlockByte (hTag ++ le8 (BitVec.ofNat 64 j) ++
      [w (seedAt n 0), w (seedAt n 1), w (seedAt n 2), w (seedAt n 3)].flatMap le8) 0x1F) l := by
  have hvm : ∀ c, c < 30 → (hAbsBlock n).view j w c = (hAbsRef n c).value 0 j w :=
    fun c hc => view_of_map (hAbsBlock n) 30 (hAbsRef n) rfl j w c hc
  have hrows : ∀ r ∈ (List.range 25).map (absorbRow 0 hTag [25, 26, 27, 28, 29] 0x1F),
      r.Sat ((hAbsBlock n).view j w) := (habs j hj).1
  generalize hv : (hAbsBlock n).view j w = v at hvm hrows
  have e25 : v 25 = BitVec.ofNat 64 j := by
    rw [hvm 25 (by decide)]
    show BitVec.ofNat 64 (0 + j) = _
    rw [Nat.zero_add]
  have e26 : v 26 = w (seedAt n 0) := by
    rw [hvm 26 (by decide)]
    show w (seedAt n 0 + j * 0) = _
    rw [Nat.mul_zero, Nat.add_zero]
  have e27 : v 27 = w (seedAt n 1) := by
    rw [hvm 27 (by decide)]
    show w (seedAt n 1 + j * 0) = _
    rw [Nat.mul_zero, Nat.add_zero]
  have e28 : v 28 = w (seedAt n 2) := by
    rw [hvm 28 (by decide)]
    show w (seedAt n 2 + j * 0) = _
    rw [Nat.mul_zero, Nat.add_zero]
  have e29 : v 29 = w (seedAt n 3) := by
    rw [hvm 29 (by decide)]
    show w (seedAt n 3 + j * 0) = _
    rw [Nat.mul_zero, Nat.add_zero]
  have el : v l = w (slot (bkBase n) j + l) := by
    rw [hvm l (by omega)]
    unfold hAbsRef
    rw [ite_eq_left hl]
    show w (bkBase n + l + j * 325) = _
    congr 1; unfold slot; omega
  have hmsg : [25, 26, 27, 28, 29].map v = BitVec.ofNat 64 j ::
      [w (seedAt n 0), w (seedAt n 1), w (seedAt n 2), w (seedAt n 3)] := by
    show [v 25, v 26, v 27, v 28, v 29] = _
    rw [e25, e26, e27, e28, e29]
  have hrow := (absorbRow_sat_iff v 0 hTag [25, 26, 27, 28, 29] 0x1F l).1
    (hrows _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))
  rw [hmsg, List.flatMap_cons, ← List.append_assoc, Nat.zero_add, el] at hrow
  exact hrow

/-! ## The commitment -/

/-- `"DRGTOPRF"` and `"/CMT/v4\0"` as little-endian words: the 16 bytes before the data. -/
def cmtTag0 : BitVec 64 := 0x4652504F54475244#64
def cmtTag1 : BitVec 64 := 0x0034762F544D432F#64

/-- Sixteen codes to a word. -/
def xpWord (xi : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  (List.range 16).foldl (fun acc t => acc ^^^ (xi (16 * k + t) <<< (4 * t))) 0#64

/-- Eight carry bytes to a word. -/
def tpWord (tb : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  (List.range 8).foldl (fun acc t => acc ^^^ (tb (8 * k + t) <<< (8 * t))) 0#64

/-- The constant part of limb `L` of the message: the tag. -/
def cmtTagLimb (L : Nat) : BitVec 64 := if L = 0 then cmtTag0 else if L = 1 then cmtTag1 else 0#64

/-- The padding of `TurboSHAKE256`: the domain byte `0x1F` after the message, `0x80` in the last
byte of the last block. -/
def cmtPad (n L : Nat) : BitVec 64 :=
  (if L = cmtLen n then 0x1F#64 else 0#64) ^^^
    (if L = 17 * nC n - 1 then 0x8000000000000000#64 else 0#64)

/-- Limb `L` of the padded message: the tag, the seed, the packed codes, the packed bytes. -/
def cmtLimb (n : Nat) (seed : List (BitVec 64)) (xi tb : Nat → BitVec 64) (L : Nat) : BitVec 64 :=
  (cmtTagLimb L ^^^
    (if 2 ≤ L ∧ L < 6 then seed.getD (L - 2) 0#64
     else if 6 ≤ L ∧ L < cmtLen n then
       (if L - 6 < n / 16 then xpWord xi (L - 6) else tpWord tb (L - 6 - n / 16))
     else 0#64)) ^^^ cmtPad n L

/-- The state of a sponge of rate 17 limbs after `m` blocks of `msg`. -/
def sponge (msg : Nat → BitVec 64) : Nat → Nat → BitVec 64
  | 0 => fun _ => 0#64
  | m + 1 => keccakP12 fun j => sponge msg m j ^^^ (if j < 17 then msg (17 * m + j) else 0#64)

/-- The commitment: the first four limbs of `TurboSHAKE256` of the tag, the seed, the packed codes
and the packed carry bytes. -/
def commitN (n : Nat) (seed : List (BitVec 64)) (xi tb : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 4).map (sponge (cmtLimb n seed xi tb) (nC n))

def xpRow (n k : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (pkBase n + k))
    ⟨0#64, (List.range 16).map fun t => (xiAt n (16 * k + t), shlOp (4 * t))⟩

def tpRow (n k : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (pkBase n + n / 16 + k))
    ⟨0#64, (List.range 8).map fun t => (tbAt n (8 * k + t), shlOp (8 * t))⟩

theorem xpRow_sound {w : Nat → BitVec 64} {n k : Nat} (h : (xpRow n k).Sat w) :
    w (pkBase n + k) = xpWord (fun i => w (xiAt n i)) k := by
  rw [xpRow, eqLin_sat_iff, eval_word] at h
  rw [h]
  show List.foldl (fun acc (t : Nat × SlabShiftOp) => acc ^^^ t.2.eval (w t.1)) 0#64
    ((List.range 16).map fun t => (xiAt n (16 * k + t), shlOp (4 * t))) = _
  rw [List.foldl_map]
  unfold xpWord
  refine foldl_range_congr _ _ 16 (fun a t ht => ?_) _
  show a ^^^ (shlOp (4 * t)).eval (w (xiAt n (16 * k + t))) = a ^^^ (w (xiAt n (16 * k + t)) <<< (4 * t))
  rw [shlOp_eval _ (by omega)]

theorem tpRow_sound {w : Nat → BitVec 64} {n k : Nat} (h : (tpRow n k).Sat w) :
    w (pkBase n + n / 16 + k) = tpWord (fun i => w (tbAt n i)) k := by
  rw [tpRow, eqLin_sat_iff, eval_word] at h
  rw [h]
  show List.foldl (fun acc (t : Nat × SlabShiftOp) => acc ^^^ t.2.eval (w t.1)) 0#64
    ((List.range 8).map fun t => (tbAt n (8 * k + t), shlOp (8 * t))) = _
  rw [List.foldl_map]
  unfold tpWord
  refine foldl_range_congr _ _ 8 (fun a t ht => ?_) _
  show a ^^^ (shlOp (8 * t)).eval (w (tbAt n (8 * k + t))) = a ^^^ (w (tbAt n (8 * k + t)) <<< (8 * t))
  rw [shlOp_eval _ (by omega)]

/-- The word of the message at limb `L`, if it has one: a seed word or a packed word. -/
def cmtSrc (n L : Nat) : List (Nat × SlabShiftOp) :=
  if 2 ≤ L ∧ L < 6 then [(seedAt n (L - 2), .id)]
  else if 6 ≤ L ∧ L < cmtLen n then [(pkBase n + (L - 6), .id)] else []

/-- The state before block `m`, if there is one. -/
def cmtPrev (n m j : Nat) : List (Nat × SlabShiftOp) :=
  if m = 0 then [] else [(cSlot n (m - 1) + 300 + j, .id)]

/-- Limb `j` of the state that block `m` of the sponge permutes. -/
def cmtRow (n m j : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word (cSlot n m + j))
    ⟨if j < 17 then cmtTagLimb (17 * m + j) ^^^ cmtPad n (17 * m + j) else 0#64,
      cmtPrev n m j ++ (if j < 17 then cmtSrc n (17 * m + j) else [])⟩

theorem cmtRow_sound {w : Nat → BitVec 64} {n m j : Nat} (h : (cmtRow n m j).Sat w) :
    w (cSlot n m + j) = (if j < 17 then cmtTagLimb (17 * m + j) ^^^ cmtPad n (17 * m + j) else 0#64) ^^^
      (termsXor w (cmtPrev n m j) ^^^ termsXor w (if j < 17 then cmtSrc n (17 * m + j) else [])) := by
  rw [cmtRow, eqLin_sat_iff, eval_word, eval_eq] at h
  rw [h, termsXor_append]

theorem cmtPrev_eval (w : Nat → BitVec 64) (n m j : Nat) :
    termsXor w (cmtPrev n m j) = if m = 0 then 0#64 else w (cSlot n (m - 1) + 300 + j) := by
  unfold cmtPrev
  by_cases hm : m = 0
  · rw [ite_eq_left hm, ite_eq_left hm]; rfl
  · rw [ite_eq_right hm, ite_eq_right hm, termsXor_cons, termsXor_nil, eval_id, BitVec.xor_zero]

theorem cmtSrc_eval (w : Nat → BitVec 64) (n L : Nat) :
    termsXor w (cmtSrc n L) = if 2 ≤ L ∧ L < 6 then w (seedAt n (L - 2))
      else if 6 ≤ L ∧ L < cmtLen n then w (pkBase n + (L - 6)) else 0#64 := by
  unfold cmtSrc
  by_cases h1 : 2 ≤ L ∧ L < 6
  · rw [ite_eq_left h1, ite_eq_left h1, termsXor_cons, termsXor_nil, eval_id, BitVec.xor_zero]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 6 ≤ L ∧ L < cmtLen n
    · rw [ite_eq_left h2, ite_eq_left h2, termsXor_cons, termsXor_nil, eval_id, BitVec.xor_zero]
    · rw [ite_eq_right h2, ite_eq_right h2]; rfl

/-! ## The flat rows and the circuit -/

def packRows (n : Nat) : List SlabAndRow :=
  (List.range (n / 16)).map (xpRow n) ++ (List.range (n / 8)).map (tpRow n)

def cmtRows (n : Nat) : List SlabAndRow :=
  (List.range (nC n)).flatMap fun m => (List.range 25).map (cmtRow n m)

/-- The carry-save state before coordinate 0 is zero. -/
def zeroRows (n : Nat) : List SlabAndRow :=
  (List.range 6).map fun q => SlabAndRow.eqLin (SlabLin.word (win n 0 q)) SlabLin.zero

/-- Limb `k` of the sums and of twice the carry words, and the carry into the limb. -/
def finA (n k : Nat) : SlabLin := SlabLin.word (win n n (3 + k))
def finB (n k : Nat) : SlabLin :=
  if k = 0 then sl1 (win n n 0) else (sl1 (win n n k)).xor (sr63 (win n n (k - 1)))
def finCin (n k : Nat) : SlabLin := if k = 0 then SlabLin.zero else sr63 (finBase n + (k - 1))

/-- The final state's number is `RHO` modulo `2^192`: three carry rows and three sums. -/
def finRows (n : Nat) : List SlabAndRow :=
  (List.range 3).map (fun k => carryRow (finA n k) (finB n k) (finCin n k) (finBase n + k)) ++
    (List.range 3).map (fun k => SlabAndRow.eqLin (SlabLin.word (4 + k))
      (((finA n k).xor (finB n k)).xor ((sl1 (finBase n + k)).xor (finCin n k))))

/-- The sponge's output is the public commitment. -/
def cEqRows (n : Nat) : List SlabAndRow :=
  (List.range 4).map fun k =>
    SlabAndRow.eqLin (SlabLin.word k) (SlabLin.word (cSlot n (nC n - 1) + 300 + k))

def flatRows (n : Nat) : List SlabAndRow :=
  packRows n ++ (cmtRows n ++ (zeroRows n ++ (finRows n ++ cEqRows n)))

def blocks (n : Nat) : List UniformRowBlock :=
  bankBlock (bkBase n) (nSlots n) :: hAbsBlock n :: mainBlock n :: (List.range 17).map (laneBlock n)

/-- The request circuit in dimension `n`. -/
def circuit (n : Nat) : SlabCircuit where
  numWords := numW n
  pubIoWords := List.range (pubN n)
  andRows := flatRows n
  mulRows := mulRowsOf n
  blocks := blocks n

/-! ## The statement -/

/-- `λ_i`, `μ_i` and `ρ` as numbers, from the public words. -/
def lamOf (pub : List (BitVec 64)) (i : Nat) : Nat :=
  (pub.getD (lamAt i 0) 0#64).toNat + 2 ^ 64 * (pub.getD (lamAt i 1) 0#64).toNat

def muOfN (n : Nat) (pub : List (BitVec 64)) (i : Nat) : Nat :=
  (pub.getD (muAt n i 0) 0#64).toNat + 2 ^ 64 * (pub.getD (muAt n i 1) 0#64).toNat +
    2 ^ 128 * (pub.getD (muAt n i 2) 0#64).toNat

def rhoOf (pub : List (BitVec 64)) : Nat :=
  (pub.getD 4 0#64).toNat + 2 ^ 64 * (pub.getD 5 0#64).toNat + 2 ^ 128 * (pub.getD 6 0#64).toNat

/-- The sum of the first `m` coordinates' terms. -/
def termSum (n : Nat) (pub seed : List (BitVec 64)) (xi tb : Nat → BitVec 64) (m : Nat) : Nat :=
  (List.range m).foldl (fun acc i =>
    acc + term (lamOf pub i) (muOfN n pub i) (hashLane seed i) (xi i) (tb i)) 0

theorem termSum_succ (n : Nat) (pub seed : List (BitVec 64)) (xi tb : Nat → BitVec 64) (m : Nat) :
    termSum n pub seed xi tb (m + 1) = termSum n pub seed xi tb m +
      term (lamOf pub m) (muOfN n pub m) (hashLane seed m) (xi m) (tb m) := by
  unfold termSum
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The seed, the codes and the carry bytes a witness holds. -/
def seedOf (n : Nat) (w : Nat → BitVec 64) : List (BitVec 64) :=
  [w (seedAt n 0), w (seedAt n 1), w (seedAt n 2), w (seedAt n 3)]
def xiOf (n : Nat) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 := w (xiAt n i)
def tbOf (n : Nat) (w : Nat → BitVec 64) (i : Nat) : BitVec 64 := w (tbAt n i)

/-- The addition of the sums and twice the carry words, limb by limb, is their number modulo `2^192`. -/
theorem resolve_nat (s0 s1 s2 k0 k1 k2 r0 r1 r2 q0 q1 : Nat) (hs0 : s0 < 2 ^ 64) (hs1 : s1 < 2 ^ 64)
    (_hs2 : s2 < 2 ^ 64) (hk0 : k0 < 2 ^ 64) (_hk1 : k1 < 2 ^ 64) (_hk2 : k2 < 2 ^ 64)
    (hq0 : q0 = if 2 ^ 64 ≤ s0 + 2 * k0 % 2 ^ 64 + 0 then 1 else 0)
    (hr0 : r0 = (s0 + 2 * k0 % 2 ^ 64 + 0) % 2 ^ 64)
    (hq1 : q1 = if 2 ^ 64 ≤ s1 + (2 * k1 % 2 ^ 64 + k0 / 2 ^ 63) + q0 then 1 else 0)
    (hr1 : r1 = (s1 + (2 * k1 % 2 ^ 64 + k0 / 2 ^ 63) + q0) % 2 ^ 64)
    (hr2 : r2 = (s2 + (2 * k2 % 2 ^ 64 + k1 / 2 ^ 63) + q1) % 2 ^ 64) :
    (s0 + 2 * k0 + 2 ^ 64 * (s1 + 2 * k1) + 2 ^ 128 * (s2 + 2 * k2)) % 2 ^ 192 =
      r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 := by
  split at hq0 <;> split at hq1 <;> omega

theorem sponge_succ (msg : Nat → BitVec 64) (m j : Nat) :
    sponge msg (m + 1) j =
      keccakP12 (fun j => sponge msg m j ^^^ (if j < 17 then msg (17 * m + j) else 0#64)) j := by
  rw [sponge]

theorem keccakP12_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) (i : Nat) (hi : i < 25) :
    keccakP12 s i = keccakP12 t i :=
  keccakRounds_congr h 12 i hi

theorem hashLane_eq (seed : List (BitVec 64)) (i : Nat) :
    hashLane seed i = keccakP12 (limbOfBytes (padBlockByte (hTag ++ le8 (BitVec.ofNat 64 (i / 17)) ++
      seed.flatMap le8) 0x1F)) (i % 17) := rfl

/-- What the bank gives: the last state of every slot is the permutation of its first. -/
def SlotsOk (n : Nat) (w : Nat → BitVec 64) : Prop :=
  ∀ s, s < nSlots n → ∀ m, m < 25 →
    w (slot (bkBase n) s + 300 + m) = keccakP12 (fun l => w (slot (bkBase n) s + l)) m

/-- **The hash lanes.** Word `300 + i % 17` of slot `i / 17` is `H_i` of the witness's seed. -/
theorem hash_sound (n : Nat) {w : Nat → BitVec 64} (hslot : SlotsOk n w) (habs : (hAbsBlock n).Sat [] w)
    (i : Nat) (hi : i < n) : w (slot (bkBase n) (i / 17) + 300 + i % 17) = hashLane (seedOf n w) i := by
  have hj : i / 17 < nH n := by unfold nH; omega
  have hs : i / 17 < nSlots n := by unfold nSlots; omega
  have hm : i % 17 < 25 := by omega
  rw [hslot (i / 17) hs (i % 17) hm, hashLane_eq]
  exact keccakP12_congr (fun l hl => hAbs_step n (i / 17) hj w habs l hl) (i % 17) hm

/-- The message limb that row `cmtRow n m l` reads, from the witness. -/
theorem cmtSrc_limb (n : Nat) {w : Nat → BitVec 64}
    (hxp : ∀ k, k < n / 16 → w (pkBase n + k) = xpWord (xiOf n w) k)
    (htp : ∀ k, k < n / 8 → w (pkBase n + n / 16 + k) = tpWord (tbOf n w) k) (L : Nat) :
    (if 2 ≤ L ∧ L < 6 then w (seedAt n (L - 2))
      else if 6 ≤ L ∧ L < cmtLen n then w (pkBase n + (L - 6)) else 0#64) =
    (if 2 ≤ L ∧ L < 6 then (seedOf n w).getD (L - 2) 0#64
      else if 6 ≤ L ∧ L < cmtLen n then
        (if L - 6 < n / 16 then xpWord (xiOf n w) (L - 6) else tpWord (tbOf n w) (L - 6 - n / 16))
      else 0#64) := by
  by_cases h1 : 2 ≤ L ∧ L < 6
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hcases : L - 2 = 0 ∨ L - 2 = 1 ∨ L - 2 = 2 ∨ L - 2 = 3 := by omega
    rcases hcases with e | e | e | e <;> rw [e] <;> rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 6 ≤ L ∧ L < cmtLen n
    · rw [ite_eq_left h2, ite_eq_left h2]
      by_cases h3 : L - 6 < n / 16
      · rw [ite_eq_left h3, hxp _ h3]
      · rw [ite_eq_right h3]
        have e : pkBase n + (L - 6) = pkBase n + n / 16 + (L - 6 - n / 16) := by omega
        have hk : L - 6 - n / 16 < n / 8 := by unfold cmtLen at h2; omega
        rw [e, htp _ hk]
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- **The sponge.** After `m` blocks the last state of the commitment's slot `m - 1` is the
sponge's state over the witness's message. -/
theorem sponge_sound (n : Nat) {w : Nat → BitVec 64} (hslot : SlotsOk n w)
    (hpack : ∀ r ∈ packRows n, r.Sat w) (hcmt : ∀ r ∈ cmtRows n, r.Sat w) :
    ∀ m, m ≤ nC n → ∀ j, j < 25 →
      (if m = 0 then 0#64 else w (cSlot n (m - 1) + 300 + j)) =
        sponge (cmtLimb n (seedOf n w) (xiOf n w) (tbOf n w)) m j := by
  have hxp : ∀ k, k < n / 16 → w (pkBase n + k) = xpWord (xiOf n w) k := fun k hk =>
    xpRow_sound (hpack _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))
  have htp : ∀ k, k < n / 8 → w (pkBase n + n / 16 + k) = tpWord (tbOf n w) k := fun k hk =>
    tpRow_sound (hpack _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))
  intro m
  induction m with
  | zero => intro _ j _; rfl
  | succ m ih =>
    intro hm j hj
    have hs : nH n + m < nSlots n := by unfold nSlots; omega
    have hw : w (cSlot n m + 300 + j) = keccakP12 (fun l => w (cSlot n m + l)) j := hslot (nH n + m) hs j hj
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, hw, sponge_succ]
    refine keccakP12_congr (fun l hl => ?_) j hj
    show w (cSlot n m + l) = _
    have hrow := cmtRow_sound (hcmt _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩⟩))
    rw [cmtPrev_eval, ih (by omega) l hl] at hrow
    rw [hrow]
    by_cases h17 : l < 17
    · rw [ite_eq_left h17, ite_eq_left h17, ite_eq_left h17, cmtSrc_eval, cmtSrc_limb n hxp htp]
      unfold cmtLimb
      exact xor4 _ _ _ _
    · rw [ite_eq_right h17, ite_eq_right h17, ite_eq_right h17, termsXor_nil, BitVec.zero_xor,
        BitVec.xor_zero]

/-- **The commitment.** The first four public words are the commitment to the witness's seed,
codes and carry bytes. -/
theorem commit_sound (n : Nat) {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hio : pub = (List.range (pubN n)).map w) (hslot : SlotsOk n w)
    (hpack : ∀ r ∈ packRows n, r.Sat w) (hcmt : ∀ r ∈ cmtRows n, r.Sat w)
    (hceq : ∀ r ∈ cEqRows n, r.Sat w) :
    pub.take 4 = commitN n (seedOf n w) (xiOf n w) (tbOf n w) := by
  have hC : ∀ k, k < 4 → w k = sponge (cmtLimb n (seedOf n w) (xiOf n w) (tbOf n w)) (nC n) k := by
    intro k hk
    have hrow := (eqLin_sat_iff w _ _).1 (hceq _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
    rw [eval_word, eval_word] at hrow
    have h1 := sponge_sound n hslot hpack hcmt (nC n) (Nat.le_refl _) k (by omega)
    have hne : ¬ nC n = 0 := by unfold nC; omega
    rw [ite_eq_right hne] at h1
    rw [hrow, h1]
  have hmin : min 4 (pubN n) = 4 := by unfold pubN; omega
  rw [hio, ← List.map_take, List.take_range, hmin]
  unfold commitN
  exact List.map_congr_left fun k hk => hC k (List.mem_range.1 hk)

/-- **The final addition.** The three carry rows and three sums resolve the state after the last
coordinate into the public `ρ`. -/
theorem fin_sound (n : Nat) {w : Nat → BitVec 64} (hfin : ∀ r ∈ finRows n, r.Sat w) :
    valAt w (win n n 0) (win n n 1) (win n n 2) (win n n 3) (win n n 4) (win n n 5) % 2 ^ 192 =
      (w 4).toNat + 2 ^ 64 * (w 5).toNat + 2 ^ 128 * (w 6).toNat := by
  have hci : ∀ c i, 0 < i → ((sr63 c).eval w).getLsbD i = false := by
    intro c i hi
    rw [eval_sr63]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact shr63_bit_succ _ k
  have r0 : (carryRow (SlabLin.word (win n n 3)) (sl1 (win n n 0)) SlabLin.zero (finBase n)).Sat w :=
    hfin _ (List.mem_append_left _ (List.mem_map.2 ⟨0, by decide, rfl⟩))
  have r1 : (carryRow (SlabLin.word (win n n 4)) ((sl1 (win n n 1)).xor (sr63 (win n n 0)))
      (sr63 (finBase n)) (finBase n + 1)).Sat w :=
    hfin _ (List.mem_append_left _ (List.mem_map.2 ⟨1, by decide, rfl⟩))
  have r2 : (carryRow (SlabLin.word (win n n 5)) ((sl1 (win n n 2)).xor (sr63 (win n n 1)))
      (sr63 (finBase n + 1)) (finBase n + 2)).Sat w :=
    hfin _ (List.mem_append_left _ (List.mem_map.2 ⟨2, by decide, rfl⟩))
  have s0 : w 4 = (w (win n n 3) ^^^ (w (win n n 0) <<< 1)) ^^^ ((w (finBase n) <<< 1) ^^^ 0#64) := by
    have hrow := (eqLin_sat_iff w _ _).1 (hfin (SlabAndRow.eqLin (SlabLin.word 4)
      (((SlabLin.word (win n n 3)).xor (sl1 (win n n 0))).xor ((sl1 (finBase n)).xor SlabLin.zero)))
      (List.mem_append_right _ (List.mem_map.2 ⟨0, by decide, rfl⟩)))
    simpa only [eval_word, eval_xor, eval_sl1, eval_zero] using hrow
  have s1 : w 5 = (w (win n n 4) ^^^ ((w (win n n 1) <<< 1) ^^^ (w (win n n 0) >>> 63))) ^^^
      ((w (finBase n + 1) <<< 1) ^^^ (w (finBase n) >>> 63)) := by
    have hrow := (eqLin_sat_iff w _ _).1 (hfin (SlabAndRow.eqLin (SlabLin.word 5)
      (((SlabLin.word (win n n 4)).xor ((sl1 (win n n 1)).xor (sr63 (win n n 0)))).xor
        ((sl1 (finBase n + 1)).xor (sr63 (finBase n)))))
      (List.mem_append_right _ (List.mem_map.2 ⟨1, by decide, rfl⟩)))
    simpa only [eval_word, eval_xor, eval_sl1, eval_sr63] using hrow
  have s2 : w 6 = (w (win n n 5) ^^^ ((w (win n n 2) <<< 1) ^^^ (w (win n n 1) >>> 63))) ^^^
      ((w (finBase n + 2) <<< 1) ^^^ (w (finBase n + 1) >>> 63)) := by
    have hrow := (eqLin_sat_iff w _ _).1 (hfin (SlabAndRow.eqLin (SlabLin.word 6)
      (((SlabLin.word (win n n 5)).xor ((sl1 (win n n 2)).xor (sr63 (win n n 1)))).xor
        ((sl1 (finBase n + 2)).xor (sr63 (finBase n + 1)))))
      (List.mem_append_right _ (List.mem_map.2 ⟨2, by decide, rfl⟩)))
    simpa only [eval_word, eval_xor, eval_sl1, eval_sr63] using hrow
  have p0 := carryRow_spec (by rw [eval_zero]; exact zero_bits) r0
  have p1 := carryRow_spec (hci (finBase n)) r1
  have p2 := carryRow_spec (hci (finBase n + 1)) r2
  simp only [eval_word, eval_sl1, eval_zero, BitVec.getLsbD_zero, Bool.toNat_false, shl1_toNat] at p0
  simp only [eval_word, eval_xor, eval_sl1, eval_sr63, bit0_shr63, shl_xor_top] at p1 p2
  have hr0 : (w 4).toNat = ((w (win n n 3)).toNat + 2 * (w (win n n 0)).toNat % 2 ^ 64 + 0) % 2 ^ 64 := by
    rw [s0]; exact p0.2
  have hr1 : (w 5).toNat = ((w (win n n 4)).toNat + (2 * (w (win n n 1)).toNat % 2 ^ 64 +
      (w (win n n 0)).toNat / 2 ^ 63) + (w (finBase n) >>> 63).toNat) % 2 ^ 64 := by
    rw [s1]; exact p1.2
  have hr2 : (w 6).toNat = ((w (win n n 5)).toNat + (2 * (w (win n n 2)).toNat % 2 ^ 64 +
      (w (win n n 1)).toNat / 2 ^ 63) + (w (finBase n + 1) >>> 63).toNat) % 2 ^ 64 := by
    rw [s2]; exact p2.2
  unfold valAt
  exact resolve_nat _ _ _ _ _ _ _ _ _ _ _ (w _).isLt (w _).isLt (w _).isLt (w _).isLt (w _).isLt
    (w _).isLt p0.1 hr0 p1.1 hr1 hr2

/-- **Soundness of the request circuit**, in every dimension. A satisfying witness holds a seed,
well-formed codes and carry bytes whose commitment is the public `C` and whose terms sum to the
public `ρ` modulo `2^192`. -/
theorem circuit_sound (n : Nat) {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (circuit n).Sat pub w) :
    ∃ (seed : List (BitVec 64)) (xi tb : Nat → BitVec 64),
      seed.length = 4 ∧ pub.length = pubN n ∧
      (∀ i, i < n → (xi i).toNat < 16 ∧ ((xi i).getLsbD 1 = true → (xi i).getLsbD 0 = true) ∧
        ((xi i).getLsbD 3 = true → (xi i).getLsbD 2 = true) ∧ (tb i).toNat < 256) ∧
      pub.take 4 = commitN n seed xi tb ∧
      termSum n pub seed xi tb n % 2 ^ 192 = rhoOf pub := by
  obtain ⟨hio, hblk, hand, hmul, -⟩ := (sat_iff_blocks _ _ _).1 hsat
  have hio' : pub = (List.range (pubN n)).map w := hio
  have hlen : pub.length = pubN n := by rw [hio', List.length_map, List.length_range]
  have hpub : ∀ k, k < pubN n → pub.getD k 0#64 = w k := by
    intro k hk
    rw [hio', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl
  -- the blocks
  have hbank : (bankBlock (bkBase n) (nSlots n)).Sat [] w := hblk _ List.mem_cons_self
  have habs : (hAbsBlock n).Sat [] w := hblk _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hmain : (mainBlock n).Sat [] w :=
    hblk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hlane : ∀ t, t < 17 → (laneBlock n t).Sat [] w := fun t ht =>
    hblk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩))))
  have hslot : SlotsOk n w :=
    fun s hs m hm => turboShake12OneBlock_out _ w (bankBlock_slot hs hbank) m hm
  -- the flat rows
  have hpack : ∀ r ∈ packRows n, r.Sat w := fun r hr => hand r (List.mem_append_left _ hr)
  have hcmt : ∀ r ∈ cmtRows n, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_left _ hr))
  have hzero : ∀ r ∈ zeroRows n, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
  have hfin : ∀ r ∈ finRows n, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hr))))
  have hceq : ∀ r ∈ cEqRows n, r.Sat w :=
    fun r hr => hand r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hr))))
  have hmulc : ∀ i, i < n → ∀ r ∈ coordMuls n i, r.Sat w :=
    fun i hi r hr => hmul r (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩)
  refine ⟨seedOf n w, xiOf n w, tbOf n w, rfl, hlen, ?_, commit_sound n hio' hslot hpack hcmt hceq, ?_⟩
  · -- the codes and bytes
    intro i hi
    exact (main_step n i hi w hmain (hmulc i hi) 0#64).1
  · -- the sum
    have hstep : ∀ i, i < n →
        valAt w (win n i 25) (win n i 26) (win n i 27) (win n i 28) (win n i 29) (win n i 30) % 2 ^ 192 =
          (valAt w (win n i 0) (win n i 1) (win n i 2) (win n i 3) (win n i 4) (win n i 5) +
            term (lamOf pub i) (muOfN n pub i) (hashLane (seedOf n w) i) (xiOf n w i) (tbOf n w i)) %
              2 ^ 192 := by
      intro i hi
      have ms := main_step n i hi w hmain (hmulc i hi) (hashLane (seedOf n w) i)
      have hw0 := lane_step n i hi w (hlane _ (Nat.mod_lt _ (by decide))) ms.1.2.2.1
      rw [hash_sound n hslot habs i hi] at hw0
      have hv := ms.2 hw0
      unfold lamOf muOfN
      rw [hpub (lamAt i 0) (by unfold lamAt pubN; omega), hpub (lamAt i 1) (by unfold lamAt pubN; omega),
        hpub (muAt n i 0) (by unfold muAt pubN; omega), hpub (muAt n i 1) (by unfold muAt pubN; omega),
        hpub (muAt n i 2) (by unfold muAt pubN; omega)]
      exact hv
    have hval : ∀ m, m ≤ n →
        valAt w (win n m 0) (win n m 1) (win n m 2) (win n m 3) (win n m 4) (win n m 5) % 2 ^ 192 =
          termSum n pub (seedOf n w) (xiOf n w) (tbOf n w) m % 2 ^ 192 := by
      intro m
      induction m with
      | zero =>
        intro _
        have z : ∀ q, q < 6 → w (win n 0 q) = 0#64 := by
          intro q hq
          have hrow := (eqLin_sat_iff w _ _).1 (hzero _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩))
          rwa [eval_word, eval_zero] at hrow
        unfold valAt
        rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide),
          z 5 (by decide)]
        rfl
      | succ m ih =>
        intro hm
        have hs := hstep m (by omega)
        rw [termSum_succ, Nat.add_mod, ← ih (by omega), ← Nat.add_mod, win_succ n m 0, win_succ n m 1,
          win_succ n m 2, win_succ n m 3, win_succ n m 4, win_succ n m 5]
        exact hs
    rw [← hval n (Nat.le_refl _), fin_sound n hfin]
    unfold rhoOf
    rw [hpub 4 (by unfold pubN; omega), hpub 5 (by unfold pubN; omega), hpub 6 (by unfold pubN; omega)]

/-! ## The instance -/

/-- The request circuit of the directory function: dimension 3072. -/
def toprfRequestCircuit : SlabCircuit := circuit 3072

/-- The commitment in dimension 3072. -/
def commit (seed : List (BitVec 64)) (xi tb : Nat → BitVec 64) : List (BitVec 64) := commitN 3072 seed xi tb

/-- `μ_i` in dimension 3072. -/
def muOf (pub : List (BitVec 64)) (i : Nat) : Nat := muOfN 3072 pub i

/-- **Soundness of the request circuit.** -/
theorem toprfRequestCircuit_sound {pub : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : toprfRequestCircuit.Sat pub w) :
    ∃ (seed : List (BitVec 64)) (xi tb : Nat → BitVec 64),
      seed.length = 4 ∧ pub.length = 7 + 5 * 3072 ∧
      (∀ i, i < 3072 → (xi i).toNat < 16 ∧ ((xi i).getLsbD 1 = true → (xi i).getLsbD 0 = true) ∧
        ((xi i).getLsbD 3 = true → (xi i).getLsbD 2 = true) ∧ (tb i).toNat < 256) ∧
      pub.take 4 = commit seed xi tb ∧
      ((List.range 3072).foldl (fun acc i =>
          acc + term (lamOf pub i) (muOf pub i) (hashLane seed i) (xi i) (tb i)) 0) % 2 ^ 192 = rhoOf pub :=
  circuit_sound 3072 hsat

#guard toprfRequestCircuit.pubIoWords == List.range 15367
#guard toprfRequestCircuit.numWords == 169100

/-! ## The order of definitions -/

/-- The rounds of bank slot `s`: template row `r` defines word `25 + r` of the slot. -/
def bankDefs (n s : Nat) : List Def :=
  (List.range 300).map fun r => Def.brow (slot (bkBase n) s + 25 + r) 0 s r

/-- The window words that template rows `2 .. 17` of a coordinate define, in row order. -/
def coordDsts : List Nat := [15, 16, 17, 18, 25, 19, 20, 21, 26, 22, 23, 24, 27, 28, 29, 30]

def coordDefs (n i : Nat) : List Def :=
  [Def.bsum (win n i 6) (3 + i % 17) (i / 17) 0, .mul (4 * i), .mul (4 * i + 1), .mul (4 * i + 2),
    .mul (4 * i + 3)] ++ coordDsts.zipIdx.map fun p => Def.brow (win n i p.1) 2 i (2 + p.2)

/-- A definition for every word that is not an input: the hashes of `H`, the packed words, the
commitment sponge, the zero state, the coordinates in turn, the final carries. -/
def order (n : Nat) : List Def :=
  ((List.range (nH n)).flatMap fun j =>
    ((List.range 25).map fun l => Def.brow (slot (bkBase n) j + l) 1 j l) ++ bankDefs n j) ++
  ((List.range (n / 16)).map fun k => Def.row (pkBase n + k) k) ++
  ((List.range (n / 8)).map fun k => Def.row (pkBase n + n / 16 + k) (n / 16 + k)) ++
  ((List.range (nC n)).flatMap fun m =>
    ((List.range 25).map fun j => Def.row (cSlot n m + j) (n / 16 + n / 8 + 25 * m + j)) ++
      bankDefs n (nH n + m)) ++
  ((List.range 6).map fun q => Def.row (win n 0 q) (n / 16 + n / 8 + 25 * nC n + q)) ++
  ((List.range n).flatMap (coordDefs n)) ++
  ((List.range 3).map fun k => Def.carry (finBase n + k) (n / 16 + n / 8 + 25 * nC n + 6 + k))

/-- The inputs of a run: the public words, then `SEED[4]`, `XI[n]`, `TB[n]`. -/
def inputWords (n : Nat) : List Nat := List.range (bkBase n)

/-! ## A small instance, run -/

namespace Example

def n : Nat := 64
def c : Circuit := ⟨circuit n, []⟩

def seedW : List (BitVec 64) :=
  [0x0123456789ABCDEF#64, 0x0F1E2D3C4B5A6978#64, 0xDEADBEEFCAFEF00D#64, 0x1122334455667788#64]
/-- Every well-formed code occurs. -/
def codes : List (BitVec 64) :=
  (List.range n).map fun i => BitVec.ofNat 64 ([0, 1, 3, 4, 5, 7, 12, 13, 15].getD (i % 9) 0)
def bytes : List (BitVec 64) := (List.range n).map fun i => BitVec.ofNat 64 ((37 * i + 101) % 256)
def lam : List (BitVec 64) :=
  (List.range (2 * n)).map fun k => BitVec.ofNat 64 (0x9E3779B97F4A7C15 * (k + 1) + k * k)
def mu : List (BitVec 64) :=
  (List.range (3 * n)).map fun k => BitVec.ofNat 64 (0xC2B2AE3D27D4EB4F * (k + 3) + 7 * k)

/-- The words of a run on the given commitment, `ρ`, codes and bytes. -/
def runA (cw rho xs ts : List (BitVec 64)) : Array (BitVec 64) :=
  c.runArray (fun _ => none) (order n) (cw ++ rho ++ lam ++ mu ++ seedW ++ xs ++ ts)

def rowOk (w : Nat → BitVec 64) (r : SlabAndRow) : Bool := (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w == 0#64
def mulOk (w : Nat → BitVec 64) (r : SlabMul64Row) : Bool :=
  (r.lhs.eval w).toNat * (r.rhs.eval w).toNat == (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat
/-- Every row of the circuit holds on the words `a`. -/
def satOk (a : Array (BitVec 64)) : Bool :=
  let w := fun j => a.getD j 0#64
  (circuit n).allAndRows.all (rowOk w) && (circuit n).mulRows.all (mulOk w)

def totalOf (a : Array (BitVec 64)) : Nat :=
  valAt (fun j => a.getD j 0#64) (win n n 0) (win n n 1) (win n n 2) (win n n 3) (win n n 4) (win n n 5) % 2 ^ 192
/-- The commitment and `ρ` that a run computed: the sponge's output and the final state's number. -/
def cwOf (a : Array (BitVec 64)) : List (BitVec 64) :=
  (List.range 4).map fun k => a.getD (cSlot n (nC n - 1) + 300 + k) 0#64
def rhoWords (a : Array (BitVec 64)) : List (BitVec 64) :=
  [BitVec.ofNat 64 (totalOf a), BitVec.ofNat 64 (totalOf a / 2 ^ 64), BitVec.ofNat 64 (totalOf a / 2 ^ 128)]
/-- A first run with no commitment and no `ρ`. -/
def blank (xs ts : List (BitVec 64)) : Array (BitVec 64) :=
  runA (List.replicate 4 0#64) (List.replicate 3 0#64) xs ts
/-- The run on codes and bytes under their own commitment and their own `ρ`: whatever fails in
it is a check on the codes and bytes themselves. -/
def own (xs ts : List (BitVec 64)) : Array (BitVec 64) :=
  let f := blank xs ts
  runA (cwOf f) (rhoWords f) xs ts
def first : Array (BitVec 64) := blank codes bytes
def cw : List (BitVec 64) := cwOf first
def rho : List (BitVec 64) := rhoWords first
/-- The sum of the terms, with the hash lanes read from the run. -/
def specOf (a : Array (BitVec 64)) : Nat :=
  ((List.range n).foldl (fun acc i =>
    acc + term ((lam.getD (2 * i) 0).toNat + 2 ^ 64 * (lam.getD (2 * i + 1) 0).toNat)
      ((mu.getD (3 * i) 0).toNat + 2 ^ 64 * (mu.getD (3 * i + 1) 0).toNat + 2 ^ 128 * (mu.getD (3 * i + 2) 0).toNat)
      (a.getD (slot (bkBase n) (i / 17) + 300 + i % 17) 0#64) (codes.getD i 0) (bytes.getD i 0)) 0) % 2 ^ 192

#guard c.runOkFast (fun _ => none) (inputWords n) (order n)
#guard satOk (own codes bytes)
#guard totalOf first == specOf first
-- a changed `ρ`, a changed commitment
#guard !satOk (runA cw (rho.set 1 (rho.getD 1 0 + 1)) codes bytes)
#guard !satOk (runA (cw.set 3 (cw.getD 3 0 ^^^ 1)) rho codes bytes)
-- `r_0` from `0` to `1` under its own commitment and the old `ρ`
#guard !satOk (runA (cwOf (blank (codes.set 0 1) bytes)) rho (codes.set 0 1) bytes)
-- under their own commitment and `ρ`: a negative zero `r_0`, a negative zero `e_0`, a code of five
-- bits, a carry of nine bits
#guard !satOk (own (codes.set 0 2) bytes)
#guard !satOk (own (codes.set 0 8) bytes)
#guard !satOk (own (codes.set 0 16) bytes)
#guard !satOk (own codes (bytes.set 5 256))

end Example

#assert_std_axioms full_add xor_low csa_step toNat_lt_of_bits eOp_eval eOp1_eval negOp_toNat codeRow_sound
  tbRow_sound maskRow_sound mask_total w0Row_sound mulRow_sound csaRow_sound chain_sound coord_sound
  main_step lane_step hAbs_step xpRow_sound tpRow_sound cmtRow_sound resolve_nat hash_sound sponge_sound
  commit_sound fin_sound circuit_sound toprfRequestCircuit_sound

end Dreggference.ToprfRequest
