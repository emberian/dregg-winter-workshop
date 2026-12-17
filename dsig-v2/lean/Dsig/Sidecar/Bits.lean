import Dsig.Sidecar.Compile

/-!
# `Dsig.Sidecar.Bits` — committed bits, packing and less-than over a prime field

Gadgets that tie field elements to integers:

* `pack bits v`: `v = Σ 2^t bits_t` (one linear check over the input);
* `ltGadgets bits z c`: the integer `Σ 2^t bits_t` is below the constant `c`. The prover commits
  the bits of `c - 1 - v` (`z`) and a carry; the two 128-bit halves of `v + z = c - 1` are linear
  checks whose sides stay below `2^130`, so over a field of more than `2^130` elements equality in
  the field is equality of integers (`lt_sound`).

`bitsVal input l` is the integer a list of bit slots holds, least significant first.
-/

namespace Dsig.Sidecar

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {q : Nat} [NeZero q]

/-! ## Integers from bit slots -/

/-- `Σ 2^t val(input l_t)`. -/
def bitsVal (input : Nat → Fin q) : List Nat → Nat
  | [] => 0
  | s :: ss => (input s).val + 2 * bitsVal input ss

/-- Every slot of `l` holds `0` or `1`. -/
def Bits (input : Nat → Fin q) (l : List Nat) : Prop := ∀ s ∈ l, (input s).val ≤ 1

theorem Bits.mono {input : Nat → Fin q} {l l' : List Nat} (h : Bits input l) (s : ∀ x ∈ l', x ∈ l) :
    Bits input l' := fun x hx => h x (s x hx)

theorem bitsVal_lt {input : Nat → Fin q} : ∀ {l : List Nat}, Bits input l → bitsVal input l < 2 ^ l.length
  | [], _ => by simp [bitsVal]
  | s :: ss, h => by
    have h1 := h s (List.mem_cons_self ..)
    have h2 := bitsVal_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    omega

theorem bitsVal_append (input : Nat → Fin q) : ∀ (a b : List Nat),
    bitsVal input (a ++ b) = bitsVal input a + 2 ^ a.length * bitsVal input b
  | [], b => by simp [bitsVal]
  | s :: a, b => by
    simp only [List.cons_append, bitsVal, bitsVal_append input a b, List.length_cons, Nat.pow_succ]
    grind

theorem bitsVal_testBit {input : Nat → Fin q} : ∀ {l : List Nat}, Bits input l → ∀ i, i < l.length →
    (bitsVal input l).testBit i = decide ((input (l.getD i 0)).val = 1)
  | [], _, i, hi => by simp at hi
  | s :: ss, h, i, hi => by
    have h1 := h s (List.mem_cons_self ..)
    simp only [bitsVal]
    rw [show (input s).val + 2 * bitsVal input ss = 2 ^ 1 * bitsVal input ss + (input s).val by omega,
      Nat.testBit_two_pow_mul_add _ (by omega)]
    by_cases i0 : i = 0
    · subst i0
      simp only [show (0 < 1) = True by decide, ite_true, List.getD_cons_zero, Nat.testBit_zero]
      rcases (by omega : (input s).val = 0 ∨ (input s).val = 1) with e | e <;> simp [e]
    · simp only [show (i < 1) = False by simp; omega, ite_false]
      rw [bitsVal_testBit (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i - 1) (by simp at hi; omega)]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp

/-! ## Packed pins -/

/-- `Σ_t 2^t input(l_t)` computed in the field: what the sidecar's linear claim pins a chunk of
public slots to (`dsig-circle-p256/src/sidecar.rs`, chunks of 128 public bits). -/
def packField (input : Nat → Fin q) : List Nat → Fin q
  | [] => 0
  | s :: ss => input s + 2 * packField input ss

theorem packField_val (input : Nat → Fin q) : ∀ l : List Nat, (packField input l).val = bitsVal input l % q
  | [] => by simp [packField, bitsVal]
  | s :: ss => by
    rw [packField, bitsVal, Fin.val_add, Fin.val_mul, packField_val input ss,
      show (2 : Fin q).val = 2 % q from rfl]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod]
    rw [Nat.mod_eq_of_lt (input s).isLt]

/-- **A packed pin pins the bits.** When the slots hold bits and the field is larger than
`2^|l|`, the field value `Σ 2^t input(l_t)` having value `c` makes the integer they hold `c`. -/
theorem bitsVal_of_packField {input : Nat → Fin q} {l : List Nat} (hb : Bits input l)
    (hq : 2 ^ l.length ≤ q) {c : Nat} (h : (packField input l).val = c) : bitsVal input l = c := by
  rw [packField_val, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bitsVal_lt hb) hq)] at h
  exact h

/-! ## Linear sums of bit slots -/

theorem ofNat_add' (a b : Nat) : Fin.ofNat q (a + b) = Fin.ofNat q a + Fin.ofNat q b := by
  apply Fin.ext; simp [Fin.val_add, Fin.val_ofNat, Nat.add_mod]

theorem ofNat_mul' (a b : Nat) : Fin.ofNat q (a * b) = Fin.ofNat q a * Fin.ofNat q b := by
  apply Fin.ext; simp [Fin.val_mul, Fin.val_ofNat, Nat.mul_mod]

theorem ofNat_val' (x : Fin q) : Fin.ofNat q x.val = x := by
  apply Fin.ext; simp

theorem ofNat_inj {a b : Nat} (ha : a < q) (hb : b < q) (h : Fin.ofNat q a = Fin.ofNat q b) : a = b := by
  have := congrArg Fin.val h
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

/-- `Σ 2^(k + t) slot_t`. -/
def wbits : List Nat → Nat → List (Nat × Fin q)
  | [], _ => []
  | s :: ss, k => (s, Fin.ofNat q (2 ^ k)) :: wbits ss (k + 1)

theorem linSum_append (input : Nat → Fin q) : ∀ (a b : List (Nat × Fin q)),
    linSum input (a ++ b) = linSum input a + linSum input b
  | [], b => by simp [linSum]
  | c :: a, b => by simp only [List.cons_append, linSum, linSum_append input a b]; grind

theorem linSum_wbits (input : Nat → Fin q) : ∀ (l : List Nat) (k : Nat),
    linSum input (wbits l k) = Fin.ofNat q (2 ^ k * bitsVal input l)
  | [], k => by simp [wbits, linSum, bitsVal]
  | s :: ss, k => by
    simp only [wbits, linSum, linSum_wbits input ss (k + 1), bitsVal]
    conv => lhs; rw [← ofNat_val' (input s)]
    rw [← ofNat_mul', ← ofNat_add']
    congr 1
    rw [Nat.pow_succ]; grind

/-! ## Packing -/

/-- `v = Σ 2^t bits_t`. -/
def pack (bits : List Nat) (v : Nat) : Gadget q := .lin (wbits bits 0 ++ [(v, -1)])

theorem pack_sound {bit : Nat → Nat → Nat} {input : Nat → Fin q} {bits : List Nat} {v : Nat}
    (h : (pack bits v).Sem bit input) : input v = Fin.ofNat q (bitsVal input bits) := by
  simp only [pack, Gadget.Sem, linSum_append, linSum_wbits, linSum, Nat.pow_zero, Nat.one_mul] at h
  grind

/-! ## Less than a constant -/

/-- A less-than witness: `width` bit slots from `base`, then the carry slot. -/
structure LtWit where
  base : Nat
  width : Nat

def LtWit.zs (z : LtWit) : List Nat := (List.range z.width).map (z.base + ·)
def LtWit.carry (z : LtWit) : Nat := z.base + z.width

/-- `bitsVal bits < c`, with witness `z` (the bits of `c - 1 - v` and a carry): the low and high
128-bit halves of `bits + z = c - 1`. -/
def ltGadgets (bits : List Nat) (z : LtWit) (c : Nat) : List (Gadget q) :=
  [ .lin (wbits (bits.take 128) 0 ++ wbits (z.zs.take 128) 0 ++
      [(0, -Fin.ofNat q ((c - 1) % 2 ^ 128)), (z.carry, -Fin.ofNat q (2 ^ 128))]),
    .lin (wbits (bits.drop 128) 0 ++ wbits (z.zs.drop 128) 0 ++
      [(z.carry, 1), (0, -Fin.ofNat q ((c - 1) / 2 ^ 128))]) ]

theorem bitsVal_split {input : Nat → Fin q} {l : List Nat} (hl : 128 ≤ l.length) :
    bitsVal input l = bitsVal input (l.take 128) + 2 ^ 128 * bitsVal input (l.drop 128) := by
  conv => lhs; rw [← List.take_append_drop 128 l]
  rw [bitsVal_append, List.length_take, Nat.min_eq_left hl]

/-- **Less-than soundness.** If the bits, the witness bits and the carry are bits, the field has
more than `2^130` elements, and both checks hold, the integer of `bits` is below `c`. -/
theorem lt_sound {bit : Nat → Nat → Nat} {input : Nat → Fin q} {bits : List Nat} {z : LtWit} {c : Nat}
    (hq : 2 ^ 130 < q) (h0 : input 0 = 1) (hb : Bits input bits) (hz : Bits input z.zs)
    (hcy : (input z.carry).val ≤ 1) (lb1 : 128 ≤ bits.length) (lb2 : bits.length ≤ 256)
    (lz1 : 128 ≤ z.width) (lz2 : z.width ≤ 256) (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ 256)
    (h : ∀ g ∈ ltGadgets bits z c, g.Sem bit input) : bitsVal input bits < c := by
  have hlo := h _ (List.mem_cons_self ..)
  have hhi := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Gadget.Sem, linSum_append, linSum_wbits, linSum, Nat.pow_zero, Nat.one_mul, h0] at hlo hhi
  have hzl : z.zs.length = z.width := by simp [LtWit.zs]
  -- integers
  generalize hXl : bitsVal input (bits.take 128) = Xl at hlo
  generalize hXh : bitsVal input (bits.drop 128) = Xh at hhi
  generalize hZl : bitsVal input (z.zs.take 128) = Zl at hlo
  generalize hZh : bitsVal input (z.zs.drop 128) = Zh at hhi
  have bXl : Xl < 2 ^ 128 := by
    have := bitsVal_lt (input := input) (l := bits.take 128) (hb.mono fun x hx => List.mem_of_mem_take hx)
    rw [List.length_take, Nat.min_eq_left lb1] at this; omega
  have bZl : Zl < 2 ^ 128 := by
    have := bitsVal_lt (input := input) (l := z.zs.take 128) (hz.mono fun x hx => List.mem_of_mem_take hx)
    rw [List.length_take, hzl, Nat.min_eq_left lz1] at this; omega
  have bXh : Xh < 2 ^ 128 := by
    have := bitsVal_lt (input := input) (l := bits.drop 128) (hb.mono fun x hx => List.mem_of_mem_drop hx)
    rw [List.length_drop] at this
    have : 2 ^ (bits.length - 128) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have bZh : Zh < 2 ^ 128 := by
    have := bitsVal_lt (input := input) (l := z.zs.drop 128) (hz.mono fun x hx => List.mem_of_mem_drop hx)
    rw [List.length_drop, hzl] at this
    have : 2 ^ (z.width - 128) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  generalize hcyv : (input z.carry).val = cy at hcy
  have hcyF : input z.carry = Fin.ofNat q cy := by rw [← hcyv, ofNat_val']
  rw [hcyF] at hlo hhi
  -- the low half
  have elo : Fin.ofNat q (Xl + Zl) = Fin.ofNat q ((c - 1) % 2 ^ 128 + 2 ^ 128 * cy) := by
    rw [ofNat_add', ofNat_add', ofNat_mul']; grind
  have ehi : Fin.ofNat q (Xh + Zh + cy) = Fin.ofNat q ((c - 1) / 2 ^ 128) := by
    rw [ofNat_add', ofNat_add']; grind
  have hCh : (c - 1) / 2 ^ 128 < 2 ^ 128 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    have : (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 256 := by rw [← Nat.pow_add]
    omega
  have hCl : (c - 1) % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have i1 := ofNat_inj (q := q) (by omega) (by omega) elo
  have i2 := ofNat_inj (q := q) (by omega) (by omega) ehi
  have hX := bitsVal_split (input := input) lb1
  rw [hXl, hXh] at hX
  have hdiv := Nat.div_add_mod (c - 1) (2 ^ 128)
  -- bits + z = c - 1
  have hsum : bitsVal input bits + (Zl + 2 ^ 128 * Zh) = c - 1 := by omega
  omega

end Dsig.Sidecar
