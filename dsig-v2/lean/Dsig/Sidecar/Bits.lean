import Dsig.Sidecar.Compile

/-!
# `Dsig.Sidecar.Bits` — committed bits, packing and less-than over a prime field

Gadgets that tie field elements to integers:

* `pack bits v`: `v = Σ 2^t bits_t` (one linear check over the input);
* `ltGadgets bits z c`: the integer `Σ 2^t bits_t` is below the constant `c`. The prover commits
  the bits of `c - 1 - v` (`z`) and one carry per chunk boundary; each 128-bit chunk of
  `v + z = c - 1` is a linear check whose sides stay below `2^130`, so over a field of more than
  `2^130` elements equality in the field is equality of integers, and the chunks chain to the
  whole sum (`lt_chain`, `lt_sound`). `putLt` fills the witness in an input array.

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

/-- **Two packed halves pin a 256-slot integer**: the low 128 slots pinned to `v mod 2^128` and
the high 128 to `v / 2^128` make the integer the slots hold `v`. -/
theorem bitsVal_of_halves {input : Nat → Fin q} {l : List Nat} (hb : Bits input l) (hl : l.length = 256)
    (hq : 2 ^ 128 ≤ q) {v : Nat}
    (h1 : (packField input (l.take 128)).val = v % 2 ^ 128)
    (h2 : (packField input (l.drop 128)).val = v / 2 ^ 128) : bitsVal input l = v := by
  have hb1 : Bits input (l.take 128) := hb.mono fun x hx => List.mem_of_mem_take hx
  have hb2 : Bits input (l.drop 128) := hb.mono fun x hx => List.mem_of_mem_drop hx
  have e1 := bitsVal_of_packField hb1 (by simp [hl]; exact hq) h1
  have e2 := bitsVal_of_packField hb2 (by simp [hl]; exact hq) h2
  rw [← List.take_append_drop 128 l, bitsVal_append, e1, e2, List.length_take, hl,
    show min 128 256 = 128 from rfl, Nat.mod_add_div]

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

/-- A less-than witness: `width` bit slots from `base` (the bits of `c - 1 - v`), then one carry
slot at each boundary between consecutive 128-bit chunks. -/
structure LtWit where
  base : Nat
  width : Nat

/-- The number of 128-bit chunks. -/
def LtWit.nch (z : LtWit) : Nat := (z.width + 127) / 128
def LtWit.zs (z : LtWit) : List Nat := (List.range z.width).map (z.base + ·)
/-- The carry out of chunk `j`. -/
def LtWit.carryAt (z : LtWit) (j : Nat) : Nat := z.base + z.width + j
/-- The carry slots, one per chunk boundary. -/
def LtWit.carries (z : LtWit) : List Nat := (List.range (z.nch - 1)).map z.carryAt

/-- Chunk `j` of a list of bit slots: the (up to) 128 slots from position `128 j`. -/
def chunk (l : List Nat) (j : Nat) : List Nat := (l.drop (128 * j)).take 128

/-- Chunk `j` of `v + z = c - 1`: `v_j + z_j + carry_{j-1} = (c - 1)_j + 2^128 carry_j`, with no
carry into the first chunk and none out of the last. -/
def ltChunk (bits : List Nat) (z : LtWit) (c j : Nat) : Gadget q :=
  .lin (wbits (chunk bits j) 0 ++ wbits (chunk z.zs j) 0 ++
    ((if j = 0 then [] else [(z.carryAt (j - 1), 1)]) ++
      (0, -Fin.ofNat q ((c - 1) / 2 ^ (128 * j) % 2 ^ 128)) ::
        (if j + 1 = z.nch then [] else [(z.carryAt j, -Fin.ofNat q (2 ^ 128))])))

/-- `bitsVal bits < c`, with witness `z` (the bits of `c - 1 - v` and the chunk carries): one
linear check per 128-bit chunk of `bits + z = c - 1`, each with sides below `2^130`. -/
def ltGadgets (bits : List Nat) (z : LtWit) (c : Nat) : List (Gadget q) :=
  (List.range z.nch).map (ltChunk bits z c)

/-- The witness of `v < c` in an input array: the bits of `c - 1 - v` and each chunk's carry. -/
def putLt (a : Array (Fin q)) (z : LtWit) (v c : Nat) : Array (Fin q) :=
  let zv := c - 1 - v
  let a := (List.range z.width).foldl (fun a t => a.set! (z.base + t) (if zv.testBit t then 1 else 0)) a
  ((List.range (z.nch - 1)).foldl (fun (st : Array (Fin q) × Nat) j =>
      let cy := (v / 2 ^ (128 * j) % 2 ^ 128 + zv / 2 ^ (128 * j) % 2 ^ 128 + st.2) / 2 ^ 128
      (st.1.set! (z.carryAt j) (Fin.ofNat q cy), cy)) (a, 0)).1

theorem bitsVal_take_drop (input : Nat → Fin q) (l : List Nat) (k : Nat) :
    bitsVal input l = bitsVal input (l.take k) + 2 ^ k * bitsVal input (l.drop k) := by
  conv => lhs; rw [← List.take_append_drop k l]
  rw [bitsVal_append]
  by_cases h : k ≤ l.length
  · rw [List.length_take, Nat.min_eq_left h]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [bitsVal]

theorem bitsVal_drop_chunk (input : Nat → Fin q) (l : List Nat) (j : Nat) :
    bitsVal input (l.drop (128 * j)) =
      bitsVal input (chunk l j) + 2 ^ 128 * bitsVal input (l.drop (128 * (j + 1))) := by
  rw [bitsVal_take_drop input (l.drop (128 * j)) 128, List.drop_drop, chunk,
    show 128 * j + 128 = 128 * (j + 1) by omega]

theorem chunk_lt {input : Nat → Fin q} {l : List Nat} (hb : Bits input l) (j : Nat) :
    bitsVal input (chunk l j) < 2 ^ 128 := by
  have hc : Bits input (chunk l j) :=
    hb.mono fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have := bitsVal_lt hc
  have hl : (chunk l j).length ≤ 128 := by simp only [chunk, List.length_take]; exact Nat.min_le_left _ _
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hl)

/-- The integer content of the chunk checks: if chunk `j` of `bits + z` plus the carry in is
chunk `j` of `c - 1` plus `2^128` times the carry out, for every chunk, then
`bits + z = c - 1` from every chunk boundary `m` on. -/
theorem lt_chain {input : Nat → Fin q} {bits : List Nat} {z : LtWit} {c : Nat} (cy : Nat → Nat)
    (hlb : bits.length ≤ 128 * z.nch) (hc2 : c ≤ 2 ^ (128 * z.nch)) (hlast : cy (z.nch - 1) = 0)
    (hj : ∀ j, j < z.nch → bitsVal input (chunk bits j) + bitsVal input (chunk z.zs j) +
      (if j = 0 then 0 else cy (j - 1)) = (c - 1) / 2 ^ (128 * j) % 2 ^ 128 + 2 ^ 128 * cy j) :
    ∀ k m, m + k = z.nch → bitsVal input (bits.drop (128 * m)) + bitsVal input (z.zs.drop (128 * m)) +
      (if m = 0 then 0 else cy (m - 1)) = (c - 1) / 2 ^ (128 * m)
  | 0, m, hm => by
    have hzl : z.zs.length ≤ 128 * z.nch := by simp only [LtWit.zs, LtWit.nch, List.length_map, List.length_range]; omega
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    have hpos := Nat.two_pow_pos (128 * z.nch)
    have hd : (c - 1) / 2 ^ (128 * m) = 0 := Nat.div_eq_of_lt (by rw [show m = z.nch by omega]; omega)
    rw [hd]
    simp only [bitsVal]
    split
    · rfl
    · rw [show m - 1 = z.nch - 1 by omega, hlast]
  | k + 1, m, hm => by
    have ih := lt_chain cy hlb hc2 hlast hj k (m + 1) (by omega)
    have e := hj m (by omega)
    rw [bitsVal_drop_chunk input bits m, bitsVal_drop_chunk input z.zs m]
    simp only [show m + 1 - 1 = m by omega, show (m + 1 = 0) = False by simp, ite_false] at ih
    have hdiv : (c - 1) / 2 ^ (128 * (m + 1)) = (c - 1) / 2 ^ (128 * m) / 2 ^ 128 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 128 * m + 128 = 128 * (m + 1) by omega]
    have hma := Nat.mod_add_div ((c - 1) / 2 ^ (128 * m)) (2 ^ 128)
    rw [hdiv] at ih
    generalize (c - 1) / 2 ^ (128 * m) = C at e ih hma ⊢
    generalize (if m = 0 then 0 else cy (m - 1)) = ci at e ⊢
    rw [← hma]
    -- `ih` and `e` in a common shape
    have : bitsVal input (chunk bits m) + 2 ^ 128 * bitsVal input (bits.drop (128 * (m + 1))) +
        (bitsVal input (chunk z.zs m) + 2 ^ 128 * bitsVal input (z.zs.drop (128 * (m + 1)))) + ci =
        (bitsVal input (chunk bits m) + bitsVal input (chunk z.zs m) + ci) +
          2 ^ 128 * (bitsVal input (bits.drop (128 * (m + 1))) +
            bitsVal input (z.zs.drop (128 * (m + 1)))) := by grind
    rw [this, e, ← ih]
    grind

theorem linSum_cin (input : Nat → Fin q) (z : LtWit) (j : Nat) :
    linSum input (if j = 0 then [] else [(z.carryAt (j - 1), 1)]) =
      Fin.ofNat q (if j = 0 then 0 else (input (z.carryAt (j - 1))).val) := by
  split
  · simp [linSum, Fin.ofNat]
  · simp only [linSum, ofNat_val']; grind

theorem linSum_cout (input : Nat → Fin q) (z : LtWit) (j : Nat) :
    linSum input (if j + 1 = z.nch then [] else [(z.carryAt j, -Fin.ofNat q (2 ^ 128))]) =
      -Fin.ofNat q (2 ^ 128 * if j + 1 = z.nch then 0 else (input (z.carryAt j)).val) := by
  split
  · simp only [linSum, Nat.mul_zero]; rw [show Fin.ofNat q 0 = 0 from Fin.ext (by simp)]; grind
  · simp only [linSum, ofNat_mul', ofNat_val']; grind

/-- **Less-than soundness.** If the bits, the witness bits and the carries are bits, the field
has more than `2^130` elements, `bits` fits the chunks and `1 ≤ c ≤ 2^(128 · chunks)`, and every
chunk check holds, the integer of `bits` is below `c`. -/
theorem lt_sound {bit : Nat → Nat → Nat} {input : Nat → Fin q} {bits : List Nat} {z : LtWit} {c : Nat}
    (hq : 2 ^ 130 < q) (h0 : input 0 = 1) (hb : Bits input bits) (hz : Bits input z.zs)
    (hcy : Bits input z.carries) (hlb : bits.length ≤ 128 * z.nch) (hc1 : 1 ≤ c)
    (hc2 : c ≤ 2 ^ (128 * z.nch))
    (h : ∀ g ∈ ltGadgets bits z c, g.Sem bit input) : bitsVal input bits < c := by
  let cy : Nat → Nat := fun j => if j + 1 < z.nch then (input (z.carryAt j)).val else 0
  have cy_le : ∀ j, cy j ≤ 1 := by
    intro j
    simp only [cy]
    split
    · exact hcy _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩)
    · omega
  have hj : ∀ j, j < z.nch → bitsVal input (chunk bits j) + bitsVal input (chunk z.zs j) +
      (if j = 0 then 0 else cy (j - 1)) = (c - 1) / 2 ^ (128 * j) % 2 ^ 128 + 2 ^ 128 * cy j := by
    intro j hjn
    have g := h _ (List.mem_map.2 ⟨j, List.mem_range.2 hjn, rfl⟩)
    simp only [ltChunk, Gadget.Sem, linSum_append, linSum_wbits, Nat.pow_zero, Nat.one_mul,
      linSum, linSum_cin, linSum_cout, h0] at g
    have ecin : (if j = 0 then 0 else (input (z.carryAt (j - 1))).val) = (if j = 0 then 0 else cy (j - 1)) := by
      split
      · rfl
      · simp only [cy, show j - 1 + 1 < z.nch by omega, ite_true]
    have ecout : (if j + 1 = z.nch then 0 else (input (z.carryAt j)).val) = cy j := by
      simp only [cy]
      split <;> split <;> first | rfl | omega
    rw [ecin, ecout] at g
    have bX := chunk_lt hb j
    have bZ := chunk_lt hz j
    have bin : (if j = 0 then 0 else cy (j - 1)) ≤ 1 := by split; omega; exact cy_le _
    have bC : (c - 1) / 2 ^ (128 * j) % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
    have bout := cy_le j
    apply ofNat_inj (q := q) (by omega) (by omega)
    rw [ofNat_add', ofNat_add', ofNat_add', ofNat_mul' (2 ^ 128)]
    rw [ofNat_mul'] at g
    grind
  have hlast : cy (z.nch - 1) = 0 := by simp only [cy]; split <;> first | rfl | omega
  have := lt_chain cy hlb hc2 hlast hj z.nch 0 (by omega)
  simp only [Nat.mul_zero, List.drop_zero, Nat.pow_zero, Nat.div_one, ite_true] at this
  omega

end Dsig.Sidecar
