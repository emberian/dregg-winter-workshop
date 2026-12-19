import Dsig.Verifier.ArxCModel
import Dsig.Tactics.FieldAlg

/-! # The slot weights of `ArxCo`'s receiver: what `runSum` and `cstSum` compute

The positions phase of `Dsig.Verifier.ArxC.receive` checks the positions sum-check's last claim
against weights it computes by running the program forward (`regsFrom`, `runSum`) and from the
constant words (`cstSum`). This module states what those weights are, for a program
`p : Arx.Prog w` whose slot (inputs, advice words, outputs; one instance) sits at the positions
`pos k b` (word `k`, bit `b`):

* `regB`: bit `b` of register `r` on the slot `x : Nat → Bool`, read from `Arx.linOps`, the
  registers `Arx.Rel` speaks of (inputs and advice words from the slot).
* `sideB`: the three operands `A, B, C` of the constraint of op `o` (the AND relation the
  coprocessor checks, `A ∧ B = C` bitwise: an addition `(x ⊕ L, y ⊕ L, c ⊕ L)` with
  `L = c ≪ 1`, a subtraction or comparison the same with `¬y` and `L = (c ≪ 1) ⊕ 1`, an
  AND-XOR `(r_i, r_j, z)`, a copy `(0, 0, z ⊕ r_i)`, a product or a linear op none), and
  `outB` the output constraint `(0, 0, out_q ⊕ r_o)`.
* `fOf`: `f(x) = Σ_k eq(s, k ≫ 1) Σ_b base(k & 1, b) (A_kb + γ B_kb + γ² C_kb)` over the
  constraints `k` (the advised ops in order, then the outputs), the bits as field elements:
  `sides · (A~, B~, C~)` of one instance at the bit weights `base` and the constraint point `s`.
* `Wt p … pos = f(δ_pos) + f(0)`: the weight of slot position `pos`.
* `fOf_affine`: `f(x) = f(0) + Σ_pos x_pos Wt(pos)` over the slot's positions: `f` is affine in
  the slot's bits (characteristic two), because every register is a `GF(2)`-affine function
  of the slot once the advice words are given.

`runF`, the forward run over a slot of field values with the constants left out, is the
definition `Dsig.Verifier.ArxCSlotsRun` proves `ArxC.runSum` equal to; it is linear in the
slot (`runF_sum`), and `runF` at the slot `δ_pos` is `Wt pos` (`runF_delta`).

The per-op functions are written once over any carrier with an addition (`opBitG`,
`opSideG`): over `Bool` with `xor` they are the bits of `Arx.linOp` (`linOp_bit`), over `E`
with `add` they are the compiled code's.
-/

namespace Dsig.Verifier.ArxCSlots

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler

set_option autoImplicit false

/-! ## One op's bits over any carrier with an addition -/

section gen

variable {G : Type}

/-- Bit `b` of `L = c ≪ 1`, `A` the bits of `c`. -/
def carryG (z : G) (A : Nat → G) (b : Nat) : G := if b = 0 then z else A (b - 1)

/-- Bit `b` of a register under a term's shift (`Sh.eval`), `R` the register's bits. -/
def shBit (z : G) (w : Nat) (R : Nat → G) : Arx.Sh → Nat → G
  | .id, b => R b
  | .rotr k, b => R ((b + k) % w)
  | .shr k, b => if b + k < w then R (b + k) else z
  | .shl k, b => if k ≤ b then R (b - k) else z

/-- Bit `b` of a `lin` op's terms, added to `acc` from the left. -/
def linFold (ad : G → G → G) (z : G) (w : Nat) (R : Nat → Nat → G) (b : Nat)
    (ts : List (Nat × Arx.Sh)) (acc : G) : G :=
  ts.foldl (fun a t => ad a (shBit z w (R t.1) t.2 b)) acc

/-- Bit `b` of op `op`'s register (`Arx.linOp`), the registers' bits `R r b`, the advice word's
bits `A b`, a constant bit `c` contributing `κ c`. -/
def opBitG (ad : G → G → G) (z : G) (κ : Bool → G) {w : Nat} (R : Nat → Nat → G) (A : Nat → G) :
    Arx.Op w → Nat → G
  | .add i j, b => ad (ad (R i b) (R j b)) (carryG z A b)
  | .addc i c, b => ad (ad (R i b) (κ (c.getLsbD b))) (carryG z A b)
  | .lin c ts, b => linFold ad z w R b ts (κ (c.getLsbD b))
  | .andx _ _ k, b => ad (A b) (R k b)
  | .mul _ _, b => A b
  | .mulhi _ _, b => A b
  | .copy _, b => A b
  | .sub i j, b => ad (ad (R i b) (ad (R j b) (κ true))) (ad (carryG z A b) (if b = 0 then κ true else z))
  | .ltu _ _, b => if b = 0 then ad (A (w - 1)) (κ true) else z
  | .andc i c, b => if c.getLsbD b then R i b else z
  | .sar i k, b => R i (if b + k < w then b + k else w - 1)

/-- Side `s` of three: `0` is `a`, `1` is `b`, `2` is `c`. -/
def sel3 (s : Nat) (a b c : G) : G := if s = 0 then a else if s = 1 then b else c

/-- Side `s` (`0` `A`, `1` `B`, `2` `C`) at bit `b` of op `op`'s constraint. -/
def opSideG (ad : G → G → G) (z : G) (κ : Bool → G) {w : Nat} (R : Nat → Nat → G) (A : Nat → G) :
    Arx.Op w → Nat → Nat → G
  | .add i j, s, b => sel3 s (ad (R i b) (carryG z A b)) (ad (R j b) (carryG z A b)) (ad (A b) (carryG z A b))
  | .addc i c, s, b => sel3 s (ad (R i b) (carryG z A b)) (ad (κ (c.getLsbD b)) (carryG z A b))
      (ad (A b) (carryG z A b))
  | .sub i j, s, b =>
    let L := ad (carryG z A b) (if b = 0 then κ true else z)
    sel3 s (ad (R i b) L) (ad (ad (R j b) (κ true)) L) (ad (A b) L)
  | .ltu i j, s, b =>
    let L := ad (carryG z A b) (if b = 0 then κ true else z)
    sel3 s (ad (R i b) L) (ad (ad (R j b) (κ true)) L) (ad (A b) L)
  | .andx i j _, s, b => sel3 s (R i b) (R j b) (A b)
  | .copy i, s, b => sel3 s z z (ad (A b) (R i b))
  | _, _, _ => z

/-- The advice index of op `o`: the advised ops before it. -/
def advAt {w : Nat} (ops : List (Arx.Op w)) (o : Nat) : Nat := ((ops.take o).filter Arx.Op.advised).length

/-- The registers' bits after the first `o` ops: the inputs read from the slot `X` at
`pos r b`, op `o'`'s register `n + o'` by `opBitG` from the registers before it and its advice
word (slot word `n + advAt o'`), `z` beyond. -/
def regT (ad : G → G → G) (z : G) (κ : Bool → G) {w : Nat} (n : Nat) (ops : List (Arx.Op w))
    (X : Nat → G) (pos : Nat → Nat → Nat) : Nat → Nat → Nat → G
  | 0, r, b => if r < n then X (pos r b) else z
  | o + 1, r, b =>
    if r = n + o then
      opBitG ad z κ (regT ad z κ n ops X pos o) (fun b => X (pos (n + advAt ops o) b)) (ops.getD o (.copy 0)) b
    else regT ad z κ n ops X pos o r b

theorem linFold_cons (ad : G → G → G) (z : G) (w : Nat) (R : Nat → Nat → G) (b : Nat) (t : Nat × Arx.Sh)
    (ts : List (Nat × Arx.Sh)) (acc : G) :
    linFold ad z w R b (t :: ts) acc = linFold ad z w R b ts (ad acc (shBit z w (R t.1) t.2 b)) := rfl

end gen

/-! ## Maps that keep the addition -/

section hom

variable {G H : Type} (ad : G → G → G) (z : G) (ad' : H → H → H) (z' : H) (φ : G → H)
  (hφ : ∀ a b, φ (ad a b) = ad' (φ a) (φ b)) (hz : φ z = z')

include hz in
theorem shBit_hom (w : Nat) (R : Nat → G) (sh : Arx.Sh) (b : Nat) :
    φ (shBit z w R sh b) = shBit z' w (fun b => φ (R b)) sh b := by
  cases sh <;> simp only [shBit] <;> (try split) <;> simp [hz]

include hφ hz in
theorem linFold_hom (w : Nat) (R : Nat → Nat → G) (b : Nat) :
    ∀ (ts : List (Nat × Arx.Sh)) (acc : G),
      φ (linFold ad z w R b ts acc) = linFold ad' z' w (fun r b => φ (R r b)) b ts (φ acc)
  | [], _ => rfl
  | t :: ts, acc => by
    rw [linFold_cons, linFold_cons, linFold_hom w R b ts, hφ, shBit_hom z z' φ hz]

include hz in
theorem carryG_hom (A : Nat → G) (b : Nat) : φ (carryG z A b) = carryG z' (fun b => φ (A b)) b := by
  unfold carryG; split <;> simp [hz]

include hφ hz in
/-- **A map that keeps the addition commutes with an op's bits.** -/
theorem opBitG_hom (κ : Bool → G) {w : Nat} (R : Nat → Nat → G) (A : Nat → G) (op : Arx.Op w) (b : Nat) :
    φ (opBitG ad z κ R A op b) =
      opBitG ad' z' (fun c => φ (κ c)) (fun r b => φ (R r b)) (fun b => φ (A b)) op b := by
  cases op <;> simp only [opBitG] <;>
    simp only [hφ, carryG_hom z z' φ hz, linFold_hom ad z ad' z' φ hφ hz, apply_ite φ, hz]

omit hφ hz in
theorem sel3_hom (s : Nat) (a b c : G) : φ (sel3 s a b c) = sel3 s (φ a) (φ b) (φ c) := by
  unfold sel3; split
  · rfl
  · split <;> rfl

include hφ hz in
/-- **A map that keeps the addition commutes with an op's constraint sides.** -/
theorem opSideG_hom (κ : Bool → G) {w : Nat} (R : Nat → Nat → G) (A : Nat → G) (op : Arx.Op w) (s b : Nat) :
    φ (opSideG ad z κ R A op s b) =
      opSideG ad' z' (fun c => φ (κ c)) (fun r b => φ (R r b)) (fun b => φ (A b)) op s b := by
  cases op <;> simp only [opSideG] <;>
    simp only [sel3_hom φ, hφ, carryG_hom z z' φ hz, apply_ite φ, hz]

include hφ hz in
theorem regT_hom (κ : Bool → G) {w : Nat} (n : Nat) (ops : List (Arx.Op w)) (X : Nat → G)
    (pos : Nat → Nat → Nat) : ∀ o r b,
      φ (regT ad z κ n ops X pos o r b) = regT ad' z' (fun c => φ (κ c)) n ops (fun P => φ (X P)) pos o r b
  | 0, r, b => by simp only [regT, apply_ite φ, hz]
  | o + 1, r, b => by
    simp only [regT, apply_ite φ, opBitG_hom ad z ad' z' φ hφ hz]
    congr 1
    · congr 1; funext r' b'; exact regT_hom κ n ops X pos o r' b'
    · exact regT_hom κ n ops X pos o r b

end hom

/-! ## Over a field: sums and multiples -/

section field

variable {F : Type} [LawfulField F]

/-- Pointwise sum of two families. -/
def fAdd {α : Type} (f g : α → F) : α → F := fun a => add (f a) (g a)

theorem shBit_add (w : Nat) (R R' : Nat → F) (sh : Arx.Sh) (b : Nat) :
    shBit (zero : F) w (fun b => add (R b) (R' b)) sh b = add (shBit zero w R sh b) (shBit zero w R' sh b) := by
  cases sh <;> simp only [shBit] <;> (try split) <;> simp [add_zero]

theorem linFold_add (w : Nat) (R R' : Nat → Nat → F) (b : Nat) :
    ∀ (ts : List (Nat × Arx.Sh)) (a a' : F),
      linFold add zero w (fun r b => add (R r b) (R' r b)) b ts (add a a') =
        add (linFold add zero w R b ts a) (linFold add zero w R' b ts a')
  | [], _, _ => rfl
  | t :: ts, a, a' => by
    rw [linFold_cons, linFold_cons, linFold_cons, shBit_add, show add (add a a') (add (shBit zero w (R t.1) t.2 b) (shBit zero w (R' t.1) t.2 b))
      = add (add a (shBit zero w (R t.1) t.2 b)) (add a' (shBit zero w (R' t.1) t.2 b)) by field_alg]
    exact linFold_add w R R' b ts _ _

theorem carryG_add (A A' : Nat → F) (b : Nat) :
    carryG (zero : F) (fun b => add (A b) (A' b)) b = add (carryG zero A b) (carryG zero A' b) := by
  unfold carryG; split <;> simp [add_zero]

theorem ite_add (c : Prop) [Decidable c] (a a' : F) :
    (if c then add a a' else (zero : F)) = add (if c then a else zero) (if c then a' else zero) := by
  split <;> simp [add_zero]

/-- **An op's bits are additive** in the constants, the registers and the advice together. -/
theorem opBitG_add (κ κ' : Bool → F) {w : Nat} (R R' : Nat → Nat → F) (A A' : Nat → F) (op : Arx.Op w) (b : Nat) :
    opBitG add zero (fun c => add (κ c) (κ' c)) (fun r b => add (R r b) (R' r b)) (fun b => add (A b) (A' b)) op b =
      add (opBitG add zero κ R A op b) (opBitG add zero κ' R' A' op b) := by
  cases op with
  | lin c ts => exact linFold_add w R R' b ts _ _
  | andc i c => simp only [opBitG]; exact ite_add _ _ _
  | ltu i j =>
    simp only [opBitG]; split
    · field_alg
    · simp [add_zero]
  | sar i k => rfl
  | mul i j => rfl
  | mulhi i j => rfl
  | copy i => rfl
  | add i j => simp only [opBitG, carryG_add]; field_alg
  | addc i c => simp only [opBitG, carryG_add]; field_alg
  | andx i j k => simp only [opBitG]; field_alg
  | sub i j =>
    simp only [opBitG, carryG_add]
    split
    · field_alg
    · simp only [add_zero]; field_alg

theorem sel3_add (s : Nat) (a b c a' b' c' : F) :
    sel3 s (add a a') (add b b') (add c c') = add (sel3 s a b c) (sel3 s a' b' c') := by
  unfold sel3; split
  · rfl
  · split <;> rfl

/-- **An op's constraint sides are additive.** -/
theorem opSideG_add (κ κ' : Bool → F) {w : Nat} (R R' : Nat → Nat → F) (A A' : Nat → F) (op : Arx.Op w) (s b : Nat) :
    opSideG add zero (fun c => add (κ c) (κ' c)) (fun r b => add (R r b) (R' r b)) (fun b => add (A b) (A' b)) op s b =
      add (opSideG add zero κ R A op s b) (opSideG add zero κ' R' A' op s b) := by
  have hL : ∀ (κ κ' : Bool → F) (A A' : Nat → F),
      add (carryG zero (fun b => add (A b) (A' b)) b) (if b = 0 then add (κ true) (κ' true) else zero) =
        add (add (carryG zero A b) (if b = 0 then κ true else zero))
          (add (carryG zero A' b) (if b = 0 then κ' true else zero)) := by
    intro κ κ' A A'
    rw [carryG_add, ite_add]; field_alg
  cases op with
  | add i j => simp only [opSideG, carryG_add]; rw [← sel3_add]; congr 1 <;> field_alg
  | addc i c => simp only [opSideG, carryG_add]; rw [← sel3_add]; congr 1 <;> field_alg
  | sub i j => simp only [opSideG]; rw [hL, ← sel3_add]; congr 1 <;> field_alg
  | ltu i j => simp only [opSideG]; rw [hL, ← sel3_add]; congr 1 <;> field_alg
  | andx i j k => simp only [opSideG]; rw [← sel3_add]
  | copy i => simp only [opSideG]; rw [← sel3_add, add_zero]; congr 1; field_alg
  | lin c ts => simp only [opSideG, add_zero]
  | mul i j => simp only [opSideG, add_zero]
  | mulhi i j => simp only [opSideG, add_zero]
  | andc i c => simp only [opSideG, add_zero]
  | sar i k => simp only [opSideG, add_zero]

theorem regT_add (κ κ' : Bool → F) {w : Nat} (n : Nat) (ops : List (Arx.Op w)) (X X' : Nat → F)
    (pos : Nat → Nat → Nat) : ∀ o r b,
      regT add zero (fun c => add (κ c) (κ' c)) n ops (fun P => add (X P) (X' P)) pos o r b =
        add (regT add zero κ n ops X pos o r b) (regT add zero κ' n ops X' pos o r b)
  | 0, r, b => by simp only [regT]; split <;> simp [add_zero]
  | o + 1, r, b => by
    simp only [regT]
    split
    · rw [← opBitG_add]
      congr 1
      funext r' b'
      exact regT_add κ κ' n ops X X' pos o r' b'
    · exact regT_add κ κ' n ops X X' pos o r b

/-! ### Multiples, constants left out -/

theorem shBit_mul (c : F) (w : Nat) (R : Nat → F) (sh : Arx.Sh) (b : Nat) :
    shBit (zero : F) w (fun b => mul c (R b)) sh b = mul c (shBit zero w R sh b) := by
  cases sh <;> simp only [shBit] <;> (try split) <;> simp [mul_zero]

theorem linFold_mul (c : F) (w : Nat) (R : Nat → Nat → F) (b : Nat) :
    ∀ (ts : List (Nat × Arx.Sh)) (a : F),
      linFold add zero w (fun r b => mul c (R r b)) b ts (mul c a) = mul c (linFold add zero w R b ts a)
  | [], _ => rfl
  | t :: ts, a => by
    rw [linFold_cons, linFold_cons, shBit_mul, ← left_distrib]
    exact linFold_mul c w R b ts _

theorem carryG_mul (c : F) (A : Nat → F) (b : Nat) :
    carryG (zero : F) (fun b => mul c (A b)) b = mul c (carryG zero A b) := by
  unfold carryG; split <;> simp [mul_zero]

theorem ite_mul (p : Prop) [Decidable p] (c a : F) :
    (if p then mul c a else (zero : F)) = mul c (if p then a else zero) := by
  split <;> simp [mul_zero]

/-- The constant `zero` for every constant bit: the linear part. -/
def κ0 : Bool → F := fun _ => zero

/-- **An op's bits, constants left out, are homogeneous.** -/
theorem opBitG_mul (c : F) {w : Nat} (R : Nat → Nat → F) (A : Nat → F) (op : Arx.Op w) (b : Nat) :
    opBitG add zero κ0 (fun r b => mul c (R r b)) (fun b => mul c (A b)) op b =
      mul c (opBitG add zero κ0 R A op b) := by
  cases op with
  | lin c' ts =>
    have h := linFold_mul c w R b ts zero
    rw [mul_zero] at h
    exact h
  | andc i c' => simp only [opBitG]; exact ite_mul _ _ _
  | ltu i j => simp only [opBitG, κ0, ← ite_mul, add_zero]
  | sar i k => rfl
  | mul i j => rfl
  | mulhi i j => rfl
  | copy i => rfl
  | add i j => simp only [opBitG, carryG_mul]; field_alg
  | addc i c' => simp only [opBitG, carryG_mul, κ0]; field_alg
  | andx i j k => simp only [opBitG]; field_alg
  | sub i j =>
    simp only [opBitG, carryG_mul, κ0]
    rw [show (if b = 0 then (zero : F) else zero) = zero by split <;> rfl]
    field_alg

theorem sel3_mul (s : Nat) (c a b d : F) : sel3 s (mul c a) (mul c b) (mul c d) = mul c (sel3 s a b d) := by
  unfold sel3; split
  · rfl
  · split <;> rfl

theorem opSideG_mul (c : F) {w : Nat} (R : Nat → Nat → F) (A : Nat → F) (op : Arx.Op w) (s b : Nat) :
    opSideG add zero κ0 (fun r b => mul c (R r b)) (fun b => mul c (A b)) op s b =
      mul c (opSideG add zero κ0 R A op s b) := by
  have hL : add (carryG zero (fun b => mul c (A b)) b) (if b = 0 then (κ0 true : F) else zero) =
      mul c (add (carryG zero A b) (if b = 0 then κ0 true else zero)) := by
    simp only [κ0, carryG_mul]
    rw [show (if b = 0 then (zero : F) else zero) = zero by split <;> rfl, add_zero, add_zero]
  cases op with
  | add i j => simp only [opSideG, carryG_mul]; rw [← sel3_mul]; congr 1 <;> field_alg
  | addc i c' => simp only [opSideG, carryG_mul, κ0]; rw [← sel3_mul]; congr 1 <;> field_alg
  | sub i j => simp only [opSideG]; rw [hL, ← sel3_mul]; congr 1 <;> simp only [κ0] <;> field_alg
  | ltu i j => simp only [opSideG]; rw [hL, ← sel3_mul]; congr 1 <;> simp only [κ0] <;> field_alg
  | andx i j k => simp only [opSideG, sel3_mul]
  | copy i => simp only [opSideG]; rw [← sel3_mul, mul_zero, ← left_distrib]
  | lin c' ts => simp only [opSideG, mul_zero]
  | mul i j => simp only [opSideG, mul_zero]
  | mulhi i j => simp only [opSideG, mul_zero]
  | andc i c' => simp only [opSideG, mul_zero]
  | sar i k => simp only [opSideG, mul_zero]

theorem regT_mul (c : F) {w : Nat} (n : Nat) (ops : List (Arx.Op w)) (X : Nat → F)
    (pos : Nat → Nat → Nat) : ∀ o r b,
      regT add zero κ0 n ops (fun P => mul c (X P)) pos o r b = mul c (regT add zero κ0 n ops X pos o r b)
  | 0, r, b => by simp only [regT]; split <;> simp [mul_zero]
  | o + 1, r, b => by
    simp only [regT]
    split
    · rw [← opBitG_mul]
      congr 1
      funext r' b'
      exact regT_mul c n ops X pos o r' b'
    · exact regT_mul c n ops X pos o r b

end field

/-! ## Reads: an op reads earlier registers, bits below the width -/

section congr

variable {G : Type} (ad : G → G → G) (z : G) (κ : Bool → G)

theorem shBit_congr {w : Nat} (R R' : Nat → G) (hR : ∀ b, b < w → R b = R' b) (sh : Arx.Sh) {b : Nat}
    (hb : b < w) : shBit z w R sh b = shBit z w R' sh b := by
  cases sh with
  | id => exact hR b hb
  | rotr k => exact hR _ (Nat.mod_lt _ (by omega))
  | shr k => simp only [shBit]; split <;> first | exact hR _ (by omega) | rfl
  | shl k => simp only [shBit]; split <;> first | exact hR _ (by omega) | rfl

theorem linFold_congr {w m : Nat} (R R' : Nat → Nat → G) (hR : ∀ r, r < m → ∀ b, b < w → R r b = R' r b)
    {b : Nat} (hb : b < w) : ∀ (ts : List (Nat × Arx.Sh)), (∀ t ∈ ts, t.1 < m) → ∀ acc : G,
      linFold ad z w R b ts acc = linFold ad z w R' b ts acc
  | [], _, _ => rfl
  | t :: ts, h, acc => by
    rw [linFold_cons, linFold_cons, shBit_congr z _ _ (hR t.1 (h t (List.mem_cons_self ..))) t.2 hb]
    exact linFold_congr R R' hR hb ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) _

/-- **An op's bit reads the registers before it and bits below the width.** -/
theorem opBitG_congr {w m : Nat} (R R' : Nat → Nat → G) (A A' : Nat → G) (op : Arx.Op w)
    (hR : ∀ r, r < m → ∀ b, b < w → R r b = R' r b) (hA : op.advised = true → ∀ b, b < w → A b = A' b)
    (hwf : op.WF m) {b : Nat} (hb : b < w) : opBitG ad z κ R A op b = opBitG ad z κ R' A' op b := by
  have hc : op.advised = true → carryG z A b = carryG z A' b := fun h => by
    unfold carryG; split
    · rfl
    · exact hA h _ (by omega)
  cases op with
  | add i j => simp only [opBitG, Arx.Op.WF] at *; rw [hR i hwf.1 b hb, hR j hwf.2 b hb, hc rfl]
  | addc i c => simp only [opBitG, Arx.Op.WF] at *; rw [hR i hwf b hb, hc rfl]
  | lin c ts =>
    simp only [opBitG, Arx.Op.WF] at *
    exact linFold_congr ad z R R' hR hb ts (fun t ht => (hwf t ht).1) _
  | andx i j k => simp only [opBitG, Arx.Op.WF] at *; rw [hR k hwf.2.2 b hb, hA rfl b hb]
  | mul i j => exact hA rfl b hb
  | mulhi i j => exact hA rfl b hb
  | copy i => exact hA rfl b hb
  | sub i j => simp only [opBitG, Arx.Op.WF] at *; rw [hR i hwf.1 b hb, hR j hwf.2 b hb, hc rfl]
  | ltu i j => simp only [opBitG]; rw [hA rfl (w - 1) (by omega)]
  | andc i c => simp only [opBitG, Arx.Op.WF] at *; rw [hR i hwf b hb]
  | sar i k =>
    simp only [opBitG, Arx.Op.WF] at *
    exact hR i hwf.1 _ (by split <;> omega)

/-- An op's constraint sides read register and advice bits `b` and `b - 1` only. -/
theorem opSideG_congr {w : Nat} (R R' : Nat → Nat → G) (A A' : Nat → G) (op : Arx.Op w)
    (hR : ∀ r b, b < w → R r b = R' r b) (hA : ∀ b, b < w → A b = A' b) (s : Nat) {b : Nat} (hb : b < w) :
    opSideG ad z κ R A op s b = opSideG ad z κ R' A' op s b := by
  have hc : carryG z A b = carryG z A' b := by
    unfold carryG; split
    · rfl
    · exact hA _ (by omega)
  cases op <;> simp only [opSideG, hc, hA b hb, hR _ b hb]

end congr

/-! ## The program's semantics, bit by bit -/

section sem

variable {w : Nat}

/-- The `w`-bit word whose bit `b` is `f b`. -/
def wordOf (w : Nat) (f : Nat → Bool) : BitVec w := (BitVec.ofBoolListLE ((List.range w).map f)).setWidth w

theorem wordOf_bit (f : Nat → Bool) (b : Nat) : (wordOf w f).getLsbD b = (decide (b < w) && f b) := by
  unfold wordOf
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  by_cases hb : b < w
  · simp [hb]
  · simp [hb]

theorem sh_bit (sh : Arx.Sh) (x : BitVec w) (hs : sh.below w = true) {b : Nat} (hb : b < w) :
    (sh.eval x).getLsbD b = shBit false w x.getLsbD sh b := by
  cases sh with
  | id => rfl
  | rotr k =>
    have hk : k < w := by simpa [Arx.Sh.below] using hs
    simp only [Arx.Sh.eval, shBit]
    rw [BitVec.getLsbD_rotateRight_of_lt hk]
    split
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · rw [show (b + k) % w = b - (w - k) by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
      simp [hb]
  | shr k =>
    simp only [Arx.Sh.eval, shBit, BitVec.getLsbD_ushiftRight]
    split
    · rw [Nat.add_comm]
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  | shl k =>
    simp only [Arx.Sh.eval, shBit, BitVec.getLsbD_shiftLeft]
    by_cases h : k ≤ b
    · simp [hb, h, show ¬ b < k by omega]
    · simp [h, show b < k by omega]

theorem linVal_bit (vs : List (BitVec w)) {b : Nat} (hb : b < w) :
    ∀ (ts : List (Nat × Arx.Sh)), (∀ t ∈ ts, t.2.below w = true) → ∀ c : BitVec w,
      (ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) c).getLsbD b =
        linFold (· ^^ ·) false w (fun r b => (vs.getD r 0).getLsbD b) b ts (c.getLsbD b)
  | [], _, _ => rfl
  | t :: ts, h, c => by
    rw [List.foldl_cons, linFold_cons, linVal_bit vs hb ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      BitVec.getLsbD_xor, sh_bit _ _ (h t (List.mem_cons_self ..)) hb]

/-- **Bit `b` of `Arx.linOp` is `opBitG` over `Bool`.** -/
theorem linOp_bit (vs : List (BitVec w)) (a : BitVec w) (op : Arx.Op w) {m : Nat} (hwf : op.WF m)
    {b : Nat} (hb : b < w) :
    (Arx.linOp vs a op).getLsbD b =
      opBitG (· ^^ ·) false id (fun r b => (vs.getD r 0).getLsbD b) a.getLsbD op b := by
  cases op with
  | add i j =>
    simp only [Arx.linOp, opBitG, carryG, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases h0 : b = 0 <;> simp [h0, hb]
  | addc i c =>
    simp only [Arx.linOp, opBitG, carryG, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases h0 : b = 0 <;> simp [h0, hb]
  | lin c ts =>
    simp only [Arx.linOp, opBitG, Arx.linVal, Arx.Op.WF] at *
    exact linVal_bit vs hb ts (fun t ht => (hwf t ht).2) c
  | andx i j k => simp only [Arx.linOp, opBitG, BitVec.getLsbD_xor]
  | mul i j => rfl
  | mulhi i j => rfl
  | copy i => rfl
  | sub i j =>
    simp only [Arx.linOp, opBitG, carryG, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
      Arx.one_getLsbD]
    by_cases h0 : b = 0
    · subst h0; simp [hb]
    · simp [h0, hb]
  | ltu i j =>
    simp only [Arx.linOp, opBitG, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Arx.one_getLsbD]
    by_cases h0 : b = 0
    · subst h0; simp [hb]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [h0]
  | andc i c =>
    simp only [Arx.linOp, opBitG, BitVec.getLsbD_and]
    cases c.getLsbD b <;> simp
  | sar i k =>
    simp only [Arx.linOp, opBitG, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    split
    · simp [show ¬ w ≤ b by omega, show b + k < w by omega, Nat.add_comm]
    · simp [show ¬ w ≤ b by omega, show ¬ b + k < w by omega]

/-- The slot's input words: word `r < n` has bit `b` at `pos r b`. -/
def inW (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool) : List (BitVec w) :=
  (List.range p.inputs).map fun r => wordOf w fun b => x (pos r b)

/-- The slot's advice words: advice word `a` is slot word `n + a`. -/
def advW (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool) : List (BitVec w) :=
  (List.range p.adviceWords).map fun a => wordOf w fun b => x (pos (p.inputs + a) b)

/-- **Bit `b` of register `r`** on the slot `x`: `Arx.linOps` of the slot's inputs and advice,
the registers `Arx.Rel` constrains. -/
def regB (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool) (r b : Nat) : Bool :=
  ((Arx.linOps (inW p pos x) (advW p pos x) p.ops).getD r 0).getLsbD b

/-- Bit `b` of op `o`'s advice word on the slot. -/
def advB (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool) (o b : Nat) : Bool :=
  x (pos (p.inputs + advAt p.ops o) b)

/-- **Side `s` of op `o`'s constraint at bit `b`** on the slot `x`. -/
def sideB (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool) (o s b : Nat) : Bool :=
  opSideG (· ^^ ·) false id (regB p pos x) (advB p pos x o) (p.ops.getD o (.copy 0)) s b

/-- Side `s` of output `q`'s constraint `(0, 0, out_q ⊕ r_o)` at bit `b`. -/
def outB (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool) (q s b : Nat) : Bool :=
  sel3 s false false (x (pos (p.inputs + p.adviceWords + q) b) ^^ regB p pos x (p.outputs.getD q 0) b)

end sem

/-! ## The registers of the semantics are `regT` -/

section regs

variable {G : Type} (ad : G → G → G) (z : G) (κ : Bool → G) {w : Nat}

theorem regT_low (n : Nat) (ops : List (Arx.Op w)) (X : Nat → G) (pos : Nat → Nat → Nat) :
    ∀ o r b, r < n → regT ad z κ n ops X pos o r b = X (pos r b)
  | 0, r, b, h => by simp [regT, h]
  | o + 1, r, b, h => by
    simp only [regT, show r ≠ n + o by omega, ite_false]
    exact regT_low n ops X pos o r b h

theorem regT_high (n : Nat) (ops : List (Arx.Op w)) (X : Nat → G) (pos : Nat → Nat → Nat) :
    ∀ o r b, n + o ≤ r → regT ad z κ n ops X pos o r b = z
  | 0, r, b, h => by simp [regT, show ¬ r < n by omega]
  | o + 1, r, b, h => by
    simp only [regT, show r ≠ n + o by omega, ite_false]
    exact regT_high n ops X pos o r b (by omega)

/-- Later ops leave earlier registers as they are. -/
theorem regT_stable (n : Nat) (ops : List (Arx.Op w)) (X : Nat → G) (pos : Nat → Nat → Nat) (o : Nat) :
    ∀ k r b, r < n + o → regT ad z κ n ops X pos (o + k) r b = regT ad z κ n ops X pos o r b
  | 0, _, _, _ => rfl
  | k + 1, r, b, h => by
    rw [show o + (k + 1) = (o + k) + 1 by omega]
    simp only [regT, show r ≠ n + (o + k) by omega, ite_false]
    exact regT_stable n ops X pos o k r b h

end regs

theorem advAt_succ {w : Nat} (ops : List (Arx.Op w)) {o : Nat} (ho : o < ops.length) :
    advAt ops (o + 1) = advAt ops o + (if (ops.getD o (.copy 0)).advised then 1 else 0) := by
  unfold advAt
  rw [List.take_add_one, List.filter_append, List.length_append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some, Option.toList_some]
  cases h : ops[o].advised <;> simp [List.filter, h]

theorem advAt_le {w : Nat} (ops : List (Arx.Op w)) : ∀ {o o' : Nat}, o ≤ o' → advAt ops o ≤ advAt ops o' := by
  intro o o' h
  unfold advAt
  exact List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist_take_left h))

theorem advAt_length {w : Nat} (p : Arx.Prog w) : advAt p.ops p.ops.length = p.adviceWords := by
  simp [advAt, Arx.Prog.adviceWords]

theorem opsWF_get {w : Nat} : ∀ (ops : List (Arx.Op w)) (n : Nat), Arx.OpsWF n ops →
    ∀ o, o < ops.length → (ops.getD o (.copy 0)).WF (n + o)
  | [], _, _, o, h => absurd h (by simp)
  | op :: ops, n, h, 0, _ => by simpa using h.1
  | op :: ops, n, h, o + 1, ho => by
    have := opsWF_get ops (n + 1) h.2 o (by simpa using ho)
    rw [show n + (o + 1) = n + 1 + o by omega]
    simpa using this

section linops

variable {w : Nat} (p : Arx.Prog w) (pos : Nat → Nat → Nat) (x : Nat → Bool)

/-- The Boolean register table of the slot `x`. -/
abbrev regTB (o r b : Nat) : Bool := regT (· ^^ ·) false id p.inputs p.ops x pos o r b

theorem getD_append_lt (l l' : List (BitVec w)) {r : Nat} (h : r < l.length) : (l ++ l').getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_len (l : List (BitVec w)) (v : BitVec w) : (l ++ [v]).getD l.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

theorem advW_head (k : Nat) (hk : k < p.adviceWords) :
    ((advW p pos x).drop k).headD 0 = wordOf w fun b => x (pos (p.inputs + k) b) := by
  simp [advW, List.headD_eq_head?_getD, List.head?_drop, hk]

theorem linOps_bits (hwf : Arx.OpsWF p.inputs p.ops) :
    ∀ (rest : List (Arx.Op w)) (o : Nat) (vs adv : List (BitVec w)),
      p.ops.drop o = rest → vs.length = p.inputs + o →
      (∀ r, r < p.inputs + o → ∀ b, b < w → (vs.getD r 0).getLsbD b = regTB p pos x o r b) →
      adv = (advW p pos x).drop (advAt p.ops o) →
      ∀ r b, b < w → ((Arx.linOps vs adv rest).getD r 0).getLsbD b = regTB p pos x (o + rest.length) r b
  | [], o, vs, adv, _, hl, hv, _, r, b, hb => by
    simp only [Arx.linOps, List.length_nil, Nat.add_zero]
    by_cases hr : r < p.inputs + o
    · exact hv r hr b hb
    · rw [regTB, regT_high _ _ _ _ _ _ _ o r b (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      simp
  | op :: rest, o, vs, adv, hd, hl, hv, ha, r, b, hb => by
    have ho : o < p.ops.length := by
      rcases Nat.lt_or_ge o p.ops.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at hd
        cases hd
    have hop : p.ops.getD o (.copy 0) = op := by
      have := congrArg List.head? hd
      rw [List.head?_drop] at this
      simp only [List.head?_cons] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hrest : p.ops.drop (o + 1) = rest := by
      rw [← List.drop_drop, hd]; rfl
    have hwfo : op.WF (p.inputs + o) := hop ▸ opsWF_get p.ops p.inputs hwf o ho
    have hadv := advAt_succ p.ops ho
    rw [hop] at hadv
    rw [show o + (op :: rest).length = (o + 1) + rest.length by simp; omega]
    have hnew : ∀ (a : BitVec w), (op.advised = true → ∀ b, b < w → a.getLsbD b = x (pos (p.inputs + advAt p.ops o) b)) →
        ∀ r, r < p.inputs + (o + 1) → ∀ b, b < w →
          ((vs ++ [Arx.linOp vs a op]).getD r 0).getLsbD b = regTB p pos x (o + 1) r b := by
      intro a ha' r' hr' b' hb'
      by_cases hlt : r' < p.inputs + o
      · rw [getD_append_lt _ _ (by omega), hv r' hlt b' hb']
        simp only [regTB, regT, show r' ≠ p.inputs + o by omega, ite_false]
      · have hr'' : r' = vs.length := by omega
        rw [hr'', getD_append_len, linOp_bit vs a op hwfo hb']
        simp only [regTB, regT, show vs.length = p.inputs + o by omega, ite_true, hop]
        exact opBitG_congr _ _ _ _ _ _ _ op (fun r hr b hb => hv r hr b hb) ha' hwfo hb'
    unfold Arx.linOps
    split
    · rename_i hadvd
      have hk : advAt p.ops o < p.adviceWords := by
        have := advAt_le p.ops (show o + 1 ≤ p.ops.length by omega)
        rw [advAt_length, hadv] at this; simp only [hadvd, ite_true] at this; omega
      refine linOps_bits hwf rest (o + 1) _ _ hrest (by simp [hl]; omega) (hnew _ fun _ b hb => ?_) ?_ r b hb
      · rw [ha, advW_head p pos x _ hk, wordOf_bit]; simp [hb]
      · rw [ha, hadv]; simp only [hadvd, ite_true]; rw [List.tail_drop]
    · rename_i hadvd
      refine linOps_bits hwf rest (o + 1) _ _ hrest (by simp [hl]; omega) (hnew _ fun h => absurd h hadvd) ?_ r b hb
      rw [ha, hadv]; simp only [hadvd]; simp

/-- **The semantics' registers are `regT` over `Bool`**: bit `b < w` of every register of
`Arx.linOps` on the slot's words. -/
theorem regB_eq (hwf : p.WF) (r : Nat) {b : Nat} (hb : b < w) :
    regB p pos x r b = regTB p pos x p.ops.length r b := by
  have h := linOps_bits p pos x hwf.1 p.ops 0 (inW p pos x) (advW p pos x) (by simp) (by simp [inW])
    (fun r hr b hb => by
      rw [show regTB p pos x 0 r b = x (pos r b) by simp [regTB, regT, show r < p.inputs by omega]]
      have hw : (inW p pos x).getD r 0 = wordOf w fun b => x (pos r b) := by
        simp [inW, List.getD_eq_getElem?_getD, show r < p.inputs by omega]
      rw [hw, wordOf_bit]
      simp [hb])
    (by simp [advAt]) r b hb
  rwa [Nat.zero_add] at h

end linops

/-! ## Over `E`: the weighed sum of the constraints -/

section sums

variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}
open Dsig.Compiler.ArxSkipSound (one_add_one add_self)

variable {w : Nat} (p : Arx.Prog w) (pos : Nat → Nat → Nat)

/-- `a + γ b + γ² c`. -/
def tri (γ a b c : E) : E := add a (add (mul γ b) (mul (mul γ γ) c))

/-- Constraint `k`'s term `Σ_b base(k & 1, b) (A_b + γ B_b + γ² C_b)`, its sides `side i b`. -/
def kSum (base : Nat → Nat → E) (γ : E) (k : Nat) (side : Nat → Nat → E) : E :=
  sumTo (fun b => mul (base (k % 2) b) (tri γ (side 0 b) (side 1 b) (side 2 b))) w

/-- `Σ_k eq(s, k ≫ 1) Σ_b base(k & 1, b) (A_kb + γ B_kb + γ² C_kb)` over the constraints: the
advised ops (`k = advAt o`), then the outputs (`k = A + q`), the sides given as `side o i b` and
`out q i b`. -/
def fSum (base : Nat → Nat → E) (γ : E) (s : List E) (side out : Nat → Nat → Nat → E) : E :=
  add (sumTo (fun o => if (p.ops.getD o (.copy 0)).advised then
        mul (eqTab s (advAt p.ops o / 2)) (kSum (w := w) base γ (advAt p.ops o) (side o))
      else zero) p.ops.length)
    (sumTo (fun q => mul (eqTab s ((p.adviceWords + q) / 2)) (kSum (w := w) base γ (p.adviceWords + q) (out q)))
      p.outputs.length)

/-- The registers of a run over a slot of field values `X`, constants `κ`. -/
abbrev regTF (κ : Bool → E) (X : Nat → E) (r b : Nat) : E := regT add zero κ p.inputs p.ops X pos p.ops.length r b

/-- Op `o`'s constraint sides in that run. -/
def runSide (κ : Bool → E) (X : Nat → E) (o s b : Nat) : E :=
  opSideG add zero κ (regTF p pos κ X) (fun b => X (pos (p.inputs + advAt p.ops o) b)) (p.ops.getD o (.copy 0)) s b

/-- Output `q`'s constraint sides in that run. -/
def runOut (κ : Bool → E) (X : Nat → E) (q s b : Nat) : E :=
  sel3 s zero zero (add (X (pos (p.inputs + p.adviceWords + q) b)) (regTF p pos κ X (p.outputs.getD q 0) b))

/-- **`f` of the slot `x`**: the weighed constraint sides of the program on `x`, as field
elements. -/
def fOf (base : Nat → Nat → E) (γ : E) (s : List E) (x : Nat → Bool) : E :=
  fSum p base γ s (fun o i b => bitVal (sideB p pos x o i b)) (fun q i b => bitVal (outB p pos x q i b))

/-- **The weight of slot position `P`**: `f(δ_P) + f(0)` (`f(δ_P) - f(0)` in characteristic
two). -/
def Wt (base : Nat → Nat → E) (γ : E) (s : List E) (P : Nat) : E :=
  add (fOf p pos base γ s fun q => decide (q = P)) (fOf p pos base γ s fun _ => false)

/-- **The forward run over a slot of field values**, constants left out: what `ArxC.runSum`
computes at the slot `eq(ρ, ·)`. -/
def runF (base : Nat → Nat → E) (γ : E) (s : List E) (X : Nat → E) : E :=
  fSum p base γ s (runSide p pos κ0 X) (runOut p pos κ0 X)

variable (base : Nat → Nat → E) (γ : E) (s : List E)

theorem sumTo_mul_l (c : E) (f : Nat → E) : ∀ n, sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (mul_zero c).symm
  | n + 1 => by
    show add (sumTo (fun i => mul c (f i)) n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sumTo_mul_l c f n, left_distrib]

theorem kSum_congr (k : Nat) (side side' : Nat → Nat → E) (h : ∀ i b, b < w → side i b = side' i b) :
    kSum (w := w) base γ k side = kSum (w := w) base γ k side' :=
  sumTo_congr _ fun b hb => by rw [h 0 b hb, h 1 b hb, h 2 b hb]

theorem kSum_add (k : Nat) (side side' : Nat → Nat → E) :
    kSum (w := w) base γ k (fun i b => add (side i b) (side' i b)) =
      add (kSum (w := w) base γ k side) (kSum (w := w) base γ k side') := by
  unfold kSum
  rw [← sumTo_add]
  exact sumTo_congr _ fun b _ => by unfold tri; dsimp only; field_alg

theorem kSum_mul (k : Nat) (c : E) (side : Nat → Nat → E) :
    kSum (w := w) base γ k (fun i b => mul c (side i b)) = mul c (kSum (w := w) base γ k side) := by
  unfold kSum
  rw [← sumTo_mul_l]
  exact sumTo_congr _ fun b _ => by unfold tri; dsimp only; field_alg

theorem fSum_congr (side out side' out' : Nat → Nat → Nat → E)
    (h1 : ∀ o, o < p.ops.length → (p.ops.getD o (.copy 0)).advised = true → ∀ i b, b < w → side o i b = side' o i b)
    (h2 : ∀ q, q < p.outputs.length → ∀ i b, b < w → out q i b = out' q i b) :
    fSum p base γ s side out = fSum p base γ s side' out' := by
  unfold fSum
  congr 1
  · refine sumTo_congr _ fun o ho => ?_
    split
    · rename_i ha
      rw [kSum_congr base γ _ _ _ (h1 o ho ha)]
    · rfl
  · exact sumTo_congr _ fun q hq => by rw [kSum_congr base γ _ _ _ (h2 q hq)]

theorem fSum_add (side out side' out' : Nat → Nat → Nat → E) :
    fSum p base γ s (fun o i b => add (side o i b) (side' o i b)) (fun q i b => add (out q i b) (out' q i b)) =
      add (fSum p base γ s side out) (fSum p base γ s side' out') := by
  unfold fSum
  rw [show ∀ a b c d : E, add (add a b) (add c d) = add (add a c) (add b d) from fun a b c d => by field_alg,
    ← sumTo_add, ← sumTo_add]
  congr 1
  · refine sumTo_congr _ fun o _ => ?_
    split
    · rw [kSum_add, left_distrib]
    · rw [add_zero]
  · exact sumTo_congr _ fun q _ => by rw [kSum_add, left_distrib]

theorem fSum_mul (c : E) (side out : Nat → Nat → Nat → E) :
    fSum p base γ s (fun o i b => mul c (side o i b)) (fun q i b => mul c (out q i b)) =
      mul c (fSum p base γ s side out) := by
  unfold fSum
  rw [left_distrib c, ← sumTo_mul_l, ← sumTo_mul_l]
  congr 1
  · refine sumTo_congr _ fun o _ => ?_
    split
    · rw [kSum_mul]; field_alg
    · rw [mul_zero]
  · exact sumTo_congr _ fun q _ => by rw [kSum_mul]; field_alg

theorem bitVal_xor (a b : Bool) : (bitVal (a ^^ b) : E) = add (bitVal a) (bitVal b) := by
  cases a <;> cases b <;> simp [bitVal, add_zero, zero_add, one_add_one]

/-! ### The semantics' sides are the run's, constants included -/

theorem sideB_val (x : Nat → Bool) (hwf : p.WF) (o i : Nat) {b : Nat} (hb : b < w) :
    (bitVal (sideB p pos x o i b) : E) = runSide p pos bitVal (fun P => bitVal (x P)) o i b := by
  unfold sideB runSide
  rw [opSideG_hom (· ^^ ·) false add zero (bitVal : Bool → E) bitVal_xor rfl]
  refine opSideG_congr add zero _ _ _ _ _ _ (fun r b hb => ?_) (fun b _ => rfl) i hb
  rw [regB_eq p pos x hwf r hb]
  exact regT_hom (· ^^ ·) false add zero (bitVal : Bool → E) bitVal_xor rfl id p.inputs p.ops x pos _ r b

theorem outB_val (x : Nat → Bool) (hwf : p.WF) (q i : Nat) {b : Nat} (hb : b < w) :
    (bitVal (outB p pos x q i b) : E) = runOut p pos bitVal (fun P => bitVal (x P)) q i b := by
  unfold outB runOut
  rw [sel3_hom (bitVal : Bool → E), bitVal_xor, regB_eq p pos x hwf _ hb, regTB,
    regT_hom (· ^^ ·) false add zero (bitVal : Bool → E) bitVal_xor rfl id p.inputs p.ops x pos]
  rfl

/-! ### Constants and slot apart -/

theorem regTF_split (X : Nat → E) :
    regTF p pos bitVal X = fun r b => add (regTF p pos bitVal (fun _ => zero) r b) (regTF p pos κ0 X r b) := by
  have hκ : (fun c => add (bitVal c) (κ0 c) : Bool → E) = bitVal := funext fun c => add_zero _
  have hX : (fun P => add (zero : E) (X P)) = X := funext fun P => zero_add _
  funext r b
  have h := regT_add bitVal κ0 p.inputs p.ops (fun _ => zero) X pos p.ops.length r b
  rw [hκ, hX] at h
  exact h

theorem runSide_split (X : Nat → E) (o i b : Nat) :
    runSide p pos bitVal X o i b = add (runSide p pos bitVal (fun _ => zero) o i b) (runSide p pos κ0 X o i b) := by
  have hκ : (fun c => add (bitVal c) (κ0 c) : Bool → E) = bitVal := funext fun c => add_zero _
  unfold runSide
  rw [regTF_split]
  have h := opSideG_add bitVal κ0 (regTF p pos bitVal fun _ => zero) (regTF p pos κ0 X) (fun _ => (zero : E))
    (fun b => X (pos (p.inputs + advAt p.ops o) b)) (p.ops.getD o (.copy 0)) i b
  rw [hκ] at h
  simp only [zero_add] at h
  exact h

theorem runOut_split (X : Nat → E) (q i b : Nat) :
    runOut p pos bitVal X q i b = add (runOut p pos bitVal (fun _ => zero) q i b) (runOut p pos κ0 X q i b) := by
  unfold runOut sel3
  rw [regTF_split]
  dsimp only
  split
  · field_alg
  · split <;> field_alg

/-- **`f` is `f(0)` plus the run over the slot's bits as field elements.** -/
theorem fOf_split (hwf : p.WF) (x : Nat → Bool) :
    fOf p pos base γ s x = add (fOf p pos base γ s fun _ => false) (runF p pos base γ s fun P => bitVal (x P)) := by
  have e1 : fOf p pos base γ s x =
      fSum p base γ s (runSide p pos bitVal fun P => bitVal (x P)) (runOut p pos bitVal fun P => bitVal (x P)) :=
    fSum_congr p base γ s _ _ _ _ (fun o _ _ i b hb => sideB_val p pos x hwf o i hb)
      (fun q _ i b hb => outB_val p pos x hwf q i hb)
  have e0 : fOf p pos base γ s (fun _ => false) =
      fSum p base γ s (runSide p pos bitVal fun _ => zero) (runOut p pos bitVal fun _ => zero) :=
    fSum_congr p base γ s _ _ _ _ (fun o _ _ i b hb => sideB_val p pos _ hwf o i hb)
      (fun q _ i b hb => outB_val p pos _ hwf q i hb)
  rw [e1, e0, runF, ← fSum_add]
  exact fSum_congr p base γ s _ _ _ _ (fun o _ _ i b _ => runSide_split p pos _ o i b)
    (fun q _ i b _ => runOut_split p pos _ q i b)

/-! ### The run is linear in the slot -/

theorem runF_add (X X' : Nat → E) :
    runF p pos base γ s (fun P => add (X P) (X' P)) = add (runF p pos base γ s X) (runF p pos base γ s X') := by
  have hκ : (fun c => add (κ0 c) (κ0 c) : Bool → E) = κ0 := funext fun c => add_zero _
  have hR : regTF p pos κ0 (fun P => add (X P) (X' P)) = fun r b => add (regTF p pos κ0 X r b) (regTF p pos κ0 X' r b) := by
    funext r b
    have h := regT_add κ0 κ0 p.inputs p.ops X X' pos p.ops.length r b
    rw [hκ] at h
    exact h
  unfold runF
  rw [← fSum_add]
  refine fSum_congr p base γ s _ _ _ _ (fun o _ _ i b _ => ?_) (fun q _ i b _ => ?_)
  · unfold runSide
    rw [hR]
    have h := opSideG_add κ0 κ0 (regTF p pos κ0 X) (regTF p pos κ0 X') (fun b => X (pos (p.inputs + advAt p.ops o) b))
      (fun b => X' (pos (p.inputs + advAt p.ops o) b)) (p.ops.getD o (.copy 0)) i b
    rw [hκ] at h
    exact h
  · unfold runOut sel3
    rw [hR]
    dsimp only
    split
    · field_alg
    · split <;> field_alg

theorem runF_mul (c : E) (X : Nat → E) :
    runF p pos base γ s (fun P => mul c (X P)) = mul c (runF p pos base γ s X) := by
  have hR : regTF p pos κ0 (fun P => mul c (X P)) = fun r b => mul c (regTF p pos κ0 X r b) := by
    funext r b
    exact regT_mul c p.inputs p.ops X pos p.ops.length r b
  unfold runF
  rw [← fSum_mul]
  refine fSum_congr p base γ s _ _ _ _ (fun o _ _ i b _ => ?_) (fun q _ i b _ => ?_)
  · unfold runSide
    rw [hR]
    exact opSideG_mul c _ _ _ i b
  · unfold runOut sel3
    rw [hR]
    split
    · simp [mul_zero]
    · split
      · simp [mul_zero]
      · rw [left_distrib]

/-- **The run is linear**: over a slot that is a weighed sum of slots, it is the weighed sum of
the runs. -/
theorem runF_sum (c : Nat → E) (Y : Nat → Nat → E) : ∀ m,
    runF p pos base γ s (fun P => sumTo (fun j => mul (c j) (Y j P)) m) =
      sumTo (fun j => mul (c j) (runF p pos base γ s (Y j))) m
  | 0 => by
    show runF p pos base γ s (fun _ => zero) = zero
    have h := runF_mul p pos base γ s zero (fun _ => zero)
    simp only [zero_mul] at h
    exact h
  | m + 1 => by
    show runF p pos base γ s (fun P => add (sumTo (fun j => mul (c j) (Y j P)) m) (mul (c m) (Y m P))) =
      add (sumTo (fun j => mul (c j) (runF p pos base γ s (Y j))) m) (mul (c m) (runF p pos base γ s (Y m)))
    rw [runF_add, runF_mul, runF_sum c Y m]

/-- **The run at the slot `δ_P` is the weight `Wt P`.** -/
theorem Wt_eq (hwf : p.WF) (P : Nat) :
    Wt p pos base γ s P = runF p pos base γ s (fun Q => if Q = P then one else zero) := by
  unfold Wt
  rw [fOf_split p pos base γ s hwf, add_comm (fOf p pos base γ s _), add_assoc, add_self, add_zero]
  congr 1
  funext Q
  by_cases h : Q = P <;> simp [bitVal, h]

/-! ### Reads of the slot -/

theorem regT_congrX (κ : Bool → E) (X X' : Nat → E) (hwf : p.WF)
    (h : ∀ k b, k < p.inputs + p.adviceWords + p.outputs.length → b < w → X (pos k b) = X' (pos k b)) :
    ∀ o, o ≤ p.ops.length → ∀ r b, b < w →
      regT add zero κ p.inputs p.ops X pos o r b = regT add zero κ p.inputs p.ops X' pos o r b
  | 0, _, r, b, hb => by
    simp only [regT]
    split
    · exact h r b (by omega) hb
    · rfl
  | o + 1, ho, r, b, hb => by
    simp only [regT]
    split
    · refine opBitG_congr add zero κ _ _ _ _ _ (fun r _ b hb => regT_congrX κ X X' hwf h o (by omega) r b hb)
        (fun ha b hb => h _ b ?_ hb) (opsWF_get p.ops p.inputs hwf.1 o (by omega)) hb
      have := advAt_le p.ops (show o + 1 ≤ p.ops.length by omega)
      rw [advAt_length, advAt_succ p.ops (by omega)] at this
      simp only [ha, ite_true] at this
      omega
    · exact regT_congrX κ X X' hwf h o (by omega) r b hb

theorem runF_congr (X X' : Nat → E) (hwf : p.WF)
    (h : ∀ k b, k < p.inputs + p.adviceWords + p.outputs.length → b < w → X (pos k b) = X' (pos k b)) :
    runF p pos base γ s X = runF p pos base γ s X' := by
  have hR : ∀ r b, b < w → regTF p pos κ0 X r b = regTF p pos κ0 X' r b :=
    fun r b hb => regT_congrX p pos κ0 X X' hwf h _ (Nat.le_refl _) r b hb
  refine fSum_congr p base γ s _ _ _ _ (fun o ho ha i b hb => ?_) (fun q hq i b hb => ?_)
  · refine opSideG_congr add zero κ0 _ _ _ _ _ hR (fun b hb => h _ b ?_ hb) i hb
    have := advAt_le p.ops (show o + 1 ≤ p.ops.length by omega)
    rw [advAt_length, advAt_succ p.ops ho] at this
    simp only [ha, ite_true] at this
    omega
  · unfold runOut
    rw [h _ b (by omega) hb, hR _ b hb]

theorem sumTo_delta (c : Nat → E) (P : Nat) : ∀ m,
    sumTo (fun j => mul (c j) (if P = j then one else zero)) m = if P < m then c P else zero
  | 0 => by simp [sumTo]
  | m + 1 => by
    show add (sumTo (fun j => mul (c j) (if P = j then one else zero)) m) (mul (c m) (if P = m then one else zero)) = _
    rw [sumTo_delta c P m]
    by_cases h : P = m
    · subst h; simp [mul_one, zero_add]
    · have h' : (P < m + 1) = (P < m) := by apply propext; omega
      simp only [h, ite_false, mul_zero, add_zero, h']

/-- **`f` is affine in the slot's bits**: for a slot `x` and positions `pos` that put every
word bit the program reads among the first `B` positions,
`f(x) = f(0) + Σ_{P < B} x_P Wt(P)`. -/
theorem fOf_affine (hwf : p.WF) (B : Nat)
    (hpos : ∀ k b, k < p.inputs + p.adviceWords + p.outputs.length → b < w → pos k b < B) (x : Nat → Bool) :
    fOf p pos base γ s x =
      add (fOf p pos base γ s fun _ => false) (sumTo (fun P => mul (bitVal (x P)) (Wt p pos base γ s P)) B) := by
  rw [fOf_split p pos base γ s hwf]
  congr 1
  rw [runF_congr p pos base γ s _ (fun P => sumTo (fun j => mul (bitVal (x j)) (if P = j then one else zero)) B) hwf
    (fun k b hk hb => by rw [sumTo_delta]; simp [hpos k b hk hb]), runF_sum]
  exact sumTo_congr _ fun j _ => by rw [Wt_eq p pos base γ s hwf]

end sums

#assert_std_axioms opBitG_hom opSideG_hom regT_hom opBitG_add opSideG_add regT_add opBitG_mul opSideG_mul regT_mul
  opBitG_congr opSideG_congr sh_bit linOp_bit regT_low regT_high regT_stable advAt_succ advAt_le opsWF_get
  linOps_bits regB_eq fSum_add fSum_mul sideB_val outB_val fOf_split runF_add runF_mul runF_sum Wt_eq
  regT_congrX runF_congr sumTo_delta fOf_affine

end Dsig.Verifier.ArxCSlots
