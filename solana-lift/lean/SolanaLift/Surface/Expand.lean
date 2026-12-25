-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Ir

/-!
# Checked arithmetic and 128-bit quotients as instructions

`T.expand` puts code in the place of the instructions the machine does not have. Which code is chosen for a product or
a quotient is up to a `Plan`, made from what an analysis knows of the operands (`Facts`). A plan is not believed: each
one tests what it takes for granted and goes on to a form that is right for all operands where the test fails, and the
optimizer removes the tests whose outcome it can prove.

The quotient of a 128-bit product (`wide`) has two forms. With `a ≤ d < 2 ^ 59` (`wideLow`), `a / d` is scaled so that
the denominator is just under `2 ^ 62`; one division by its upper half for each half of `b` estimates the quotient from
below, wrong by less than 32; and `a * b - q * d`, which then is a word, divided by `d` is the correction. There is no
branch in it. With `d ≥ 2 ^ 59` (`wideHigh`) it is the schoolbook division in base `2 ^ 32`.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

inductive Plan where
  /-- `a ≤ A` and `b ≤ B`, whose product is a word: one multiplication and one division. -/
  | fit (A B : Nat)
  /-- `A ≥ a`, `L ≤ d ≤ H`, `b ≤ B`, `H * B` a word: `a / d * b + a % d * b / d`. -/
  | split (A B L H : Nat)
  /-- `a ≤ d ≤ H` and `b ≤ B`: the remainder of `b` in two digits of `s` bits. -/
  | digits (s B H : Nat)
  /-- `d = s * s`, `a ≤ A`, `b ≤ B`: both operands in base `s`. -/
  | root (s A B : Nat)
  /-- The plan for `b * a`. -/
  | swap (p : Plan)
  /-- What follows the quotient goes to each end of its code, where more is known: for another one with the same denominator. -/
  | copy (p : Plan)
  | wide
  deriving Repr, DecidableEq, Inhabited

abbrev c64 (n : Nat) : Opd := .k (.ofNat n)

section
variable (n : Nat) (r : Round) (x : Var) (a b d : Opd)

/-- `a ≤ d < 2 ^ 59`. Each line makes the next variable. -/
def wideLow : T :=
  let v (i : Nat) : Opd := .v (n + i)
  .seq [.bin (n + 0) .mul a b, .mov (n + 1) (c64 (2 ^ 62 - 1)), .bin (n + 2) .div (v 1) d, .bin (n + 3) .mul (v 2) d, .bin (n + 4) .mul (v 2) a,
    .bin (n + 5) .rsh (v 3) (c64 30), .bin (n + 6) .add (v 5) (c64 1), .bin (n + 7) .rsh (v 4) (c64 30), .bin (n + 8) .rsh b (c64 32),
    .bin (n + 9) .mul (v 4) (v 8), .bin (n + 10) .mul (v 7) (v 8), .bin (n + 11) .div (v 10) (v 6), .bin (n + 12) .mul (v 11) (v 3),
    .bin (n + 13) .sub (v 9) (v 12), .bin (n + 14) .div (v 13) (v 6), .bin (n + 15) .lsh (v 14) (c64 2),
    .bin (n + 16) .lo32 b (c64 0), .bin (n + 17) .mul (v 7) (v 16), .bin (n + 18) .div (v 17) (v 6),
    .bin (n + 19) .lsh (v 11) (c64 32), .bin (n + 20) .add (v 19) (v 15), .bin (n + 21) .add (v 20) (v 18),
    .bin (n + 22) .mul (v 21) d, .bin (n + 23) .sub (v 0) (v 22)] <|
  match r with
    | .down => .seq [.bin (n + 24) .div (v 23) d, .bin x .add (v 21) (v 24)] (.jmp 0)
    | .up => .seq [.bin (n + 24) .add (v 23) d, .bin (n + 25) .sub (v 24) (c64 1), .bin (n + 26) .div (v 25) d, .bin x .add (v 21) (v 26)] (.jmp 0)

/-- One digit: `h` the remainder so far, `t` the digit times the low half of the denominator `D`. The digit in `q` is
too large by at most two; goes on at label 0 with the right one, and `h` the remainder and `t`. -/
def fixDigit (h t q D : Var) : T :=
  .ite ⟨.ge, .v h, .v t⟩ (.jmp 0) <| .seq [.bin q .sub (.v q) (c64 1), .bin h .add (.v h) (.v D)] <|
    .ite ⟨.lt, .v h, .v D⟩ (.jmp 0) <| .ite ⟨.ge, .v h, .v t⟩ (.jmp 0) <|
      .seq [.bin q .sub (.v q) (c64 1), .bin h .add (.v h) (.v D)] (.jmp 0)

/-- The two digits are in `n + 21` and `n + 28`. -/
def highLast : T :=
  let v (i : Nat) : Opd := .v (n + i)
  .ins (.bin (n + 34) .lsh (v 21) (c64 32)) <|
    match r with
    | .down => .ins (.bin x .add (v 34) (v 28)) (.jmp 0)
    | .up => .ins (.bin (n + 35) .add (v 34) (v 28)) <|
      .ite ⟨.eq, v 32, v 33⟩ (.ins (.mov x (v 35)) (.jmp 0)) (.ins (.bin x .add (v 35) (c64 1)) (.jmp 0))

/-- The first digit is in `n + 21`, and `n + 25` is the remainder and `n + 26`. -/
def highSecond : T :=
  let v (i : Nat) : Opd := .v (n + i)
  .seq [.bin (n + 27) .sub (v 25) (v 26), .bin (n + 28) .div (v 27) (v 19), .bin (n + 29) .mod (v 27) (v 19), .bin (n + 30) .lsh (v 29) (c64 32),
      .bin (n + 31) .lo32 (v 4) (c64 0), .bin (n + 32) .add (v 30) (v 31), .bin (n + 33) .mul (v 28) (v 20)] <|
    .join (highLast n r x) (fixDigit (n + 32) (n + 33) (n + 28) (n + 2))

/-- The upper word is in `n + 16` and `n + 14`, the lower in `n + 4`, the scaled denominator in `n + 2`. -/
def highFirst : T :=
  let v (i : Nat) : Opd := .v (n + i)
  .seq [.bin (n + 17) .rsh (v 14) (c64 32), .bin (n + 18) .add (v 16) (v 17), .bin (n + 19) .rsh (v 2) (c64 32), .bin (n + 20) .lo32 (v 2) (c64 0),
      .bin (n + 21) .div (v 18) (v 19), .bin (n + 22) .mod (v 18) (v 19), .bin (n + 23) .lsh (v 22) (c64 32),
      .bin (n + 24) .rsh (v 4) (c64 32), .bin (n + 25) .add (v 23) (v 24), .bin (n + 26) .mul (v 21) (v 20)] <|
    .join (highSecond n r x) (fixDigit (n + 25) (n + 26) (n + 21) (n + 2))

/-- `a ≤ d`: the product with the scaled `a`, and its division. -/
def wideHigh : T :=
  let v (i : Nat) : Opd := .v (n + i)
  .seq [.mov (n + 0) (c64 (2 ^ 64 - 1)), .bin (n + 1) .div (v 0) d, .bin (n + 2) .mul (v 1) d, .bin (n + 3) .mul (v 1) a,
    .bin (n + 4) .mul (v 3) b, .bin (n + 5) .lo32 (v 3) (c64 0), .bin (n + 6) .rsh (v 3) (c64 32),
    .bin (n + 7) .lo32 b (c64 0), .bin (n + 8) .mul (v 5) (v 7), .bin (n + 9) .rsh (v 8) (c64 32), .bin (n + 10) .mul (v 7) (v 6),
    .bin (n + 11) .add (v 9) (v 10), .bin (n + 12) .rsh b (c64 32), .bin (n + 13) .mul (v 5) (v 12), .bin (n + 14) .add (v 11) (v 13),
    .bin (n + 15) .mul (v 6) (v 12)] <|
  .join (highFirst n r x)
    (.ite ⟨.ge, v 14, v 13⟩ (.ins (.mov (n + 16) (v 15)) (.jmp 0)) (.ins (.bin (n + 16) .add (v 15) (c64 (2 ^ 32))) (.jmp 0)))

/-- `a ≤ d`. -/
def wideLe : T :=
  .ins (.mov n (c64 (2 ^ 59))) (.ite ⟨.ge, d, .v n⟩ (wideHigh (n + 1) r x a b d) (wideLow (n + 38) r x a b d))

/-- `t`, and then that `x` is at most `a`. -/
def sureLe (x : Var) (a : Opd) (t : T) : T := if a = .v x then t else t.graft (.sure ⟨.le, .v x, a⟩ (.jmp 0)) 0

/-- All operands. Where `a > d` the quotient `a / d` is split off, and the rest is `wideLe`. -/
def wideAny : T :=
  .ite ⟨.eq, d, c64 0⟩ (.fail 1) <|
  .ite ⟨.le, a, d⟩ (sureLe x b (wideLe n r x a b d)) <|
  .ite ⟨.le, b, d⟩ (sureLe x a (wideLe (n + 65) r x b a d)) <|
  .seq [.bin (n + 130) .div a d, .bin (n + 131) .mul (.v (n + 130)) b, .bin (n + 132) .div (.v (n + 131)) (.v (n + 130))] <|
  .ite ⟨.ne, .v (n + 132), b⟩ (.fail 1) <|
  .ins (.bin (n + 133) .mod a d) <|
  .join (.ins (.bin (n + 135) .add (.v (n + 134)) (.v (n + 131)))
      (.ite ⟨.lt, .v (n + 135), .v (n + 131)⟩ (.fail 1) (.ins (.mov x (.v (n + 135))) (.jmp 0))))
    (wideLe (n + 136) r (n + 134) (.v (n + 133)) b d)

def Plan.code : Plan → Opd → Opd → T
  | .swap p, a, b => p.code b a
  | .copy p, a, b => p.code a b
  | .wide, a, b => wideAny n r x a b d
  | .fit A B, a, b =>
    if A < 2 ^ 64 ∧ B < 2 ^ 64 ∧ A * B < 2 ^ 64 then
      .ite ⟨.eq, d, c64 0⟩ (.fail 1) <|
      .ite ⟨.gt, a, c64 A⟩ (wideAny (n + 16) r x a b d) <| .ite ⟨.gt, b, c64 B⟩ (wideAny (n + 16) r x a b d) <|
      .ins (.bin (n + 0) .mul a b) <|
      match r with
      | .down => .ins (.bin x .div (.v (n + 0)) d) (.jmp 0)
      | .up => .seq [.bin (n + 1) .mod (.v (n + 0)) d, .bin (n + 2) .div (.v (n + 0)) d] <|
          .ite ⟨.eq, .v (n + 1), c64 0⟩ (.ins (.mov x (.v (n + 2))) (.jmp 0)) (.ins (.bin x .add (.v (n + 2)) (c64 1)) (.jmp 0))
    else wideAny n r x a b d
  | .split A B L H, a, b =>
    if 0 < L ∧ L ≤ H ∧ A < 2 ^ 64 ∧ B < 2 ^ 64 ∧ H < 2 ^ 64 ∧ H * B + H < 2 ^ 64 ∧ (A * B + (L - 1)) / L < 2 ^ 64 then
      .ite ⟨.lt, d, c64 L⟩ (wideAny (n + 16) r x a b d) <| .ite ⟨.gt, d, c64 H⟩ (wideAny (n + 16) r x a b d) <|
      .ite ⟨.gt, a, c64 A⟩ (wideAny (n + 16) r x a b d) <| .ite ⟨.gt, b, c64 B⟩ (wideAny (n + 16) r x a b d) <|
      .seq [.bin (n + 0) .div a d, .bin (n + 1) .mod a d, .bin (n + 2) .mul (.v (n + 0)) b, .bin (n + 3) .mul (.v (n + 1)) b] <|
      match r with
        | .down => .seq [.bin (n + 4) .div (.v (n + 3)) d, .bin x .add (.v (n + 2)) (.v (n + 4))] (.sure ⟨.le, .v x, c64 ((A * B + (L - 1)) / L)⟩ (.jmp 0))
        | .up => .seq [.bin (n + 4) .sub d (c64 1), .bin (n + 5) .add (.v (n + 3)) (.v (n + 4)), .bin (n + 6) .div (.v (n + 5)) d,
            .bin x .add (.v (n + 2)) (.v (n + 6))] (.sure ⟨.le, .v x, c64 ((A * B + (L - 1)) / L)⟩ (.jmp 0))
    else wideAny n r x a b d
  | .digits s B H, a, b =>
    if 0 < s ∧ s < 32 ∧ B < 2 ^ 64 ∧ H < 2 ^ 63 ∧ H * 2 ^ s * 2 < 2 ^ 64 ∧ H / 2 ^ s * H < 2 ^ 64 then
      .ite ⟨.eq, d, c64 0⟩ (.fail 1) <|
      .ite ⟨.gt, a, d⟩ (wideAny (n + 16) r x a b d) <| .ite ⟨.gt, d, c64 H⟩ (wideAny (n + 16) r x a b d) <|
      .seq [.bin (n + 0) .div b d, .bin (n + 1) .mod b d, .bin (n + 2) .mul (.v (n + 0)) a,
        .bin (n + 3) .rsh (.v (n + 1)) (c64 s), .bin (n + 4) .mul (.v (n + 3)) a,
        .bin (n + 5) .and (.v (n + 1)) (c64 (2 ^ s - 1)), .bin (n + 6) .mul (.v (n + 5)) a,
        .bin (n + 7) .div (.v (n + 4)) d, .bin (n + 8) .mod (.v (n + 4)) d, .bin (n + 9) .lsh (.v (n + 8)) (c64 s),
        .bin (n + 10) .add (.v (n + 9)) (.v (n + 6))] <|
      match r with
        | .down => .seq [.bin (n + 11) .div (.v (n + 10)) d, .bin (n + 12) .lsh (.v (n + 7)) (c64 s), .bin (n + 13) .add (.v (n + 12)) (.v (n + 11)),
            .bin x .add (.v (n + 2)) (.v (n + 13))] (sureLe x b (.jmp 0))
        | .up => .seq [.bin (n + 11) .add (.v (n + 10)) d, .bin (n + 12) .sub (.v (n + 11)) (c64 1), .bin (n + 13) .div (.v (n + 12)) d,
            .bin (n + 14) .lsh (.v (n + 7)) (c64 s), .bin (n + 15) .add (.v (n + 14)) (.v (n + 13)),
            .bin x .add (.v (n + 2)) (.v (n + 15))] (sureLe x b (.jmp 0))
    else wideAny n r x a b d
  | .root s A B, a, b =>
    if 0 < s ∧ s < 2 ^ 32 ∧ A < 2 ^ 64 ∧ B < 2 ^ 64 ∧ A / s * s + s * (B / s) + s + s < 2 ^ 64 ∧ (A * B + (s * s - 1)) / (s * s) < 2 ^ 64 then
      .ite ⟨.ne, d, c64 (s * s)⟩ (wideAny (n + 16) r x a b d) <|
      .ite ⟨.gt, a, c64 A⟩ (wideAny (n + 16) r x a b d) <| .ite ⟨.gt, b, c64 B⟩ (wideAny (n + 16) r x a b d) <|
      .seq [.bin (n + 0) .mod a (c64 s), .bin (n + 1) .mod b (c64 s), .bin (n + 2) .div a (c64 s), .bin (n + 3) .div b (c64 s),
        .bin (n + 4) .mul (.v (n + 0)) (.v (n + 1))] <|
      match r with
        | .down => .seq [.bin (n + 5) .div (.v (n + 4)) (c64 s), .bin (n + 6) .mul (.v (n + 0)) (.v (n + 3)), .bin (n + 7) .add (.v (n + 5)) (.v (n + 6)),
            .bin (n + 8) .mul (.v (n + 1)) (.v (n + 2)), .bin (n + 9) .add (.v (n + 7)) (.v (n + 8)), .bin (n + 10) .div (.v (n + 9)) (c64 s),
            .bin (n + 11) .mul (.v (n + 2)) (.v (n + 3)), .bin x .add (.v (n + 11)) (.v (n + 10))] (.sure ⟨.le, .v x, c64 (A * B / (s * s))⟩ (.jmp 0))
        | .up => .seq [.bin (n + 5) .add (.v (n + 4)) (c64 (s - 1)), .bin (n + 6) .div (.v (n + 5)) (c64 s), .bin (n + 7) .mul (.v (n + 0)) (.v (n + 3)),
            .bin (n + 8) .add (.v (n + 6)) (.v (n + 7)), .bin (n + 9) .mul (.v (n + 1)) (.v (n + 2)), .bin (n + 10) .add (.v (n + 8)) (.v (n + 9)),
            .bin (n + 11) .add (.v (n + 10)) (c64 (s - 1)), .bin (n + 12) .div (.v (n + 11)) (c64 s),
            .bin (n + 13) .mul (.v (n + 2)) (.v (n + 3)), .bin x .add (.v (n + 13)) (.v (n + 12))] (.sure ⟨.le, .v x, c64 ((A * B + (s * s - 1)) / (s * s))⟩ (.jmp 0))
    else wideAny n r x a b d

/-- The product, when it is a word. -/
def mulCode : Plan → T
  | .fit A B =>
    if A < 2 ^ 64 ∧ B < 2 ^ 64 ∧ A * B < 2 ^ 64 then
      .ite ⟨.gt, a, c64 A⟩ gen <| .ite ⟨.gt, b, c64 B⟩ gen <| .ins (.bin x .mul a b) (.jmp 0)
    else gen
  | _ => gen
where gen : T :=
  .ite ⟨.eq, a, c64 0⟩ (.ins (.mov x (c64 0)) (.jmp 0)) <|
  .seq [.bin n .mul a b, .bin (n + 1) .div (.v n) a] <|
  .ite ⟨.ne, .v (n + 1), b⟩ (.fail 1) (.ins (.mov x (.v n)) (.jmp 0))

end

/-- How many variables the code of one instruction takes. -/
abbrev temps : Nat := 220

/-- `plan i` is for the `i`-th product or quotient, in the order of this function: what a label is for comes after the
code that jumps to it. New variables are from `n` on. -/
def T.expand (plan : Nat → Plan) : T → Nat → Nat → T × Nat × Nat
  | .ins i k, n, p => match i with
    | .addc x a b =>
      let (k', n', p') := k.expand plan (n + 1) p
      (.ins (.bin n .add a b) (.ite ⟨.lt, .v n, a⟩ (.fail 1) (.ins (.mov x (.v n)) k')), n', p')
    | .subc x a b =>
      let (k', n', p') := k.expand plan n p
      (.ite ⟨.lt, a, b⟩ (.fail 1) (.ins (.bin x .sub a b) k'), n', p')
    | .mulc x a b =>
      let (k', n', p') := k.expand plan (n + temps) (p + 1)
      (.join k' (mulCode n x a b (plan p)), n', p')
    | .md r x a b d =>
      let (k', n', p') := k.expand plan (n + temps) (p + 1)
      let c := (plan p).code n r x d a b
      (match plan p with
        | .copy _ => c.graft k' 0
        | _ => .join k' c, n', p')
    | .bin x .div a b =>
      let (k', n', p') := k.expand plan n p
      (.ite ⟨.eq, b, c64 0⟩ (.fail 1) (.ins (.bin x .div a b) k'), n', p')
    | .bin x .mod a b =>
      let (k', n', p') := k.expand plan n p
      (.ite ⟨.eq, b, c64 0⟩ (.fail 1) (.ins (.bin x .mod a b) k'), n', p')
    | i => let (k', n', p') := k.expand plan n p; (.ins i k', n', p')
  | .ite c t e, n, p =>
    let (t', n, p) := t.expand plan n p
    let (e', n, p) := e.expand plan n p
    (.ite c t' e', n, p)
  | .join b k, n, p =>
    let (k', n, p) := k.expand plan n p
    let (b', n, p) := b.expand plan n p
    (.join b' k', n, p)
  | .loop b, n, p => let (b', n, p) := b.expand plan n p; (.loop b', n, p)
  | .sure c k, n, p => let (k', n, p) := k.expand plan n p; (.sure c k', n, p)
  | t, n, p => (t, n, p)

end SolanaLift.Surface
