/-!
# `Dsig.Compiler.Arx` — straight-line add-rotate-xor programs and the relation their coprocessor enforces

A `Prog w` is a straight-line program over `w`-bit registers (`w = 32` for BLAKE3 and SHA-256,
`w = 64` for SHA-512 and lifted RISC-V code): addition modulo `2^w` of two registers or of a
register and a constant, subtraction, the unsigned comparison `r_i < r_j` as a word `0` or `1`, a
constant XOR rotated and shifted registers, `(r_i ∧ r_j) ⊕ r_k`, `r_i ∧ c` for a constant `c`, an
arithmetic shift right, the low and the high word of an integer product `r_i * r_j`, and a copy of
a register into a committed word. Registers
`0 .. inputs - 1` are the inputs, and op `n` writes register `inputs + n`. `Prog.eval` is what the
program computes.

## What is committed, and the relation

The `dsig-slab` coprocessor `ArxCo` (`dsig_slab::arx`) proves many instances of one program at
once. Per instance it commits the input words, one **advice** word per addition, subtraction and
comparison (its carries: bit `b` is the carry out of bit `b`) and per AND (its value `r_i ∧ r_j`),
and the output words; it
commits no other register. A `mul`, `mulhi` or `copy` op's advice word is its register's value.
Given the advice, every register is a `GF(2)`-affine function of the inputs and the advice
(`linOps`): a sum is `x ⊕ y ⊕ (c ≪ 1)`, a difference `x ⊕ ¬y ⊕ (c ≪ 1) ⊕ 1`, a comparison
`(c ≫ (w - 1)) ⊕ 1`, an AND-XOR is `z ⊕ r_k`, a product word or a copy is its advice word; `r_i ∧ c`
and the arithmetic shift are linear in `r_i`. Every advised op has one relation on the committed
words (`opOk`):

* addition `x + y` with carry word `c`, `L = c ≪ 1`: `(x ⊕ L) ∧ (y ⊕ L) = c ⊕ L` on every bit
  (`c_b = maj(x_b, y_b, c_{b-1})`, Binius64's carry constraint);
* subtraction `x - y` and comparison `x < y`, both the sum `x + ¬y + 1` with carry word `c`,
  `L = (c ≪ 1) ⊕ 1` (`carry1Ok`): `(x ⊕ L) ∧ (¬y ⊕ L) = c ⊕ L`. The difference is that sum
  (`carry1Ok_sub`); `x < y` exactly when the top carry is zero (`carry1Ok_ltu`, from
  `BitVec.ult_eq_not_carry`);
* AND with value word `z`: `x ∧ y = z`;
* copy with word `z`: `z = x` (`ArxCo` checks it as it checks an output: `0 ∧ 0 = z ⊕ x`);
* `mul i j` with word `lo`: `lo = x * y` modulo `2^w`; `mulhi i j` with word `hi`: `hi` is the high
  word of `x * y`. `ArxCo` does not check these: a `mul i j` is followed by `mulhi i j`, and the
  integer multiplier `dsig_slab::intmul::IntMulCo` proves, on the same segment, one row
  `x * y = lo + 2^w hi` over the integers per pair (Lean `Dsig.Spine.IntMulExponent.row_exact`);
  `mulPair_ok` turns that row into both ops' `opOk`. The multiplier reads whole committed words,
  so `x` and `y` are inputs or the registers of `mul`, `mulhi` or `copy` ops;

and that each output word equals its register's affine form. `Rel p inp adv out` is exactly this.
The verifier never forms the affine forms: it moves its claim's weights backwards through the
program (a transpose, as the Keccak coprocessor does with `theta ∘ rho ∘ pi`).

`rel_sound`: every `(inp, adv, out)` in the relation has `out = p.eval inp`. So a consumer that
used a row-by-row circuit for the same computation keeps its theorem: replace the rows' soundness
lemma by `rel_sound` and the program's own evaluation theorem (`Sha512Arx.prog_eval`,
`PanZk.Solana.Blake3Arx.prog_eval`, ...). `honest_rel`: the advice `advice p inp` and the outputs
`p.eval inp` are in the relation, so every input has a satisfying assignment.

## Encoding (`ARXP` v1), as `dsig_slab::arx::ArxProgram::from_bytes` reads it

Little-endian: `"ARXP"`, `u32 1`, `u32 w`, `u32 inputs`, `u32 ops`, `u32 outputs`; then each op as
a `u8` tag and its fields (`0 add i j`, `1 addc i c` with `c` a `u64`, `2 lin c n (reg, sh, k)^n` with `c` a `u64`
with `sh` `0 id | 1 rotr | 2 shr | 3 shl` and `k` a `u8`, `3 andx i j k`, `4 mul i j`,
`5 mulhi i j`, `6 copy i`, `7 sub i j`, `8 ltu i j`, `9 andc i c` with `c` a `u64`, `10 sar i k`;
registers and `k` `u32`), then
the output registers as `u32`s.
-/

namespace Dsig.Compiler.Arx

set_option autoImplicit false

/-! ## Programs -/

/-- A term's shift: identity, rotate right, logical shift right, logical shift left. -/
inductive Sh where
  | id
  | rotr (k : Nat)
  | shr (k : Nat)
  | shl (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def Sh.eval {w : Nat} : Sh → BitVec w → BitVec w
  | .id, x => x
  | .rotr k, x => x.rotateRight k
  | .shr k, x => x >>> k
  | .shl k, x => x <<< k

inductive Op (w : Nat) where
  /-- `r_i + r_j mod 2^w`. One advice word: the carries. -/
  | add (i j : Nat)
  /-- `r_i + c mod 2^w`. One advice word: the carries. -/
  | addc (i : Nat) (c : BitVec w)
  /-- A constant XOR shifted and rotated registers. No advice. -/
  | lin (c : BitVec w) (ts : List (Nat × Sh))
  /-- `(r_i ∧ r_j) ⊕ r_k`. One advice word: `r_i ∧ r_j`. -/
  | andx (i j k : Nat)
  /-- The low word of `r_i * r_j`. One advice word: that word. -/
  | mul (i j : Nat)
  /-- The high word of `r_i * r_j` (the integer product divided by `2^w`). One advice word. -/
  | mulhi (i j : Nat)
  /-- `r_i`, committed. One advice word: `r_i`. -/
  | copy (i : Nat)
  /-- `r_i - r_j mod 2^w`, the sum `r_i + ¬r_j + 1`. One advice word: its carries. -/
  | sub (i j : Nat)
  /-- `1` when `r_i < r_j` as unsigned numbers, else `0`: one less the carry out of the top bit
  of `r_i + ¬r_j + 1`. One advice word: the carries of that sum. -/
  | ltu (i j : Nat)
  /-- `r_i ∧ c`. No advice. -/
  | andc (i : Nat) (c : BitVec w)
  /-- `r_i` shifted right arithmetically by `k` (the sign bit copied in). No advice. -/
  | sar (i k : Nat)
  deriving DecidableEq, Repr

structure Prog (w : Nat) where
  inputs : Nat
  ops : List (Op w)
  outputs : List Nat
  deriving Repr

variable {w : Nat}

def linVal (vs : List (BitVec w)) (c : BitVec w) (ts : List (Nat × Sh)) : BitVec w :=
  ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) c

/-- The high word of the integer product. -/
def mulHigh (x y : BitVec w) : BitVec w := BitVec.ofNat w (x.toNat * y.toNat / 2 ^ w)

/-- `1` when `x < y` as unsigned numbers, else `0`. -/
def ltWord (x y : BitVec w) : BitVec w := if x.ult y then 1 else 0

def evalOp (vs : List (BitVec w)) : Op w → BitVec w
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .addc i c => vs.getD i 0 + c
  | .lin c ts => linVal vs c ts
  | .andx i j k => (vs.getD i 0 &&& vs.getD j 0) ^^^ vs.getD k 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .mulhi i j => mulHigh (vs.getD i 0) (vs.getD j 0)
  | .copy i => vs.getD i 0
  | .sub i j => vs.getD i 0 - vs.getD j 0
  | .ltu i j => ltWord (vs.getD i 0) (vs.getD j 0)
  | .andc i c => vs.getD i 0 &&& c
  | .sar i k => (vs.getD i 0).sshiftRight k

/-- The registers after running `ops` from `vs`. -/
def evalOps : List (BitVec w) → List (Op w) → List (BitVec w)
  | vs, [] => vs
  | vs, op :: ops => evalOps (vs ++ [evalOp vs op]) ops

/-- What the program computes: its output registers. -/
def Prog.eval (p : Prog w) (inp : List (BitVec w)) : List (BitVec w) :=
  p.outputs.map fun o => (evalOps inp p.ops).getD o 0

/-! ## Advice and the relation -/

/-- Whether an op takes an advice word. -/
def Op.advised : Op w → Bool
  | .lin .. | .andc .. | .sar .. => false
  | _ => true

/-- The op's register as an affine function of the registers before it and its advice `a`. -/
def linOp (vs : List (BitVec w)) (a : BitVec w) : Op w → BitVec w
  | .add i j => (vs.getD i 0 ^^^ vs.getD j 0) ^^^ (a <<< 1)
  | .addc i c => (vs.getD i 0 ^^^ c) ^^^ (a <<< 1)
  | .lin c ts => linVal vs c ts
  | .andx _ _ k => a ^^^ vs.getD k 0
  | .mul .. | .mulhi .. | .copy _ => a
  | .sub i j => (vs.getD i 0 ^^^ ~~~vs.getD j 0) ^^^ ((a <<< 1) ^^^ 1)
  | .ltu .. => (a >>> (w - 1)) ^^^ 1
  | .andc i c => vs.getD i 0 &&& c
  | .sar i k => (vs.getD i 0).sshiftRight k

/-- The carry relation of `x + y` with carry word `c`. -/
def carryOk (x y c : BitVec w) : Prop :=
  ((x ^^^ (c <<< 1)) &&& (y ^^^ (c <<< 1))) ^^^ (c ^^^ (c <<< 1)) = 0

/-- The carry relation of `x + y + 1` with carry word `c`: `L = (c ≪ 1) ⊕ 1`, the carry into
bit 0 being one. -/
def carry1Ok (x y c : BitVec w) : Prop :=
  ((x ^^^ ((c <<< 1) ^^^ 1)) &&& (y ^^^ ((c <<< 1) ^^^ 1))) ^^^ (c ^^^ ((c <<< 1) ^^^ 1)) = 0

/-- The AND relation the coprocessor checks for an advised op. -/
def opOk (vs : List (BitVec w)) (a : BitVec w) : Op w → Prop
  | .add i j => carryOk (vs.getD i 0) (vs.getD j 0) a
  | .addc i c => carryOk (vs.getD i 0) c a
  | .lin .. | .andc .. | .sar .. => True
  | .andx i j _ => vs.getD i 0 &&& vs.getD j 0 = a
  | .mul i j => a = vs.getD i 0 * vs.getD j 0
  | .mulhi i j => a = mulHigh (vs.getD i 0) (vs.getD j 0)
  | .copy i => a = vs.getD i 0
  | .sub i j | .ltu i j => carry1Ok (vs.getD i 0) (~~~vs.getD j 0) a

/-- The registers given the inputs and the advice words (taken in op order). -/
def linOps : List (BitVec w) → List (BitVec w) → List (Op w) → List (BitVec w)
  | vs, _, [] => vs
  | vs, adv, op :: ops =>
    if op.advised then linOps (vs ++ [linOp vs (adv.headD 0) op]) adv.tail ops
    else linOps (vs ++ [linOp vs 0 op]) adv ops

/-- Every advised op's AND relation holds, and the advice has exactly one word per advised op. -/
def SatOps : List (BitVec w) → List (BitVec w) → List (Op w) → Prop
  | _, adv, [] => adv = []
  | vs, adv, op :: ops =>
    if op.advised then
      match adv with
      | a :: adv' => opOk vs a op ∧ SatOps (vs ++ [linOp vs a op]) adv' ops
      | [] => False
    else SatOps (vs ++ [linOp vs 0 op]) adv ops

/-- **The relation `ArxCo` enforces on one instance**: the input, advice and output words it
commits, with every AND relation holding and each output word its register's affine form. -/
def Rel (p : Prog w) (inp adv out : List (BitVec w)) : Prop :=
  inp.length = p.inputs ∧ SatOps inp adv p.ops ∧
    out = p.outputs.map fun o => (linOps inp adv p.ops).getD o 0

/-! ## The carry relation determines the sum -/

theorem bool_maj (a b c l : Bool) (h : (((a ^^ l) && (b ^^ l)) ^^ (c ^^ l)) = false) :
    c = Bool.atLeastTwo a b l := by
  revert h; cases a <;> cases b <;> cases c <;> cases l <;> decide

/-- Bit `i` of a satisfying carry word is the carry out of bit `i`. -/
theorem carryOk_bits {x y c : BitVec w} (h : carryOk x y c) :
    ∀ i, i < w → c.getLsbD i = BitVec.carry (i + 1) x y false := by
  have key : ∀ i, i < w →
      (((x.getLsbD i ^^ (c <<< 1).getLsbD i) && (y.getLsbD i ^^ (c <<< 1).getLsbD i)) ^^
        (c.getLsbD i ^^ (c <<< 1).getLsbD i)) = false := by
    intro i hi
    have := congrArg (fun v => BitVec.getLsbD v i) h
    simpa [BitVec.getLsbD_xor, BitVec.getLsbD_and] using this
  intro i
  induction i with
  | zero =>
    intro hw
    have hb := key 0 hw
    have h0 : (c <<< 1).getLsbD 0 = false := by simp
    rw [h0] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ, BitVec.carry_zero]
  | succ n ih =>
    intro hn
    have hb := key (n + 1) hn
    have hs : (c <<< 1).getLsbD (n + 1) = c.getLsbD n := by
      rw [BitVec.getLsbD_shiftLeft]
      simp [hn]
    rw [hs, ih (by omega)] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ (n + 1)]

/-- With its carry relation, `x ⊕ y ⊕ (c ≪ 1)` is `x + y` modulo `2^w`. -/
theorem carryOk_sum {x y c : BitVec w} (h : carryOk x y c) : (x ^^^ y) ^^^ (c <<< 1) = x + y := by
  have hb := carryOk_bits h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  cases i with
  | zero => simp [BitVec.carry_zero, hi]
  | succ n =>
    have := hb n (by omega)
    simp only [hi, decide_true, Bool.true_and, show ¬ (n + 1 < 1) by omega, decide_false,
      Bool.not_false, Nat.add_sub_cancel]
    rw [this, Bool.xor_assoc]

/-- The carry word of `x + y`: bit `i` is the carry out of bit `i`. -/
def carries (x y : BitVec w) : BitVec w :=
  (BitVec.ofBoolListLE ((List.range w).map fun i => BitVec.carry (i + 1) x y false)).setWidth w

theorem carries_bit (x y : BitVec w) (i : Nat) (hi : i < w) :
    (carries x y).getLsbD i = BitVec.carry (i + 1) x y false := by
  rw [carries, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

theorem carries_ok (x y : BitVec w) : carryOk x y (carries x y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    carries_bit x y i hi, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    simp only [BitVec.carry_succ, BitVec.carry_zero, Bool.false_and, Nat.zero_lt_one, decide_true,
      Bool.not_true]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> simp
  | succ n =>
    simp only [show ¬ (n + 1 < 1) by omega, decide_false, Bool.not_false, Bool.true_and,
      Nat.add_sub_cancel, carries_bit x y n (by omega), BitVec.carry_succ (n + 1)]
    cases x.getLsbD (n + 1) <;> cases y.getLsbD (n + 1) <;> cases BitVec.carry (n + 1) x y false <;> simp

/-! ## The carry relation with carry-in one: subtraction and comparison -/

theorem one_eq_ofBool : (1 : BitVec w) = (BitVec.ofBool true).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i <;> simp [hi]

theorem one_getLsbD (i : Nat) : (1 : BitVec w).getLsbD i = (decide (i = 0) && decide (i < w)) := by
  rw [one_eq_ofBool, BitVec.getLsbD_setWidth]
  cases i <;> simp [Bool.and_comm]

/-- Bit `i` of a carry word satisfying `carry1Ok` is the carry out of bit `i` of `x + y + 1`. -/
theorem carry1Ok_bits {x y c : BitVec w} (h : carry1Ok x y c) :
    ∀ i, i < w → c.getLsbD i = BitVec.carry (i + 1) x y true := by
  have key : ∀ i, i < w →
      (((x.getLsbD i ^^ ((c <<< 1) ^^^ 1).getLsbD i) && (y.getLsbD i ^^ ((c <<< 1) ^^^ 1).getLsbD i)) ^^
        (c.getLsbD i ^^ ((c <<< 1) ^^^ 1).getLsbD i)) = false := by
    intro i hi
    have := congrArg (fun v => BitVec.getLsbD v i) h
    simpa [BitVec.getLsbD_xor, BitVec.getLsbD_and] using this
  intro i
  induction i with
  | zero =>
    intro hw
    have hb := key 0 hw
    have h0 : ((c <<< 1) ^^^ 1).getLsbD 0 = true := by simp [hw]
    rw [h0] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ, BitVec.carry_zero]
  | succ n ih =>
    intro hn
    have hb := key (n + 1) hn
    have hs : ((c <<< 1) ^^^ 1).getLsbD (n + 1) = c.getLsbD n := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, one_getLsbD]
      simp [hn, show n < w by omega]
    rw [hs, ih (by omega)] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ (n + 1)]


/-- With its carry relation, `x ⊕ y ⊕ (c ≪ 1) ⊕ 1` is `x + y + 1` modulo `2^w`. -/
theorem carry1Ok_sum {x y c : BitVec w} (h : carry1Ok x y c) :
    (x ^^^ y) ^^^ ((c <<< 1) ^^^ 1) = x + y + 1 := by
  have hb := carry1Ok_bits h
  conv => rhs; rw [one_eq_ofBool]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add_add_bool hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft]
  cases i with
  | zero => simp [hi]
  | succ n =>
    have := hb n (by omega)
    simp only [hi, decide_true, Bool.true_and, show ¬ (n + 1 < 1) by omega, decide_false,
      Bool.not_false, Nat.add_sub_cancel, one_getLsbD, show n + 1 ≠ 0 by omega, decide_false,
      Bool.false_and, Bool.xor_false]
    rw [this, Bool.xor_assoc]

/-- `sub`'s register: `x ⊕ ¬y ⊕ (c ≪ 1) ⊕ 1` is `x - y`. -/
theorem carry1Ok_sub {x y c : BitVec w} (h : carry1Ok x (~~~y) c) :
    (x ^^^ ~~~y) ^^^ ((c <<< 1) ^^^ 1) = x - y := by
  rw [carry1Ok_sum h, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rfl

/-- `ltu`'s register: one less the top carry of `x + ¬y + 1` is `x < y`. -/
theorem carry1Ok_ltu {x y c : BitVec w} (h : carry1Ok x (~~~y) c) :
    (c >>> (w - 1)) ^^^ 1 = ltWord x y := by
  have hb := carry1Ok_bits h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have htop := hb (w - 1) (by omega)
  rw [show w - 1 + 1 = w by omega] at htop
  rw [ltWord, BitVec.ult_eq_not_carry]
  cases i with
  | zero =>
    cases hcar : BitVec.carry w x (~~~y) true <;>
      simp [htop, hcar, hi]
  | succ n =>
    have hge : c.getLsbD (w - 1 + (n + 1)) = false := BitVec.getLsbD_of_ge c _ (by omega)
    cases BitVec.carry w x (~~~y) true <;>
      simp [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, hge]

/-- The carry word of `x + y + 1`: bit `i` is the carry out of bit `i`. -/
def carries1 (x y : BitVec w) : BitVec w :=
  (BitVec.ofBoolListLE ((List.range w).map fun i => BitVec.carry (i + 1) x y true)).setWidth w

theorem carries1_bit (x y : BitVec w) (i : Nat) (hi : i < w) :
    (carries1 x y).getLsbD i = BitVec.carry (i + 1) x y true := by
  rw [carries1, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

theorem carries1_ok (x y : BitVec w) : carry1Ok x y (carries1 x y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, one_getLsbD,
    carries1_bit x y i hi, hi, decide_true, Bool.true_and, Bool.and_true]
  cases i with
  | zero =>
    simp only [BitVec.carry_succ, BitVec.carry_zero, Nat.zero_lt_one, decide_true, Bool.not_true,
      Bool.false_and, Bool.false_xor]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> simp [hi]
  | succ n =>
    simp only [show ¬ (n + 1 < 1) by omega, decide_false, Bool.not_false, Bool.true_and,
      Nat.add_sub_cancel, carries1_bit x y n (by omega), BitVec.carry_succ (n + 1),
      show (n + 1 = 0) = False by simp, decide_false, Bool.xor_false]
    cases x.getLsbD (n + 1) <;> cases y.getLsbD (n + 1) <;> cases BitVec.carry (n + 1) x y true <;> simp

/-! ## The multiplier's row gives both product ops -/

/-- **One multiplier row `x * y = lo + 2^w hi` over the integers** makes `lo` the `mul` op's word
and `hi` the `mulhi` op's word. `IntMulCo` proves the row for every adjacent `mul i j`,
`mulhi i j` pair of every instance. -/
theorem mulPair_ok (x y lo hi : BitVec w) (h : x.toNat * y.toNat = lo.toNat + 2 ^ w * hi.toNat) :
    lo = x * y ∧ hi = mulHigh x y := by
  have hlo := lo.isLt
  have hhi := hi.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · apply BitVec.eq_of_toNat_eq
    have hp : 0 < 2 ^ w := Nat.two_pow_pos w
    have hq : (lo.toNat + 2 ^ w * hi.toNat) / 2 ^ w = hi.toNat := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [mulHigh, BitVec.toNat_ofNat, h, hq, Nat.mod_eq_of_lt hhi]

/-! ## Soundness -/

theorem linOp_eq (vs : List (BitVec w)) (a : BitVec w) (op : Op w) (h : opOk vs a op) :
    linOp vs a op = evalOp vs op := by
  cases op with
  | add i j => exact carryOk_sum h
  | addc i c => exact carryOk_sum h
  | lin c ts => rfl
  | andx i j k =>
    have h' : vs.getD i 0 &&& vs.getD j 0 = a := h
    simp only [linOp, evalOp, h']
  | mul i j => exact h
  | mulhi i j => exact h
  | copy i => exact h
  | sub i j => exact carry1Ok_sub h
  | ltu i j => exact carry1Ok_ltu h
  | andc i c => rfl
  | sar i k => rfl

theorem satOps_linOps : ∀ (ops : List (Op w)) (vs adv : List (BitVec w)),
    SatOps vs adv ops → linOps vs adv ops = evalOps vs ops
  | [], _, _, _ => rfl
  | op :: ops, vs, adv, h => by
    by_cases ha : op.advised = true
    · cases adv with
      | nil => simp [SatOps, ha] at h
      | cons a adv' =>
        simp only [SatOps, ha, ↓reduceIte] at h
        simp only [linOps, ha, ↓reduceIte, List.headD_cons, List.tail_cons, evalOps]
        rw [linOp_eq vs a op h.1]
        rw [← linOp_eq vs a op h.1]
        rw [satOps_linOps ops _ adv' h.2, linOp_eq vs a op h.1]
    · have hf : op.advised = false := by simpa using ha
      simp only [SatOps, hf, Bool.false_eq_true, ↓reduceIte] at h
      simp only [linOps, hf, evalOps, Bool.false_eq_true, ↓reduceIte]
      have hl : linOp vs 0 op = evalOp vs op := by
        cases op <;> simp_all [Op.advised, linOp, evalOp]
      rw [satOps_linOps ops _ adv h, hl]

/-- **Soundness of the relation**: committed words in `Rel p` carry the program's outputs. -/
theorem rel_sound (p : Prog w) (inp adv out : List (BitVec w)) (h : Rel p inp adv out) :
    out = p.eval inp := by
  rw [h.2.2, Prog.eval, satOps_linOps p.ops inp adv h.2.1]

/-! ## Completeness -/

/-- The advice word of an op on registers `vs`. -/
def adviceOp (vs : List (BitVec w)) : Op w → BitVec w
  | .add i j => carries (vs.getD i 0) (vs.getD j 0)
  | .addc i c => carries (vs.getD i 0) c
  | .lin .. => 0
  | .andx i j _ => vs.getD i 0 &&& vs.getD j 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .mulhi i j => mulHigh (vs.getD i 0) (vs.getD j 0)
  | .copy i => vs.getD i 0
  | .sub i j | .ltu i j => carries1 (vs.getD i 0) (~~~vs.getD j 0)
  | .andc .. | .sar .. => 0

/-- The honest advice: one word per advised op, in op order. -/
def adviceOps : List (BitVec w) → List (Op w) → List (BitVec w)
  | _, [] => []
  | vs, op :: ops =>
    let rest := adviceOps (vs ++ [evalOp vs op]) ops
    if op.advised then adviceOp vs op :: rest else rest

def Prog.advice (p : Prog w) (inp : List (BitVec w)) : List (BitVec w) := adviceOps inp p.ops

theorem adviceOp_ok (vs : List (BitVec w)) (op : Op w) : opOk vs (adviceOp vs op) op := by
  cases op with
  | add i j => exact carries_ok _ _
  | addc i c => exact carries_ok _ _
  | lin c ts => trivial
  | andx i j k => rfl
  | mul i j => rfl
  | mulhi i j => rfl
  | copy i => rfl
  | sub i j => exact carries1_ok _ _
  | ltu i j => exact carries1_ok _ _
  | andc i c => trivial
  | sar i k => trivial

theorem adviceOps_sat : ∀ (ops : List (Op w)) (vs : List (BitVec w)), SatOps vs (adviceOps vs ops) ops
  | [], _ => rfl
  | op :: ops, vs => by
    by_cases ha : op.advised = true
    · simp only [adviceOps, SatOps, ha, ↓reduceIte]
      refine ⟨adviceOp_ok vs op, ?_⟩
      rw [linOp_eq vs _ op (adviceOp_ok vs op)]
      exact adviceOps_sat ops _
    · have hf : op.advised = false := by simpa using ha
      simp only [adviceOps, SatOps, hf]
      have hl : linOp vs 0 op = evalOp vs op := by
        cases op <;> simp_all [Op.advised, linOp, evalOp]
      rw [hl]
      exact adviceOps_sat ops _

/-- **Completeness**: the honest advice and outputs of any input are in the relation. -/
theorem honest_rel (p : Prog w) (inp : List (BitVec w)) (h : inp.length = p.inputs) :
    Rel p inp (p.advice inp) (p.eval inp) := by
  have hs := adviceOps_sat p.ops inp
  refine ⟨h, hs, ?_⟩
  rw [Prog.eval, Prog.advice, satOps_linOps p.ops inp _ hs]

/-! ## Well-formedness and counts -/

/-- The shift amount is below the width. -/
def Sh.below (w : Nat) : Sh → Bool
  | .id => true
  | .rotr k | .shr k | .shl k => decide (k < w)

def Op.WF (n : Nat) : Op w → Prop
  | .add i j => i < n ∧ j < n
  | .addc i _ => i < n
  | .lin _ ts => ∀ t ∈ ts, t.1 < n ∧ t.2.below w = true
  | .andx i j k => i < n ∧ j < n ∧ k < n
  | .mul i j | .mulhi i j => i < n ∧ j < n
  | .copy i => i < n
  | .sub i j | .ltu i j => i < n ∧ j < n
  | .andc i _ => i < n
  | .sar i k => i < n ∧ k < w

def OpsWF : Nat → List (Op w) → Prop
  | _, [] => True
  | n, op :: ops => op.WF n ∧ OpsWF (n + 1) ops

instance (n : Nat) (op : Op w) : Decidable (op.WF n) := by
  cases op with
  | lin c ts =>
    simp only [Op.WF]
    exact List.decidableBAll _ ts
  | _ => simp only [Op.WF]; infer_instance

instance instDecidableOpsWF : ∀ (n : Nat) (ops : List (Op w)), Decidable (OpsWF n ops)
  | _, [] => isTrue trivial
  | n, op :: ops =>
    have : Decidable (OpsWF (n + 1) ops) := instDecidableOpsWF (n + 1) ops
    inferInstanceAs (Decidable (op.WF n ∧ OpsWF (n + 1) ops))

/-- Registers in range, shift amounts below the width, outputs among the registers. -/
def Prog.WF (p : Prog w) : Prop :=
  OpsWF p.inputs p.ops ∧ ∀ o ∈ p.outputs, o < p.inputs + p.ops.length

instance (p : Prog w) : Decidable p.WF := inferInstanceAs (Decidable (_ ∧ _))

/-- Advice words per instance. -/
def Prog.adviceWords (p : Prog w) : Nat := (p.ops.filter fun op => op.advised).length

/-! ## `ARXP` encoding -/

def u32le (n : Nat) : List UInt8 := (List.range 4).map fun k => UInt8.ofNat (n / 2 ^ (8 * k) % 256)

def u64le (n : Nat) : List UInt8 := (List.range 8).map fun k => UInt8.ofNat (n / 2 ^ (8 * k) % 256)

def Sh.code : Sh → UInt8 × Nat
  | .id => (0, 0)
  | .rotr k => (1, k)
  | .shr k => (2, k)
  | .shl k => (3, k)

def encodeOp : Op w → List UInt8
  | .add i j => [0] ++ u32le i ++ u32le j
  | .addc i c => [1] ++ u32le i ++ u64le c.toNat
  | .lin c ts => [2] ++ u64le c.toNat ++ u32le ts.length ++ ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]
  | .andx i j k => [3] ++ u32le i ++ u32le j ++ u32le k
  | .mul i j => [4] ++ u32le i ++ u32le j
  | .mulhi i j => [5] ++ u32le i ++ u32le j
  | .copy i => [6] ++ u32le i
  | .sub i j => [7] ++ u32le i ++ u32le j
  | .ltu i j => [8] ++ u32le i ++ u32le j
  | .andc i c => [9] ++ u32le i ++ u64le c.toNat
  | .sar i k => [10] ++ u32le i ++ u32le k

def encode (p : Prog w) : ByteArray :=
  ⟨("ARXP".toUTF8.toList ++ u32le 1 ++ u32le w ++ u32le p.inputs ++ u32le p.ops.length ++
    u32le p.outputs.length ++ p.ops.flatMap encodeOp ++ p.outputs.flatMap u32le).toArray⟩

end Dsig.Compiler.Arx
