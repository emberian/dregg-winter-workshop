import PanZk.Bushel.ClockPad
import Dsig.Tactics.StdAxioms

/-!
# A kit for cell classes

A cell class is a step function on words and the `BushelProg` that computes
it. This file is what every class shares, so that a class is a table of
operations and nothing else.

The step. An operation is an `Arm`: its checks in order, each with the
reason it refuses for, and the result of a call that passes them all.
`gate` runs the checks; `step` picks the arm a call's tag names. A refused
call is a result like any other (`refuse`), so a history records it.

The program. A guard is a `G`: comparisons of words joined by `and` and
`or`, with `G.val` its value and `G.exp` its word expression
(`G.eval_exp`). An operation of the program is a `PArm`: tag, guards, body.
`Shape` ties a class's two sides together: its signature, where its refusal
code lives, and how calls, states and results are laid out in words.

* `guards_run`: a chain of guards is `gate` on the guards' values;
* `arm_run`: an arm computes an operation once its guards' values are the
  operation's checks and its body writes the accepted result's cells, two
  equations that `kernel_rfl` closes by evaluation;
* `dispatch_run`: a table of arms computes `step`.

So a class proves `run = step` with two evaluations per operation, and its
theorems are about `step`.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

abbrev W := BitVec 64

/-! ## Checks -/

/-- Run a list of checks in order: the first that fails refuses with its reason. -/
def gate {Y α : Type} (refuse : Y → α) : List (Bool × Y) → α → α
  | [], ok => ok
  | ch :: rest, ok => if ch.1 then gate refuse rest ok else refuse ch.2

theorem gate_cases {Y α : Type} (f : Y → α) (chs : List (Bool × Y)) (ok : α) :
    (gate f chs ok = ok ∧ ∀ ch ∈ chs, ch.1 = true) ∨ ∃ y, gate f chs ok = f y := by
  induction chs with
  | nil => exact .inl ⟨rfl, fun _ h => by cases h⟩
  | cons ch rest ih =>
    cases hc : ch.1 with
    | false => exact .inr ⟨ch.2, by simp [gate, hc]⟩
    | true =>
      rcases ih with ⟨e, all⟩ | ⟨y, e⟩
      · refine .inl ⟨by simp [gate, hc, e], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact all x hx
      · exact .inr ⟨y, by simp [gate, hc, e]⟩

theorem gate_map {Y α β : Type} (g : α → β) (f : Y → α) (chs : List (Bool × Y)) (ok : α) :
    g (gate f chs ok) = gate (fun y => g (f y)) chs (g ok) := by
  induction chs with
  | nil => rfl
  | cons ch rest ih =>
    cases hc : ch.1 <;> simp [gate, hc, ih]

/-! ## Comparisons on words -/

def ltW (a b : W) : Bool := decide (a.toNat < b.toNat)
def leW (a b : W) : Bool := !decide (b.toNat < a.toNat)

@[simp] theorem ltW_iff (a b : W) : ltW a b = true ↔ a.toNat < b.toNat := by simp [ltW]
@[simp] theorem leW_iff (a b : W) : leW a b = true ↔ a.toNat ≤ b.toNat := by
  simp [leW, Nat.not_lt]

/-- The word with every bit set. -/
def maxW : W := 18446744073709551615#64

/-- The low word of `m * f` for `m` below `2 ^ 32`, by shift and add: for
    each of the low thirty-two bits of `m`, `f` shifted by that bit's place
    when the bit is set. It is `m * f` (`mul32W_eq`). A class multiplies
    with it because the cycle's step programs have no integer-multiply
    rows. -/
def mul32W (m f : W) : W :=
  (List.range 32).foldl (fun (acc : W) (i : Nat) => acc + ((0 - ((m >>> i) &&& 1)) &&& (f <<< i))) 0

private theorem mul_term (m f : W) (i : Nat) :
    (0 - ((m >>> i) &&& 1)) &&& (f <<< i) = BitVec.ofNat 64 (m.toNat / 2 ^ i % 2 * 2 ^ i * f.toNat) := by
  have bit : (m >>> i) &&& 1 = BitVec.ofNat 64 (m.toNat / 2 ^ i % 2) := by
    apply BitVec.eq_of_toNat_eq
    have lt : m.toNat / 2 ^ i % 2 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact Nat.and_one_is_mod _
  rw [bit]
  rcases Nat.mod_two_eq_zero_or_one (m.toNat / 2 ^ i) with z | o
  · rw [z]
    simp
  · rw [o]
    have ones : (0 : W) - BitVec.ofNat 64 1 = BitVec.allOnes 64 := by decide
    rw [ones, BitVec.allOnes_and, Nat.one_mul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mul_comm]

private theorem mul_partial (m f : W) (n : Nat) :
    (List.range n).foldl (fun (acc : W) (i : Nat) => acc + ((0 - ((m >>> i) &&& 1)) &&& (f <<< i))) 0 =
      BitVec.ofNat 64 (m.toNat % 2 ^ n * f.toNat) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl]
    rw [mul_term, ← BitVec.ofNat_add]
    congr 1
    rw [Nat.mod_pow_succ, Nat.add_mul, Nat.mul_comm (2 ^ n)]

/-- **The shift-and-add product is the product**, for `m` below `2 ^ 32`. -/
theorem mul32W_eq (m f : W) (hm : m.toNat < 2 ^ 32) : mul32W m f = m * f := by
  unfold mul32W
  rw [mul_partial, Nat.mod_eq_of_lt hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

/-- `m` times the high half of `f`. -/
def mulHiW (m f : W) : W := mul32W m (f >>> 32)

/-- `m` times the low half of `f`. -/
def mulLoW (m f : W) : W := mul32W m ((f <<< 32) >>> 32)

/-- The low word of `m * f` from its two half-products. A class's program
    computes each half-product once (`PArm.lets`) and reads both the product
    and whether it fits a word (`mulFitsW`) from them. -/
def mulW (m f : W) : W := (mulHiW m f <<< 32) + mulLoW m f

/-- **The word from the half-products is the product**, for `m` below
    `2 ^ 32`. -/
theorem mulW_eq (m f : W) (hm : m.toNat < 2 ^ 32) : mulW m f = m * f := by
  have split : f = ((f >>> 32) <<< 32) + ((f <<< 32) >>> 32) := by bv_omega
  have assoc : (m * (f >>> 32)) <<< 32 = m * ((f >>> 32) <<< 32) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
  unfold mulW mulHiW mulLoW
  rw [mul32W_eq m (f >>> 32) hm, mul32W_eq m ((f <<< 32) >>> 32) hm, assoc, ← BitVec.mul_add,
    ← split]

/-- The product `m * f` fits a word, for `m` below `2 ^ 32`: the high half of
    `f` times `m` fits thirty-two bits, and adding the low half's product
    does not carry (`mulFitsW_iff`). -/
def mulFitsW (m f : W) : Bool :=
  mulHiW m f >>> 32 == 0 && leW (mulHiW m f <<< 32) (mulHiW m f <<< 32 + mulLoW m f)

theorem mulFitsW_iff (m f : W) (hm : m.toNat < 2 ^ 32) :
    mulFitsW m f = true ↔ m.toNat * f.toNat < 2 ^ 64 := by
  have hf := f.isLt
  have split : f.toNat = f.toNat / 4294967296 * 4294967296 + f.toNat % 4294967296 := by omega
  have hh : f.toNat / 4294967296 < 4294967296 := by omega
  have hl : f.toNat % 4294967296 < 4294967296 := by omega
  have hX : m.toNat * (f.toNat / 4294967296) < 4294967296 * 4294967296 :=
    Nat.mul_lt_mul'' hm hh
  have hY : m.toNat * (f.toNat % 4294967296) < 4294967296 * 4294967296 :=
    Nat.mul_lt_mul'' hm hl
  have prod : m.toNat * f.toNat =
      m.toNat * (f.toNat / 4294967296) * 4294967296 + m.toNat * (f.toNat % 4294967296) := by
    conv => lhs; rw [split]
    rw [Nat.mul_add, Nat.mul_assoc]
  have lo : ((f <<< 32) >>> 32).toNat = f.toNat % 4294967296 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  have hi : (f >>> 32).toNat = f.toNat / 4294967296 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have z : (0 : W).toNat = 0 := rfl
  unfold mulFitsW mulHiW mulLoW
  rw [mul32W_eq m (f >>> 32) hm, mul32W_eq m ((f <<< 32) >>> 32) hm]
  generalize f >>> 32 = fh at hi ⊢
  generalize (f <<< 32) >>> 32 = fl at lo ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, leW_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hi, lo, z, Nat.reducePow]
  rw [prod]
  generalize m.toNat * (f.toNat / 4294967296) = X at hX ⊢
  generalize m.toNat * (f.toNat % 4294967296) = Y at hY ⊢
  omega

/-- When the product fits, the word product is the product. -/
theorem mul_toNat_of_fits (m f : W) (h : m.toNat * f.toNat < 2 ^ 64) :
    (m * f).toNat = m.toNat * f.toNat := by
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

/-! ## Digests and names as words -/

/-- A 32-byte digest as four words. -/
structure D4 where
  a : W
  b : W
  c : W
  d : W
  deriving DecidableEq

def D4.zero : D4 := ⟨0, 0, 0, 0⟩

/-- The four given words are this digest. -/
def D4.is (x : D4) (a b c d : W) : Bool := a == x.a && b == x.b && c == x.c && d == x.d

theorem D4.is_iff (x : D4) (a b c d : W) : x.is a b c d = true ↔ x = ⟨a, b, c, d⟩ := by
  cases x
  simp only [D4.is, Bool.and_eq_true, beq_iff_eq, D4.mk.injEq]
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-- A 50-byte name as seven words. -/
structure Name where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W
  g : W
  deriving DecidableEq

def Name.zero : Name := ⟨0, 0, 0, 0, 0, 0, 0⟩

def Name.is (x : Name) (a b c d e f g : W) : Bool :=
  a == x.a && b == x.b && c == x.c && d == x.d && e == x.e && f == x.f && g == x.g

theorem Name.is_iff (x : Name) (a b c d e f g : W) :
    x.is a b c d e f g = true ↔ x = ⟨a, b, c, d, e, f, g⟩ := by
  cases x
  simp only [Name.is, Bool.and_eq_true, beq_iff_eq, Name.mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The seven words of a name. -/
def Name.words (x : Name) : List W := [x.a, x.b, x.c, x.d, x.e, x.f, x.g]

/-- The name whose words are `g 0 .. g 6`. -/
def Name.ofFn (g : Nat → W) : Name := ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6⟩

/-- The OR of a name's words: `0` exactly for the zero name. -/
def Name.any (x : Name) : W := x.a ||| x.b ||| x.c ||| x.d ||| x.e ||| x.f ||| x.g

theorem Name.any_eq_zero (x : Name) : x.any = 0 ↔ x = Name.zero := by
  have or0 : ∀ a b : W, a ||| b = 0 ↔ a = 0 ∧ b = 0 := fun _ _ => BitVec.or_eq_zero_iff
  cases x
  simp only [Name.any, Name.zero, Name.mk.injEq, or0, and_assoc]

/-! ## Operations and the step -/

/-- One operation of a class with calls `C`, states `S`, results `R` and
    reasons `Y`: its checks in order, each with the reason it refuses for,
    and the result of a call that passes them all. -/
structure Arm (C S R Y : Type) where
  checks : C → S → List (Bool × Y)
  ok : C → S → R

variable {C S R Y : Type}

def Arm.run (refuse : S → Y → R) (a : Arm C S R Y) (c : C) (s : S) : R :=
  gate (refuse s) (a.checks c s) (a.ok c s)

theorem Arm.run_cases (refuse : S → Y → R) (a : Arm C S R Y) (c : C) (s : S) :
    (a.run refuse c s = a.ok c s ∧ ∀ ch ∈ a.checks c s, ch.1 = true) ∨
      ∃ y, a.run refuse c s = refuse s y :=
  gate_cases _ _ _

/-- The step of a class: the result of the operation the call's tag names,
    or `none` when it names none. -/
def step (tag : C → W) (refuse : S → Y → R) (arms : List (W × Arm C S R Y)) (c : C) (s : S) :
    Option R :=
  (arms.find? fun a => tag c == a.1).map fun a => a.2.run refuse c s

theorem step_some {tag : C → W} {refuse : S → Y → R} {arms : List (W × Arm C S R Y)} {c : C}
    {s : S} {r : R} (h : step tag refuse arms c s = some r) :
    ∃ a, (tag c, a) ∈ arms ∧ r = a.run refuse c s := by
  unfold step at h
  cases hf : arms.find? fun a => tag c == a.1 with
  | none => rw [hf] at h; cases h
  | some a =>
    rw [hf] at h
    have t : tag c = a.1 := by simpa using List.find?_some hf
    refine ⟨a.2, ?_, (Option.some.inj h).symm⟩
    rw [t]
    exact List.mem_of_find?_eq_some hf

/-- The word expression of `mul32W`: thirty-two masked shifts added up, with
    no multiply. -/
def mul32 (m f : BExp) : BExp :=
  (List.range 32).foldl
    (fun acc i => .add acc (.and (.sub (.lit 0) (.and (.shr m i) (.lit 1))) (.shl f i))) (.lit 0)

/-- The word expression of `mulHiW`. -/
def mulHi (m f : BExp) : BExp := mul32 m (.shr f 32)

/-- The word expression of `mulLoW`. -/
def mulLo (m f : BExp) : BExp := mul32 m (.shr (.shl f 32) 32)

/-- The word expression of `mulW`, from the words `hi` and `lo` of its
    half-products. -/
def mulOf (hi lo : BExp) : BExp := .add (.shl hi 32) lo

/-! ## Guards -/

/-- A guard: comparisons of words joined by `and` and `or`. -/
inductive G where
  | cmp (c : PanZk.Pancake.Cmp) (a b : BExp)
  | and (a b : G)
  | or (a b : G)

namespace G

abbrev eq (a b : BExp) : G := .cmp .Equal a b
abbrev ne (a b : BExp) : G := .cmp .NotEqual a b
/-- Unsigned `a < b`. -/
abbrev ltu (a b : BExp) : G := .cmp .Lower a b
/-- Unsigned `a ≤ b`. -/
abbrev le (a b : BExp) : G := .cmp .NotLower b a

/-- The word expression of a guard: `1` when it holds, `0` when not. -/
def exp : G → BExp
  | .cmp c a b => .cmp c a b
  | .and a b => .and a.exp b.exp
  | .or a b => .or a.exp b.exp

/-- Whether a guard holds in an environment. -/
def val (e : List W) : G → Bool
  | .cmp c a b => wordCmp c (a.eval e) (b.eval e)
  | .and a b => a.val e && b.val e
  | .or a b => a.val e || b.val e

/-- The guard's word is the value of the guard. -/
theorem eval_exp (e : List W) : ∀ g : G, g.exp.eval e = boolWord (g.val e)
  | .cmp _ _ _ => rfl
  | .and a b => by
    show a.exp.eval e &&& b.exp.eval e = _
    rw [eval_exp e a, eval_exp e b]
    show _ = boolWord (a.val e && b.val e)
    cases a.val e <;> cases b.val e <;> rfl
  | .or a b => by
    show a.exp.eval e ||| b.exp.eval e = _
    rw [eval_exp e a, eval_exp e b]
    show _ = boolWord (a.val e || b.val e)
    cases a.val e <;> cases b.val e <;> rfl

/-- The conjunction of guards, nested as `&&` nests. -/
def all : List G → G
  | [] => .cmp .Equal (.lit 0) (.lit 0)
  | g :: r => r.foldl .and g

/-- The disjunction of guards, nested as `||` nests. -/
def any : List G → G
  | [] => .cmp .NotEqual (.lit 0) (.lit 0)
  | g :: r => r.foldl .or g

/-- The product whose half-products are the words `hi` and `lo` fits a word
    (`mulFitsW`). -/
def mulFits (hi lo : BExp) : G :=
  all [eq (.shr hi 32) (.lit 0), le (.shl hi 32) (.add (.shl hi 32) lo)]

end G

/-- The checks a chain of guards makes in an environment. -/
def checksOf (gs : List (G × Y)) (e : List W) : List (Bool × Y) :=
  gs.map fun g => (g.1.val e, g.2)

/-- Assign slots in order. -/
def sets : List (Nat × BExp) → BBody
  | [] => .skip
  | a :: r => .seq (.set a.1 a.2) (sets r)

/-- Operand `i` of a call: the words after the eight of its context and
    sequence number. -/
abbrev opnd (i : Nat) : BExp := .var (8 + i)

/-- The OR of the seven words in slots `at .. at + 6`: `Name.any` of the
    name there. -/
def anyAt (at_ : Nat) : BExp :=
  .or (.or (.or (.or (.or (.or (.var at_) (.var (at_ + 1))) (.var (at_ + 2))) (.var (at_ + 3)))
    (.var (at_ + 4))) (.var (at_ + 5))) (.var (at_ + 6))

/-- Operands `at .. at + n - 1` are the words in slots `slot ..`. -/
def isE (n at_ slot : Nat) : G :=
  G.all ((List.range n).map fun i => G.eq (opnd (at_ + i)) (.var (slot + i)))

/-- Copy operands `at .. at + n - 1` to slots `slot ..`. -/
def load (n at_ slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, opnd (at_ + i))

/-- Copy slots `src .. src + n - 1` to slots `slot ..`. -/
def copy (n src slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, .var (src + i))

/-- Zero slots `slot .. slot + n - 1`. -/
def clear (n slot : Nat) : List (Nat × BExp) :=
  (List.range n).map fun i => (slot + i, .lit 0)

/-- One operation of a class's program: its tag, the words it binds first,
    its guards and the body of an accepted call. Bound word `i` is slot
    `nargs + ncells + 1 + i` in the guards and the body: a word several of
    them use is computed once. -/
structure PArm (Y : Type) where
  tag : Nat
  lets : List BExp := []
  gs : List (G × Y)
  body : BBody

/-- Bind words in order, each to the next slot after the environment. -/
def binds : List BExp → BushelProg → BushelProg
  | [], k => k
  | x :: r, k => .letE x (binds r k)

/-- The environment with the bound words appended. -/
def bound : List BExp → List W → List W
  | [], e => e
  | x :: r, e => bound r (e ++ [x.eval e])

/-- A program under bound words commits what it commits in the environment
    with them appended. -/
theorem binds_run (sg : ProgSig) (ls : List BExp) (k : BushelProg) (e : List W) :
    ((binds ls k).run sg e).1 = (k.run sg (bound ls e)).1 := by
  induction ls generalizing e with
  | nil => rfl
  | cons x r ih => exact ih (e ++ [x.eval e])

open Lean Elab Tactic Meta in
/-- Close an equation by reflexivity, checked by the kernel alone. The
    equations of a class evaluate a program on a symbolic state of many
    slots; the kernel does that at once and the elaborator's unifier does
    not. A wrong equation is reported when the declaration is checked. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let t ← goal.getType'
  let some (α, lhs, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation"
  goal.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs)

/-- Two lists related entry by entry. -/
inductive Linked {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Linked P [] []
  | cons {a b l m} : P a b → Linked P l m → Linked P (a :: l) (b :: m)

/-! ## A class's two sides -/

/-- How a class is laid out in words: the signature of its program, the slot
    of its refusal code, the code of each reason, the environment a call on
    a state starts from, the cells of a result, the result of a refusal, and
    the tag of a call. `tag_env`: slot `0` holds the tag. `refuse_cells`:
    writing a reason's code into the starting environment gives the cells of
    that refusal. -/
structure Shape (C S R Y : Type) where
  sg : ProgSig
  why : Nat
  code : Y → W
  env : C → S → List W
  cells : R → List W
  refuse : S → Y → R
  tag : C → W
  tag_env : ∀ c s, (env c s).getD 0 0 = tag c
  refuse_cells : ∀ c s y, cellsOf sg ((env c s).set why (code y)) = cells (refuse s y)

variable (K : Shape C S R Y)

/-- Write a refusal code and accept: a refused call is a recorded result. -/
def refuseP (y : Y) : BushelProg := .block (.set K.why (.const (K.code y))) .accept

/-- A chain of guards: the first that does not hold refuses with its
    reason, and a call that passes them all continues with `k`. -/
def guards : List (G × Y) → BushelProg → BushelProg
  | [], k => k
  | g :: gs, k => .ite g.1.exp (guards gs k) (refuseP K g.2)

/-- **A chain of guards is `gate` on its checks**: the first failing check's
    refusal cells, or the continuation's result. -/
theorem guards_run (gs : List (G × Y)) (k : BushelProg) (e : List W) :
    ((guards K gs k).run K.sg e).1 =
      gate (fun y => some (cellsOf K.sg (e.set K.why (K.code y)))) (checksOf gs e)
        (k.run K.sg e).1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    show (if g.1.exp.eval e = 0 then (refuseP K g.2).run K.sg e
      else (guards K gs k).run K.sg e).1 = gate _ ((g.1.val e, g.2) :: checksOf gs e) _
    rw [G.eval_exp]
    cases hb : g.1.val e with
    | false =>
      have z : boolWord false = 0 := rfl
      rw [z, ite_eq_left rfl]
      simp only [gate, Bool.false_eq_true, ↓reduceIte]
      rfl
    | true =>
      have o : ¬ boolWord true = 0 := by decide
      rw [ite_eq_right o, ih]
      simp only [gate, ↓reduceIte]

def PArm.prog (a : PArm Y) : BushelProg := binds a.lets (guards K a.gs (.block a.body .accept))

/-- The arm whose tag the call names, or `reject`. -/
def dispatch : List (PArm Y) → BushelProg
  | [] => .reject
  | a :: r => .ite (.eq (.var 0) (.lit a.tag)) (a.prog K) (dispatch r)

/-- **One arm computes one operation**: in the call's environment with the
    arm's bound words appended, its guards make the operation's checks, its
    body writes the cells of the accepted result, and writing a reason's
    code gives the cells of that refusal. -/
theorem arm_run (pa : PArm Y) (sa : Arm C S R Y) (c : C) (s : S)
    (gl : checksOf pa.gs (bound pa.lets (K.env c s)) = sa.checks c s)
    (bl : cellsOf K.sg (pa.body.run (bound pa.lets (K.env c s))).1 = K.cells (sa.ok c s))
    (rl : ∀ y, cellsOf K.sg ((bound pa.lets (K.env c s)).set K.why (K.code y)) =
      K.cells (K.refuse s y)) :
    ((pa.prog K).run K.sg (K.env c s)).1 = some (K.cells (sa.run K.refuse c s)) := by
  unfold PArm.prog Arm.run
  rw [binds_run, guards_run, gl]
  refine Eq.trans ?_
    (gate_map (fun r : R => some (K.cells r)) (K.refuse s) (sa.checks c s) (sa.ok c s)).symm
  have refused : (fun y : Y => some (cellsOf K.sg ((bound pa.lets (K.env c s)).set K.why
      (K.code y)))) = fun y => some (K.cells (K.refuse s y)) :=
    funext fun y => congrArg some (rl y)
  show gate (fun y => some (cellsOf K.sg ((bound pa.lets (K.env c s)).set K.why (K.code y)))) _
      (some (cellsOf K.sg (pa.body.run (bound pa.lets (K.env c s))).1)) =
    gate (fun y => some (K.cells (K.refuse s y))) _ (some (K.cells (sa.ok c s)))
  rw [refused, bl]

/-- **A table of arms computes the step.** When the arms carry the tags of
    the operations in order and each computes its operation, the dispatch
    computes `step`. -/
theorem dispatch_run (pas : List (PArm Y)) (sas : List (W × Arm C S R Y)) (c : C) (s : S)
    (link : Linked (fun pa sa => BitVec.ofNat 64 pa.tag = sa.1 ∧
      ((pa.prog K).run K.sg (K.env c s)).1 = some (K.cells (sa.2.run K.refuse c s))) pas sas) :
    ((dispatch K pas).run K.sg (K.env c s)).1 = (step K.tag K.refuse sas c s).map K.cells := by
  unfold step
  induction link with
  | nil => rfl
  | @cons pa sa pas sas h _ ih =>
    obtain ⟨tag, run⟩ := h
    show (if boolWord ((K.env c s).getD 0 0 == BitVec.ofNat 64 pa.tag) = 0
      then (dispatch K pas).run K.sg (K.env c s) else (pa.prog K).run K.sg (K.env c s)).1 = _
    rw [K.tag_env, tag, List.find?_cons]
    cases hb : K.tag c == sa.1 with
    | false =>
      have z : boolWord false = 0 := rfl
      rw [z, ite_eq_left rfl, ih]
    | true =>
      have o : ¬ boolWord true = 0 := by decide
      rw [ite_eq_right o, run]
      rfl

/-! ## Joins

A Join of a class decides on two states of it, a left and a right, and
leaves one: the right state as the Join continues it. A class may have
several kinds of Join; the Join's one argument word names the kind. A Join
that is not accepted is not a node of any history, so its program rejects
where an operation's program would record a refusal. -/

/-- One kind of Join on states `S`: whether it joins a left state with a
    right one, and the state it leaves. -/
structure JoinArm (S : Type) where
  ok : S → S → Bool
  out : S → S → S

/-- The Join of the kind `tag` names, of a left and a right state: the state
    it leaves, or `none` when the tag names no kind or the kind does not
    join these two. -/
def joinStep {S : Type} (arms : List (W × JoinArm S)) (tag : W) (l r : S) : Option S :=
  (arms.find? fun a => tag == a.1).bind fun a => if a.2.ok l r then some (a.2.out l r) else none

theorem joinStep_some {S : Type} {arms : List (W × JoinArm S)} {tag : W} {l r t : S}
    (h : joinStep arms tag l r = some t) : ∃ a, (tag, a) ∈ arms ∧ a.ok l r = true ∧ t = a.out l r := by
  unfold joinStep at h
  cases hf : arms.find? fun a => tag == a.1 with
  | none => rw [hf] at h; cases h
  | some a =>
    rw [hf] at h
    have e : tag = a.1 := by simpa using List.find?_some hf
    cases hk : a.2.ok l r with
    | false => simp [hk] at h
    | true =>
      have : some (a.2.out l r) = some t := by simpa [hk] using h
      refine ⟨a.2, ?_, hk, (Option.some.inj this).symm⟩
      rw [e]
      exact List.mem_of_find?_eq_some hf

/-- One kind of Join of a class's Join program: its tag, the guard on the
    two states and the body that writes the joined state. -/
structure JArm where
  tag : Nat
  g : G
  body : BBody

/-- The Join program of a table of kinds: the kind the argument word names
    is accepted when its guard holds, and everything else is rejected. -/
def joinProg : List JArm → BushelProg
  | [] => .reject
  | a :: r => .ite (.eq (.var 0) (.lit a.tag)) (.ite a.g.exp (.block a.body .accept) .reject)
      (joinProg r)

/-- **A table of Join kinds computes `joinStep`.** In an environment whose
    slot `0` is the tag, when the kinds carry the tags of the spec's in
    order, each guard's value is its kind's decision on the two states and
    each body writes the cells of the state its kind leaves, the program
    accepts exactly when `joinStep` joins and commits those cells. -/
theorem joinProg_run {S : Type} (sg : ProgSig) (cells : S → List W) (pas : List JArm)
    (sas : List (W × JoinArm S)) (e : List W) (tag : W) (l r : S) (tag_env : e.getD 0 0 = tag)
    (link : Linked (fun pa sa => BitVec.ofNat 64 pa.tag = sa.1 ∧ pa.g.val e = sa.2.ok l r ∧
      cellsOf sg (pa.body.run e).1 = cells (sa.2.out l r)) pas sas) :
    ((joinProg pas).run sg e).1 = (joinStep sas tag l r).map cells := by
  unfold joinStep
  induction link with
  | nil => rfl
  | @cons pa sa pas sas h _ ih =>
    obtain ⟨tg, guard, body⟩ := h
    show (if boolWord (e.getD 0 0 == BitVec.ofNat 64 pa.tag) = 0 then (joinProg pas).run sg e
      else if pa.g.exp.eval e = 0 then (BushelProg.reject).run sg e
        else (BushelProg.block pa.body .accept).run sg e).1 = _
    rw [tag_env, tg, List.find?_cons]
    cases hb : tag == sa.1 with
    | false =>
      have z : boolWord false = 0 := rfl
      rw [z, ite_eq_left rfl, ih]
    | true =>
      have o : ¬ boolWord true = 0 := by decide
      rw [ite_eq_right o, G.eval_exp, guard]
      cases hk : sa.2.ok l r with
      | false =>
        have z : boolWord false = 0 := rfl
        rw [z, ite_eq_left rfl]
        simp [hk]
        rfl
      | true =>
        rw [ite_eq_right o]
        simp only [Option.bind_some, hk, ↓reduceIte, Option.map_some]
        exact congrArg some body

/-- Prove one row of a class's Join table: the guard and the body, each by
    evaluation. -/
macro "join_link" : tactic => `(tactic| exact ⟨rfl, by kernel_rfl, by kernel_rfl⟩)

/-- Prove one row of a class's table: the guards, the body and the refusal,
    each by evaluation. -/
macro "arm_link" K:term : tactic =>
  `(tactic| exact arm_run $K _ _ _ _ (by kernel_rfl) (by kernel_rfl) (fun _ => by kernel_rfl))

#assert_std_axioms mul32W_eq mulW_eq mulFitsW_iff binds_run guards_run arm_run dispatch_run joinStep_some joinProg_run

end PanZk.Bushel.Kit
