-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3RoundLanesRun

/-!
# Polynomial identities in characteristic two, decided by the kernel

`Px` is a polynomial expression over numbered variables. `Px.nf` lists its monomials, each a
sorted list of variables, the list sorted and every monomial that occurs twice dropped. Every
step is structural recursion, so the kernel computes `nf` and `decide` compares two normal forms.
`px_eq`: expressions with the same normal form have the same value in every commutative ring of
characteristic two. (`P3OrdinaryTape.Form.norm` sorts with `mergeSort`, which the kernel does not
unfold; this normal form is for proofs.) When an expression's expansion in its variables is too
large for the kernel, `Px.subst` and `eval_subst` let it be decided in atoms that stand for
sub-expressions.

For the round evaluators' straight-line code: `toPx` reads a field expression as a `Px` over the
addresses it loads, and `lsub` substitutes a block's stores into expressions, so
`Ln.run L ρ a = Fx.eval ρ (lsub L .ld a)` (`run_sub_ld`) and a block's output is decided as a
polynomial identity in the words it reads (`ln_px`, for blocks that push no constant word).
-/

namespace Dreggference.Evm.P3PolyNorm
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-- A polynomial expression over the variables `v i`. -/
inductive Px where
  | z
  | o
  | v (i : Nat)
  | a (p q : Px)
  | m (p q : Px)
  deriving DecidableEq

/-- A product of variables, sorted. -/
abbrev Mono := List Nat
/-- A sum of monomials, sorted, none repeated. -/
abbrev Poly := List Mono

def insN (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: m => if i ≤ j then i :: j :: m else j :: insN i m

def mulM (m n : Mono) : Mono := m.foldr insN n

def ltM : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => i < j || (i == j && ltM m n)

/-- Add a monomial: a repeated one cancels. -/
def insM (m : Mono) : Poly → Poly
  | [] => [m]
  | n :: p => if m = n then p else if ltM m n then m :: n :: p else n :: insM m p

def addP (p q : Poly) : Poly := q.foldr insM p

def mulP (p q : Poly) : Poly := p.foldr (fun m acc => q.foldr (fun n acc => insM (mulM m n) acc) acc) []

/-- The normal form. -/
def Px.nf : Px → Poly
  | .z => []
  | .o => [[]]
  | .v i => [[i]]
  | .a p q => addP p.nf q.nf
  | .m p q => mulP p.nf q.nf

section Ring
variable {R : Type} [LawfulCommRing R]

def Px.eval (ρ : Nat → R) : Px → R
  | .z => zero
  | .o => one
  | .v i => ρ i
  | .a p q => add (p.eval ρ) (q.eval ρ)
  | .m p q => mul (p.eval ρ) (q.eval ρ)

/-- Substitute the expressions `σ i` for the variables. -/
def Px.subst (σ : Nat → Px) : Px → Px
  | .z => .z
  | .o => .o
  | .v i => σ i
  | .a p q => .a (p.subst σ) (q.subst σ)
  | .m p q => .m (p.subst σ) (q.subst σ)

theorem eval_subst (ρ : Nat → R) (σ : Nat → Px) : ∀ e : Px, (e.subst σ).eval ρ = e.eval fun i => (σ i).eval ρ
  | .z => rfl
  | .o => rfl
  | .v _ => rfl
  | .a p q => by show add _ _ = add _ _; rw [eval_subst ρ σ p, eval_subst ρ σ q]
  | .m p q => by show mul _ _ = mul _ _; rw [eval_subst ρ σ p, eval_subst ρ σ q]

/-- A substitution whose expressions take the values of their variables leaves the value. -/
theorem eval_subst_fix (ρ : Nat → R) (σ : Nat → Px) (h : ∀ i, (σ i).eval ρ = ρ i) (e : Px) :
    (e.subst σ).eval ρ = e.eval ρ := by
  rw [eval_subst]
  exact congrArg (fun ρ' => e.eval ρ') (funext h)

def valM (ρ : Nat → R) (m : Mono) : R := m.foldr (fun i acc => mul (ρ i) acc) one

def valP (ρ : Nat → R) (p : Poly) : R := p.foldr (fun m acc => add (valM ρ m) acc) zero

theorem valM_insN (ρ : Nat → R) (i : Nat) : ∀ m : Mono, valM ρ (insN i m) = mul (ρ i) (valM ρ m)
  | [] => rfl
  | j :: m => by
    unfold insN
    split
    · rfl
    · show mul (ρ j) (valM ρ (insN i m)) = mul (ρ i) (mul (ρ j) (valM ρ m))
      rw [valM_insN ρ i m, ← mul_assoc, mul_comm (ρ j), mul_assoc]

theorem valM_mulM (ρ : Nat → R) (n : Mono) : ∀ m : Mono, valM ρ (mulM m n) = mul (valM ρ m) (valM ρ n)
  | [] => (LawfulCommRing.one_mul _).symm
  | i :: m => by
    show valM ρ (insN i (mulM m n)) = mul (mul (ρ i) (valM ρ m)) (valM ρ n)
    rw [valM_insN, valM_mulM ρ n m, mul_assoc]

variable (two : ∀ x : R, add x x = zero)
include two

theorem valP_insM (ρ : Nat → R) (m : Mono) : ∀ p : Poly, valP ρ (insM m p) = add (valM ρ m) (valP ρ p)
  | [] => rfl
  | n :: p => by
    unfold insM
    split
    · next h =>
      subst h
      show valP ρ p = add (valM ρ m) (add (valM ρ m) (valP ρ p))
      rw [← add_assoc, two, zero_add]
    · split
      · rfl
      · show add (valM ρ n) (valP ρ (insM m p)) = add (valM ρ m) (add (valM ρ n) (valP ρ p))
        rw [valP_insM ρ m p, ← add_assoc, add_comm (valM ρ n), add_assoc]

theorem valP_addP (ρ : Nat → R) (p : Poly) : ∀ q : Poly, valP ρ (addP p q) = add (valP ρ p) (valP ρ q)
  | [] => (add_zero _).symm
  | n :: q => by
    show valP ρ (insM n (addP p q)) = add (valP ρ p) (add (valM ρ n) (valP ρ q))
    rw [valP_insM two, valP_addP ρ p q, ← add_assoc, add_comm (valM ρ n), add_assoc]

theorem valP_inner (ρ : Nat → R) (m : Mono) (acc : Poly) : ∀ q : Poly,
    valP ρ (q.foldr (fun n acc => insM (mulM m n) acc) acc) = add (mul (valM ρ m) (valP ρ q)) (valP ρ acc)
  | [] => by show valP ρ acc = add (mul (valM ρ m) zero) (valP ρ acc); rw [mul_zero, zero_add]
  | n :: q => by
    show valP ρ (insM (mulM m n) (q.foldr (fun n acc => insM (mulM m n) acc) acc)) =
      add (mul (valM ρ m) (add (valM ρ n) (valP ρ q))) (valP ρ acc)
    rw [valP_insM two, valP_inner ρ m acc q, valM_mulM, left_distrib, add_assoc]

theorem valP_mulP (ρ : Nat → R) (q : Poly) : ∀ p : Poly, valP ρ (mulP p q) = mul (valP ρ p) (valP ρ q)
  | [] => (LawfulCommRing.zero_mul _).symm
  | m :: p => by
    show valP ρ (q.foldr (fun n acc => insM (mulM m n) acc) (mulP p q)) =
      mul (add (valM ρ m) (valP ρ p)) (valP ρ q)
    rw [valP_inner two, valP_mulP ρ q p, right_distrib]

theorem valP_nf (ρ : Nat → R) : ∀ e : Px, valP ρ e.nf = e.eval ρ
  | .z => rfl
  | .o => by show add (one : R) zero = one; exact add_zero _
  | .v i => by show add (mul (ρ i) (one : R)) zero = ρ i; rw [add_zero, LawfulCommRing.mul_one]
  | .a p q => by
    show valP ρ (addP p.nf q.nf) = add (p.eval ρ) (q.eval ρ)
    rw [valP_addP two, valP_nf ρ p, valP_nf ρ q]
  | .m p q => by
    show valP ρ (mulP p.nf q.nf) = mul (p.eval ρ) (q.eval ρ)
    rw [valP_mulP two, valP_nf ρ p, valP_nf ρ q]

/-- **Two expressions with the same normal form have the same value.** -/
theorem px_eq (ρ : Nat → R) (e f : Px) (h : e.nf = f.nf) : e.eval ρ = f.eval ρ := by
  rw [← valP_nf two ρ e, h, valP_nf two ρ f]

end Ring

/-! ## Sums and equality weights as expressions -/

/-- The sum of a list of expressions. -/
def Px.sum : List Px → Px
  | [] => .z
  | p :: ps => .a p (Px.sum ps)

/-- Entry `t` of the equality table of the variables `xs` (coordinate zero the lowest bit). -/
def Px.tab : List Nat → Nat → Px
  | [], _ => .o
  | x :: xs, t => .m (if t % 2 = 1 then .v x else .a .o (.v x)) (Px.tab xs (t / 2))

section Eval
variable {R : Type} [LawfulCommRing R]
open Dreggference.Evm.P3OrdinaryTape (tab total)

theorem eval_sum (ρ : Nat → R) : ∀ ps : List Px, (Px.sum ps).eval ρ = total (ps.map (Px.eval ρ))
  | [] => rfl
  | p :: ps => by
    show add (p.eval ρ) ((Px.sum ps).eval ρ) = add (p.eval ρ) (total (ps.map (Px.eval ρ)))
    rw [eval_sum ρ ps]

theorem eval_tab (ρ : Nat → R) : ∀ (xs : List Nat) (t : Nat), (Px.tab xs t).eval ρ = tab (xs.map ρ) t
  | [], _ => rfl
  | x :: xs, t => by
    show mul ((if t % 2 = 1 then Px.v x else .a .o (.v x)).eval ρ) ((Px.tab xs (t / 2)).eval ρ) =
      mul (if t % 2 = 1 then ρ x else add one (ρ x)) (tab (xs.map ρ) (t / 2))
    rw [eval_tab ρ xs]
    split <;> rfl

end Eval

/-! ## Field expressions and blocks -/

open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3GateField (F)

/-- A field expression as a polynomial in the words it loads (a constant word `n` is the variable
`2^64 + n`, past every `Good` address). -/
def toPx : Fx → Px
  | .ld a => .v a
  | .zero => .z
  | .one => .o
  | .k n => .v (2 ^ 64 + n)
  | .xor x y => .a (toPx x) (toPx y)
  | .mul x y => .m (toPx x) (toPx y)

theorem consts_append {x y : Fx} (h : x.consts ++ y.consts = []) : x.consts = [] ∧ y.consts = [] :=
  List.append_eq_nil_iff.1 h

/-- An expression that pushes no constant word is its polynomial. -/
theorem eval_px (ρ : Nat → F) : ∀ x : Fx, x.consts = [] → (toPx x).eval ρ = Fx.eval ρ x
  | .ld _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .k _, h => nomatch h
  | .xor x y, h => by
    have h' := consts_append h
    show add _ _ = add _ _; rw [eval_px ρ x h'.1, eval_px ρ y h'.2]
  | .mul x y, h => by
    have h' := consts_append h
    show mul _ _ = mul _ _; rw [eval_px ρ x h'.1, eval_px ρ y h'.2]

/-- Substitute the expressions `σ a` for the loads. -/
def fsub (σ : Nat → Fx) : Fx → Fx
  | .ld a => σ a
  | .zero => .zero
  | .one => .one
  | .k n => .k n
  | .xor x y => .xor (fsub σ x) (fsub σ y)
  | .mul x y => .mul (fsub σ x) (fsub σ y)

theorem eval_sub (ρ : Nat → F) (σ : Nat → Fx) :
    ∀ x : Fx, Fx.eval ρ (fsub σ x) = Fx.eval (fun a => Fx.eval ρ (σ a)) x
  | .ld _ => rfl
  | .zero => rfl
  | .one => rfl
  | .k _ => rfl
  | .xor x y => by show add _ _ = add _ _; rw [eval_sub ρ σ x, eval_sub ρ σ y]
  | .mul x y => by show mul _ _ = mul _ _; rw [eval_sub ρ σ x, eval_sub ρ σ y]

mutual
/-- The expression each address holds after a block, in the expressions `σ` held before. -/
def lsub : Ln → (Nat → Fx) → Nat → Fx
  | .put a x, σ => fun b => if b = a then fsub σ x else σ b
  | .seq l, σ => lsubs l σ

def lsubs : List Ln → (Nat → Fx) → Nat → Fx
  | [], σ => σ
  | x :: l, σ => lsubs l (lsub x σ)
end

theorem fsub_consts (σ : Nat → Fx) (hσ : ∀ a, (σ a).consts = []) :
    ∀ x : Fx, x.consts = [] → (fsub σ x).consts = []
  | .ld a, _ => hσ a
  | .zero, _ => rfl
  | .one, _ => rfl
  | .k _, h => nomatch h
  | .xor x y, h => by
    have h' := consts_append h
    show (fsub σ x).consts ++ (fsub σ y).consts = []
    rw [fsub_consts σ hσ x h'.1, fsub_consts σ hσ y h'.2]; rfl
  | .mul x y, h => by
    have h' := consts_append h
    show (fsub σ x).consts ++ (fsub σ y).consts = []
    rw [fsub_consts σ hσ x h'.1, fsub_consts σ hσ y h'.2]; rfl

mutual
/-- A block that pushes no constant word substitutes none into the expressions. -/
theorem lsub_consts : ∀ (L : Ln) (σ : Nat → Fx), (∀ a, (σ a).consts = []) → L.consts = [] →
    ∀ b, (lsub L σ b).consts = []
  | .put a x, σ, hσ, h, b => by
    show (if b = a then fsub σ x else σ b).consts = []
    split
    · exact fsub_consts σ hσ x h
    · exact hσ b
  | .seq l, σ, hσ, h, b => lsubs_consts l σ hσ h b

theorem lsubs_consts : ∀ (l : List Ln) (σ : Nat → Fx), (∀ a, (σ a).consts = []) → Ln.constss l = [] →
    ∀ b, (lsubs l σ b).consts = []
  | [], _, hσ, _, b => hσ b
  | x :: l, σ, hσ, h, b => by
    have h' := List.append_eq_nil_iff.1 h
    exact lsubs_consts l (lsub x σ) (lsub_consts x σ hσ h'.1) h'.2 b
end

mutual
theorem run_sub (ρ : Nat → F) : ∀ (L : Ln) (σ : Nat → Fx),
    Ln.run L (fun a => Fx.eval ρ (σ a)) = fun b => Fx.eval ρ (lsub L σ b)
  | .put a x, σ => by
    funext b
    show (if b = a then _ else _) = Fx.eval ρ (if b = a then fsub σ x else σ b)
    split
    · exact (eval_sub ρ σ x).symm
    · rfl
  | .seq l, σ => runs_sub ρ l σ

theorem runs_sub (ρ : Nat → F) : ∀ (l : List Ln) (σ : Nat → Fx),
    Ln.runs l (fun a => Fx.eval ρ (σ a)) = fun b => Fx.eval ρ (lsubs l σ b)
  | [], _ => rfl
  | x :: l, σ => by
    show Ln.runs l (Ln.run x _) = _
    rw [run_sub ρ x σ]
    exact runs_sub ρ l (lsub x σ)
end

/-- **A block's output** is its substituted expression over the words it reads. -/
theorem run_sub_ld (ρ : Nat → F) (L : Ln) (b : Nat) : Ln.run L ρ b = Fx.eval ρ (lsub L .ld b) := by
  have := congrFun (run_sub ρ L .ld) b
  exact this

theorem two_F (x : F) : add x x = zero :=
  Dreggference.Evm.P3WideField.rep_inj (by
    rw [Dreggference.Evm.P3WideField.rep_add, Nat.xor_self, Dreggference.Evm.P3OrdinaryFront.rep_zero])

/-- **A block's output as a polynomial identity**: when the substituted expression at `b` has the
normal form of `e`, a block that pushes no constant word leaves `e`'s value there. -/
theorem ln_px (ρ : Nat → F) (L : Ln) (b : Nat) (e : Px) (h : (toPx (lsub L .ld b)).nf = e.nf)
    (hc : L.consts = [] := by decide) :
    Ln.run L ρ b = e.eval ρ := by
  rw [run_sub_ld, ← eval_px ρ _ (lsub_consts L .ld (fun _ => rfl) hc b), px_eq two_F ρ _ _ h]

end Dreggference.Evm.P3PolyNorm

open Dreggference.Evm.P3PolyNorm in
#assert_std_axioms px_eq eval_tab run_sub_ld ln_px

namespace Dreggference.Evm.P3PolyNorm
-- a sample: (1 + x)(1 + y) + x y = 1 + x + y
example : (Px.a (.m (.a .o (.v 0)) (.a .o (.v 1))) (.m (.v 0) (.v 1))).nf = (Px.a .o (.a (.v 0) (.v 1))).nf := by
  decide
end Dreggference.Evm.P3PolyNorm
