-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkBatch
import Dsig.Piop.PointerLinkRows
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.HiddenRun` — a coprocessor's verifier run in the hiding mode is as sound as in the clear

`dsig_slab::hidden` runs one verifier in two modes. A coprocessor's `verify_in` is written over
`Algebra`: it receives field elements, draws coins, adds and scales values by public scalars,
multiplies two values, states that a value is zero, and returns evaluation claims. In the
transparent mode (`Plain`) the values are field elements. In the hiding mode (`Recorder`) the
`i`-th received element `v` stands for `v + bank[base + i]`; a value is a public constant plus a
linear form in the bank's slots; a check is a linear query on the bank; and the product `j` of two
hidden values is a new value `w'_j + bank[base + sends + 3 j]`, tied to its factors after the run
by the product check with one challenge `e`.

This file is that construction for every verifier at once.

* `Lin`: a constant and a list of terms `(index, coefficient)`: the Rust's `Hid` when the indices
  are bank slots, and the program's own values when they are wires.
* `VProg`: a verifier as a program over `Algebra`: `recv`, `coin`, `mul`, `check`, `claim`, `done`.
  Coins are arguments of the rest of the program, so coefficients and claim points may depend on
  them; wires are numbered in the order they appear. A claim is stated where the verifier's claim
  batch would take it.
* `clear`: the transparent run (`Plain`) against a prover strategy, with a predicate `Q` for
  "the claim holds of the committed table".
* `hidden`: the run of `Recorder` on padded messages and padded products; its output is the
  linear queries, the claims' hidden values and the products' factors. `prodOk` is the product
  check (`Recorder::check_products`; compiled verifier: `Dsig.Verifier.SealC.check`).

What is proved, for a bank fixed before the coins and any prover strategy:

* `hidden_eq_clear`: when every product wire holds the product of its factors under the bank, the
  queries and claims hold of the bank exactly when the transparent verifier accepts the messages
  the padded ones stand for.
* `prodOk_unique`: when some product wire does not, at most one `e` passes the product check.
* `hidden_sound`: if on every strategy the transparent verifier accepts at most `X / |S|` of its
  coins, the hiding verifier accepts at most `(X + 1) / |S|` of its coins and `e`.
* `chain_sound`: the same for one coprocessor among those of a proof, whatever the others do.

Nothing here asks that two values use different slots: the bank is committed before every coin, so
a shared pad cannot change what a message stands for. Shared pads break hiding, which is
`Dsig.Crypto.HiddenRunView`. The order that soundness does need is tested by
`tooth_late_cross` (cross terms chosen after `e`) and `tooth_no_product_check`.

That the bank satisfies the folded query is the opening's statement (`Dsig.Crypto.BankFold`).
-/

namespace Dsig.Crypto.HiddenRun

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. Linear forms -/

/-- `c + Σ_t coeff_t · x[index_t]`: the Rust's `Hid`. -/
structure Lin (R : Type) where
  c : R
  terms : List (Nat × R)

section Forms

variable {R : Type} [LawfulCommRing R]

/-- `Σ_t coeff_t · ρ(index_t)`. -/
def evalTerms (ρ : Nat → R) : List (Nat × R) → R
  | [] => zero
  | t :: ts => add (mul t.2 (ρ t.1)) (evalTerms ρ ts)

namespace Lin

/-- The value under the assignment `ρ`. -/
def eval (ρ : Nat → R) (x : Lin R) : R := add x.c (evalTerms ρ x.terms)

/-- A public value. -/
def const (a : R) : Lin R := ⟨a, []⟩
/-- The value at index `i`. -/
def at' (i : Nat) : Lin R := ⟨zero, [(i, one)]⟩
/-- What a message `v` sent under the pad at slot `s` stands for. -/
def padded (v : R) (s : Nat) : Lin R := ⟨v, [(s, one)]⟩
def plus (x y : Lin R) : Lin R := ⟨add x.c y.c, x.terms ++ y.terms⟩
def smul (k : R) (x : Lin R) : Lin R := ⟨mul k x.c, x.terms.map fun t => (t.1, mul k t.2)⟩

end Lin

theorem evalTerms_append (ρ : Nat → R) : ∀ a b : List (Nat × R),
    evalTerms ρ (a ++ b) = add (evalTerms ρ a) (evalTerms ρ b)
  | [], b => (zero_add _).symm
  | t :: a, b => by
    show add _ (evalTerms ρ (a ++ b)) = add (add _ (evalTerms ρ a)) _
    rw [evalTerms_append ρ a b, add_assoc]

theorem evalTerms_smul (ρ : Nat → R) (k : R) : ∀ a : List (Nat × R),
    evalTerms ρ (a.map fun t => (t.1, mul k t.2)) = mul k (evalTerms ρ a)
  | [] => (LawfulCommRing.mul_zero k).symm
  | t :: a => by
    show add (mul (mul k t.2) (ρ t.1)) (evalTerms ρ (a.map _)) = mul k (add _ (evalTerms ρ a))
    rw [evalTerms_smul ρ k a, left_distrib, mul_assoc]

namespace Lin

theorem eval_const (ρ : Nat → R) (a : R) : (const a).eval ρ = a := add_zero a

theorem eval_at (ρ : Nat → R) (i : Nat) : (at' i).eval ρ = ρ i := by
  show add zero (add (mul one (ρ i)) zero) = ρ i
  rw [zero_add, add_zero, one_mul]

theorem eval_padded (ρ : Nat → R) (v : R) (s : Nat) : (padded v s).eval ρ = add v (ρ s) := by
  show add v (add (mul one (ρ s)) zero) = _
  rw [add_zero, one_mul]

theorem eval_plus (ρ : Nat → R) (x y : Lin R) : (x.plus y).eval ρ = add (x.eval ρ) (y.eval ρ) := by
  show add (add x.c y.c) (evalTerms ρ (x.terms ++ y.terms)) = _
  rw [evalTerms_append, add_add_add_comm]; rfl

theorem eval_smul (ρ : Nat → R) (k : R) (x : Lin R) : (x.smul k).eval ρ = mul k (x.eval ρ) := by
  show add (mul k x.c) (evalTerms ρ (x.terms.map _)) = mul k (add _ _)
  rw [evalTerms_smul, left_distrib]

/-- Put the value `σ i` in place of index `i`. -/
def subst (σ : Nat → Lin R) (x : Lin R) : Lin R :=
  x.terms.foldr (fun t acc => ((σ t.1).smul t.2).plus acc) (const x.c)

theorem eval_subst (ρ : Nat → R) (σ : Nat → Lin R) (x : Lin R) :
    (x.subst σ).eval ρ = x.eval (fun i => (σ i).eval ρ) := by
  obtain ⟨c, ts⟩ := x
  show (ts.foldr (fun t acc => ((σ t.1).smul t.2).plus acc) (const c)).eval ρ
    = add c (evalTerms (fun i => (σ i).eval ρ) ts)
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    show (((σ t.1).smul t.2).plus _).eval ρ = add c (add (mul t.2 ((σ t.1).eval ρ)) _)
    rw [eval_plus, eval_smul, ih, ← add_assoc, ← add_assoc, add_comm c]

end Lin

end Forms

/-! ## 2. Verifiers as programs, and their two runs -/

/-- A coprocessor's `verify_in` at a fixed layout, as a program over `Algebra`; `P` names what an
evaluation claim is about (a segment or table and a point). `recv` and `mul` each append one wire. -/
inductive VProg (R P : Type) where
  | done
  | recv (k : VProg R P)
  | coin (k : R → VProg R P)
  | mul (a b : Lin R) (k : VProg R P)
  | check (x : Lin R) (k : VProg R P)
  | claim (p : P) (x : Lin R) (k : VProg R P)

/-- The value of wire `i`. -/
def wire {α : Type} (d : α) (env : List α) (i : Nat) : α := env.getD i d

section Runs

variable {R P : Type} [LawfulCommRing R] [DecidableEq R]

/-- **The transparent run** (`Plain`) on the coins `us`: message `i` is the strategy's `msg i dr`,
`dr` the coins drawn before it; `env` the wires so far. It accepts when every check is an equality
and every claim it returns holds (`Q`). -/
def clear (Q : P → R → Bool) (msg : Nat → List R → R) :
    VProg R P → Nat → List R → List R → List R → Bool
  | .done, _, _, _, _ => true
  | .recv k, i, dr, env, us => clear Q msg k (i + 1) dr (env ++ [msg i dr]) us
  | .coin k, i, dr, env, us =>
    clear Q msg (k (us.headD zero)) i (dr ++ [us.headD zero]) env us.tail
  | .mul a b k, i, dr, env, us =>
    clear Q msg k i dr (env ++ [mul (a.eval (wire zero env)) (b.eval (wire zero env))]) us
  | .check x k, i, dr, env, us =>
    decide (x.eval (wire zero env) = zero) && clear Q msg k i dr env us
  | .claim p x k, i, dr, env, us => Q p (x.eval (wire zero env)) && clear Q msg k i dr env us

/-- The block of bank slots of one hiding run (`HiddenShape` at `base`). -/
structure Block where
  base : Nat
  sends : Nat
  products : Nat

namespace Block
/-- `HiddenShape::slots`. -/
def slots (b : Block) : Nat := b.sends + 3 * b.products
/-- The pad of message `i`. -/
def msg (b : Block) (i : Nat) : Nat := b.base + i
/-- `Recorder::product_slots`: the pad of product `j`, then `alpha`, then the cross term's pad. -/
def prod (b : Block) (j : Nat) : Nat := b.base + b.sends + 3 * j
def alpha (b : Block) (j : Nat) : Nat := b.prod j + 1
def cross (b : Block) (j : Nat) : Nat := b.prod j + 2
end Block

/-- What a hiding run leaves: the linear queries, the claims, the factors of its products. -/
structure Out (R P : Type) where
  queries : List (Lin R)
  claims : List (P × Lin R)
  factors : List (Lin R × Lin R)

/-- **The hiding run** (`Recorder`) on the coins `us`: message `i` arrives as `sent i dr` and is
the hidden value `sent i dr + bank[msg i]`; product `j` is `w j + bank[prod j]` and its factors are
kept. No bank value is read. -/
def hidden (b : Block) (sent : Nat → List R → R) (w : Nat → R) :
    VProg R P → Nat → Nat → List R → List (Lin R) → List R → Out R P
  | .done, _, _, _, _, _ => ⟨[], [], []⟩
  | .recv k, i, j, dr, env, us =>
    hidden b sent w k (i + 1) j dr (env ++ [Lin.padded (sent i dr) (b.msg i)]) us
  | .coin k, i, j, dr, env, us =>
    hidden b sent w (k (us.headD zero)) i j (dr ++ [us.headD zero]) env us.tail
  | .mul x y k, i, j, dr, env, us =>
    let o := hidden b sent w k i (j + 1) dr (env ++ [Lin.padded (w j) (b.prod j)]) us
    { o with factors := (x.subst (wire (Lin.const zero) env), y.subst (wire (Lin.const zero) env)) :: o.factors }
  | .check x k, i, j, dr, env, us =>
    let o := hidden b sent w k i j dr env us
    { o with queries := x.subst (wire (Lin.const zero) env) :: o.queries }
  | .claim p x k, i, j, dr, env, us =>
    let o := hidden b sent w k i j dr env us
    { o with claims := (p, x.subst (wire (Lin.const zero) env)) :: o.claims }

/-- **The product check** (`check_products`) from product `j` on: `e a + alpha + z = 0` and
`z b + e W + T = 0`, `W = w'_j + bank[prod j]`, `T = t'_j + bank[cross j]`. -/
def prodOk (b : Block) (bank : Nat → R) (e : R) (w t z : Nat → R) : Nat → List (Lin R × Lin R) → Bool
  | _, [] => true
  | j, f :: fs =>
    (decide (add (add (mul e (f.1.eval bank)) (bank (b.alpha j))) (z j) = zero) &&
      decide (add (add (mul (z j) (f.2.eval bank)) (mul e (add (w j) (bank (b.prod j)))))
        (add (t j) (bank (b.cross j))) = zero)) &&
    prodOk b bank e w t z (j + 1) fs

/-- Every product wire holds the product of its factors under the bank. -/
def exact (b : Block) (bank : Nat → R) (w : Nat → R) : Nat → List (Lin R × Lin R) → Bool
  | _, [] => true
  | j, f :: fs =>
    decide (add (w j) (bank (b.prod j)) = mul (f.1.eval bank) (f.2.eval bank)) &&
      exact b bank w (j + 1) fs

/-- Every query and every claim holds of the bank. -/
def holds (Q : P → R → Bool) (bank : Nat → R) (o : Out R P) : Bool :=
  o.queries.all (fun q => decide (q.eval bank = zero)) && o.claims.all fun c => Q c.1 (c.2.eval bank)

/-! ## 3. The hiding run is the transparent run on what the pads hide -/

omit [DecidableEq R] in
theorem wire_eval (bank : Nat → R) (env : List (Lin R)) (i : Nat) :
    (wire (Lin.const zero) env i).eval bank = wire zero (env.map (Lin.eval bank)) i := by
  unfold wire
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[i]? with
  | none => exact Lin.eval_const bank zero
  | some x => rfl

omit [DecidableEq R] in
theorem subst_eval (bank : Nat → R) (env : List (Lin R)) (x : Lin R) :
    (x.subst (wire (Lin.const zero) env)).eval bank = x.eval (wire zero (env.map (Lin.eval bank))) := by
  rw [Lin.eval_subst]
  congr 1
  exact funext (wire_eval bank env)

/-- **The hiding run is the transparent run on the hidden values.** With every product wire exact
under the bank, its queries and claims hold of the bank exactly when the transparent verifier
accepts the messages `sent i + bank[msg i]`. -/
theorem hidden_eq_clear (Q : P → R → Bool) (b : Block) (bank : Nat → R) (sent : Nat → List R → R)
    (w : Nat → R) : ∀ (p : VProg R P) (i j : Nat) (dr : List R) (env : List (Lin R)) (us : List R),
    exact b bank w j (hidden b sent w p i j dr env us).factors = true →
    holds Q bank (hidden b sent w p i j dr env us)
      = clear Q (fun i dr => add (sent i dr) (bank (b.msg i))) p i dr (env.map (Lin.eval bank)) us
  | .done, i, j, dr, env, us, _ => rfl
  | .recv k, i, j, dr, env, us, h => by
    have ih := hidden_eq_clear Q b bank sent w k (i + 1) j dr
      (env ++ [Lin.padded (sent i dr) (b.msg i)]) us h
    rw [List.map_append, List.map_singleton, Lin.eval_padded] at ih
    exact ih
  | .coin k, i, j, dr, env, us, h => hidden_eq_clear Q b bank sent w (k (us.headD zero)) i j _ env us.tail h
  | .mul x y k, i, j, dr, env, us, h => by
    simp only [hidden, exact, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := hidden_eq_clear Q b bank sent w k i (j + 1) dr
      (env ++ [Lin.padded (w j) (b.prod j)]) us h.2
    rw [List.map_append, List.map_singleton, Lin.eval_padded, h.1, subst_eval, subst_eval] at ih
    exact ih
  | .check x k, i, j, dr, env, us, h => by
    have ih := hidden_eq_clear Q b bank sent w k i j dr env us h
    simp only [clear, ← ih]
    simp only [holds, hidden, List.all_cons, subst_eval, Bool.and_assoc]
  | .claim q x k, i, j, dr, env, us, h => by
    have ih := hidden_eq_clear Q b bank sent w k i j dr env us h
    simp only [clear, ← ih]
    simp only [holds, hidden, List.all_cons, subst_eval, Bool.and_left_comm]

end Runs

/-! ## 4. The product check binds -/

section Bind

variable {R P : Type} [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
/-- The two facts of one product at two challenges, with the opened values free to depend on them:
either the wire is the product or the challenges are equal. -/
theorem facts_bind (a b α W T e e' z z' : R)
    (h1 : add (add (mul e a) α) z = zero) (h1' : add (add (mul e' a) α) z' = zero)
    (h3 : add (add (mul z b) (mul e W)) T = zero) (h3' : add (add (mul z' b) (mul e' W)) T = zero) :
    W = mul a b ∨ e = e' := by
  have key : mul (sub e e') (sub W (mul a b)) = zero := by
    have hc : mul (sub e e') (sub W (mul a b))
        = add (sub (add (add (mul z b) (mul e W)) T) (add (add (mul z' b) (mul e' W)) T))
            (mul (neg b) (sub (add (add (mul e a) α) z) (add (add (mul e' a) α) z'))) := by
      field_alg
    rw [hc, h1, h1', h3, h3', LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]
  rcases LawfulIntegralDomain.mul_eq_zero _ _ key with h | h
  · exact Or.inr (eq_of_sub_eq_zero h)
  · exact Or.inl (eq_of_sub_eq_zero h)

/-- **A wrong product passes for one challenge.** If some product wire is not the product of its
factors, two challenges on which the product check passes are equal, whatever is opened for each. -/
theorem prodOk_unique (b : Block) (bank w t : Nat → R) (e e' : R) (z z' : Nat → R) :
    ∀ (fs : List (Lin R × Lin R)) (j : Nat), exact b bank w j fs = false →
      prodOk b bank e w t z j fs = true → prodOk b bank e' w t z' j fs = true → e = e'
  | [], _, h, _, _ => by simp [exact] at h
  | f :: fs, j, h, hp, hp' => by
    simp only [prodOk, Bool.and_eq_true, decide_eq_true_eq] at hp hp'
    simp only [exact, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    rcases h with h | h
    · exact (facts_bind _ _ _ _ _ e e' _ _ hp.1.1 hp'.1.1 hp.1.2 hp'.1.2).resolve_left h
    · exact prodOk_unique b bank w t e e' z z' fs (j + 1) h hp.2 hp'.2

end Bind

/-! ## 5. Counting -/

section Count

variable {R P : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- A prover of a hiding run. The padded message `i` is a function of the coins before it; the
padded products and cross terms, of all of the run's coins; the opened values, also of `e`. -/
structure Adv (R : Type) where
  sent : Nat → List R → R
  prod : List R → Nat → R
  cross : List R → Nat → R
  opened : List R → R → Nat → R

/-- The hiding verifier accepts the run at the coins `u` and the product challenge `e`: every
query, every claim and the product check hold of the bank. -/
def accepts (Q : P → R → Bool) (p : VProg R P) (b : Block) (bank : Nat → R) (A : Adv R)
    (u : List R) (e : R) : Bool :=
  let o := hidden b A.sent (A.prod u) p 0 0 [] [] u
  holds Q bank o && prodOk b bank e (A.prod u) (A.cross u) (A.opened u e) 0 o.factors

/-- The transparent verifier accepts the strategy `msg` at the coins `u`. -/
def clearAccepts (Q : P → R → Bool) (p : VProg R P) (msg : Nat → List R → R) (u : List R) : Bool :=
  clear Q msg p 0 [] [] u

theorem filter_unique_length {α : Type} : ∀ (S : List α), S.Nodup → ∀ q : α → Bool,
    (∀ x y, q x = true → q y = true → x = y) → (S.filter q).length ≤ 1
  | [], _, _, _ => Nat.zero_le _
  | a :: S, hS, q, h => by
    obtain ⟨ha, hS'⟩ := List.nodup_cons.mp hS
    rw [List.filter_cons]
    split
    · rename_i hq
      have : S.filter q = [] := List.filter_eq_nil_iff.mpr fun x hx hqx =>
        ha (h a x hq hqx ▸ hx)
      simp [this]
    · exact filter_unique_length S hS' q h

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem tuples_one (S : List R) (q : List R → Bool) :
    ((tuples S 1).filter q).length = (S.filter fun e => q [e]).length := by
  have : tuples S 1 = S.map fun e => [e] := by
    show S.flatMap (fun r => ([[]] : List (List R)).map (fun rs => r :: rs)) = _
    induction S with
    | nil => rfl
    | cons a S ih => rw [List.flatMap_cons, ih]; rfl
  rw [this, List.filter_map, List.length_map]
  rfl

/-- **The hiding mode costs one challenge.** Fix the table (through `Q`) and the mask bank. If the
transparent verifier accepts every strategy on at most `X · |S|^(n-1)` of its `n` coins, then the
hiding verifier accepts any prover on at most `(X + 1) · |S|^n` of its `n + 1` coins `(u, e)`. The
slots need not be distinct. -/
theorem hidden_sound (S : List R) (hS : S.Nodup) (Q : P → R → Bool) (p : VProg R P)
    (n X : Nat) (hclear : ∀ msg : Nat → List R → R,
      ((tuples S n).filter (clearAccepts Q p msg)).length * S.length ≤ X * S.length ^ n)
    (b : Block) (bank : Nat → R) (A : Adv R) :
    ((tuples S (n + 1)).filter fun v => accepts Q p b bank A (v.take n) ((v.drop n).headD zero)).length
        * S.length ≤ (X + 1) * S.length ^ (n + 1) := by
  refine count_compose S n 1 X 1 _ _ (hclear fun i dr => add (A.sent i dr) (bank (b.msg i)))
    (fun u hu hrej => ?_)
  have hlen := tuples_length S n u hu
  rw [tuples_one, Nat.pow_one]
  refine Nat.mul_le_mul_right _ (filter_unique_length S hS _ (fun e e' h h' => ?_))
  rw [← hlen, List.take_left, List.drop_left] at h h'
  simp only [accepts, List.headD_cons, Bool.and_eq_true] at h h'
  cases hx : exact b bank (A.prod u) 0 (hidden b A.sent (A.prod u) p 0 0 [] [] u).factors with
  | false => exact prodOk_unique b bank _ _ e e' _ _ _ 0 hx h.2 h'.2
  | true =>
    have he := hidden_eq_clear Q b bank A.sent (A.prod u) p 0 0 [] [] u hx
    rw [h.1] at he
    exact absurd (he.trans hrej) (by decide)

omit [LawfulIntegralDomain R] [DecidableEq R] in
/-- **One coprocessor of a proof.** `a` coins are drawn before a run of `m` coins and `c` after it.
If, whatever the first `a` coins were, the run accepts on at most `X / |S|` of its own, a verdict
that implies the run's acceptance is reached on at most `X / |S|` of all the coins. The run's
prover may depend on the earlier coins and the later ones on everything. -/
theorem chain_sound (S : List R) (a m c X : Nat) (run : List R → List R → Bool) (verdict : List R → Bool)
    (hrun : ∀ pre, ((tuples S m).filter (run pre)).length * S.length ≤ X * S.length ^ m)
    (himp : ∀ v, v ∈ tuples S (a + (m + c)) → verdict v = true →
      run (v.take a) ((v.drop a).take m) = true) :
    ((tuples S (a + (m + c))).filter verdict).length * S.length ≤ X * S.length ^ (a + (m + c)) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _
    (fun v => run (v.take a) ((v.drop a).take m)) himp)) ?_
  have h := count_compose S a (m + c) 0 X (fun _ => false)
    (fun v => run (v.take a) ((v.drop a).take m))
    (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp)
    (fun pre hpre _ => by
      have hl := tuples_length S a pre hpre
      rw [List.filter_congr (q := fun s => run pre (s.take m)) (fun s _ => by
        rw [← hl, List.take_left, List.drop_left])]
      exact PointerLink.count_take S m c X (run pre) (hrun pre))
  simpa using h

end Count

/-! ## 6. The order the product check needs -/

section Teeth

attribute [local instance] PointerLink.boolDomain

/-- Receive two values, multiply them, and check the product is one. -/
def mulProg : VProg Bool Unit :=
  .recv (.recv (.mul (.at' 0) (.at' 1) (.check ((Lin.at' 2).plus (.const true)) .done)))

/-- The honest factors `1 · 0` under the zero bank never pass in the clear. -/
theorem mulProg_clear_rejects : clearAccepts (fun _ _ => true) mulProg (fun i _ => i == 0) [] = false := by
  decide

/-- **Cross terms chosen after `e` carry a wrong product.** The factors are `1` and `0`, the
product wire claims `1`; a cross term equal to `e` passes the check at both challenges. In
`Adv.cross` it cannot depend on `e`. -/
theorem tooth_late_cross : ∀ e : Bool,
    let b : Block := ⟨0, 2, 1⟩
    let o := hidden b (fun i _ => i == 0) (fun _ => true) mulProg 0 0 [] [] []
    holds (fun _ _ => true) (fun _ => false) o = true ∧
      prodOk b (fun _ => false) e (fun _ => true) (fun _ => e) (fun _ => e) 0 o.factors = true := by
  decide

/-- With the cross term fixed, that product passes at one of the two challenges. -/
theorem tooth_fixed_cross : ∀ t : Bool, ∃ e : Bool, ∀ z : Bool,
    let b : Block := ⟨0, 2, 1⟩
    prodOk b (fun _ => false) e (fun _ => true) (fun _ => t) (fun _ => z) 0
      (hidden (P := Unit) b (fun i _ => i == 0) (fun _ => true) mulProg 0 0 [] [] []).factors = false := by
  decide

/-- **Without the product check** the queries alone accept a run the transparent verifier refuses. -/
theorem tooth_no_product_check :
    holds (P := Unit) (fun _ _ => true) (fun _ => false)
        (hidden ⟨0, 2, 1⟩ (fun i _ => i == 0) (fun _ => true) mulProg 0 0 [] [] []) = true ∧
      clearAccepts (fun _ _ => true) mulProg (fun i _ => i == 0) [] = false := by
  decide

end Teeth

#assert_std_axioms Lin.eval_subst hidden_eq_clear facts_bind prodOk_unique hidden_sound chain_sound
  tooth_late_cross tooth_fixed_cross tooth_no_product_check mulProg_clear_rejects

end Dsig.Crypto.HiddenRun
