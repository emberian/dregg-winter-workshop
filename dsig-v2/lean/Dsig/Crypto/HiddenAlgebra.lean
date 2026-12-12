import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.HiddenAlgebra`

The hiding mode of `crates/dsig-slab/src/hidden.rs`: a coprocessor's transparent protocol with
every field element the prover sends under a one-time pad, the pads committed with the table, and
the verifier computing on hidden values.

## What is modelled

For fixed verifier coins a run of a coprocessor on a witness is its clear messages `msg i` and, for
each product of hidden values its verifier takes, the factors `a j`, `b j` (`Clear`). The pads are
one per message and three per product (`Pads`: the product's pad, `alpha`, the cross term's pad).
What the verifier sees before the opening is `view` (`View`):

* `sent i = msg i + pad i`,
* `product j = a j * b j + prodPad j`, `cross j = alpha j * b j + crossPad j`,
* `opened j = e * a j + alpha j`, with `e` the product check's challenge.

## What is proved

* `view_shift`, `shift_shift`: for two witnesses, `shift` maps the pads of one to pads of the
  other with the same view, and shifting back is the identity. So under uniform pads the two
  views are identically distributed: the view is simulated by uniform values. This is a statement
  about fixed coins (honest-verifier, interactive); `e` is a function of the equal parts of the
  two views, so fixing it loses nothing.
* `Hid.eval_add`, `Hid.eval_smul`, `Hid.eval_padded`, `Hid.query_iff`: a hidden value (`Hid`, a
  constant plus a linear form in the pads) evaluates like the clear value it stands for, a padded
  message stands for the clear message, and the linear query the verifier records for a check
  holds of the pads exactly when the clear check holds. So the verifier's queries are the
  transparent verifier's checks on the clear values.
* `product_check_complete`, `product_check_sound`: the two linear checks of a product hold for the
  true product, and if they hold for two challenges that differ by a unit then the committed
  product is the product of the factors. All of `a`, `b`, the product, `alpha` and the cross
  term are fixed before `e`, so a false product passes for at most one `e`.

## What is not

The opening: that the slab's opening reveals nothing beyond the truth of the linear queries and
of the batched claim (`ZK-Ligero` has no Lean model; `CosetZkBaseFold` has round 0). The view of a
whole hiding proof is this module's `view` for each coprocessor run and the opening's view of
queries whose coefficients and values are functions of `view`. And Fiat-Shamir.

`reused_pad_view_differs` is the tooth: with one pad under two messages the view fixes their
difference, so no choice of pads explains the view of a witness with another difference.
-/

namespace Dsig.Crypto.HiddenAlgebra

set_option autoImplicit false

open Lean.Grind

section Sums

variable {F : Type} [CommRing F]

/-- `Σ_{k < n} f k`. -/
def psum : Nat → (Nat → F) → F
  | 0, _ => 0
  | n + 1, f => psum n f + f n

theorem psum_add (n : Nat) (f g : Nat → F) :
    psum n (fun k => f k + g k) = psum n f + psum n g := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

theorem psum_mul_left (n : Nat) (c : F) (f : Nat → F) :
    psum n (fun k => c * f k) = c * psum n f := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih => simp only [psum, ih]; grind

/-- A sum with one nonzero term. -/
theorem psum_single (n s : Nat) (hs : s < n) (x : F) :
    psum n (fun k => if k = s then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [psum]
    by_cases h : s = n
    · subst h
      have hz : psum s (fun k => if k = s then x else (0 : F)) = 0 := by
        have : ∀ m, m ≤ s → psum m (fun k => if k = s then x else (0 : F)) = 0 := by
          intro m
          induction m with
          | zero => intro _; simp only [psum]
          | succ m ihm =>
            intro hm
            have hne : m ≠ s := by omega
            simp only [psum, ihm (by omega), hne, ite_false]
            grind
        exact this s (Nat.le_refl s)
      simp only [hz, ite_true]
      grind
    · have hne : n ≠ s := fun h' => h h'.symm
      simp only [hne, ite_false, ih (by omega)]
      grind

end Sums

section Hidden

variable {F : Type} [CommRing F]

/-- A hidden value over `n` pads: `c + Σ_s coef s * pad s`. -/
structure Hid (F : Type) where
  c : F
  coef : Nat → F

namespace Hid

/-- The clear value under the pads. -/
def eval (n : Nat) (x : Hid F) (pad : Nat → F) : F := x.c + psum n (fun s => x.coef s * pad s)

def add (x y : Hid F) : Hid F := ⟨x.c + y.c, fun s => x.coef s + y.coef s⟩

def smul (k : F) (x : Hid F) : Hid F := ⟨k * x.c, fun s => k * x.coef s⟩

/-- What a padded message stands for: `sent + pad s`. -/
def padded (sent : F) (s : Nat) : Hid F := ⟨sent, fun k => if k = s then 1 else 0⟩

theorem eval_add (n : Nat) (x y : Hid F) (pad : Nat → F) :
    (add x y).eval n pad = x.eval n pad + y.eval n pad := by
  simp only [eval, add]
  have : (fun s => (x.coef s + y.coef s) * pad s) = fun s => x.coef s * pad s + y.coef s * pad s := by
    funext s; grind
  rw [this, psum_add]
  grind

theorem eval_smul (n : Nat) (k : F) (x : Hid F) (pad : Nat → F) :
    (smul k x).eval n pad = k * x.eval n pad := by
  simp only [eval, smul]
  have : (fun s => k * x.coef s * pad s) = fun s => k * (x.coef s * pad s) := by
    funext s; grind
  rw [this, psum_mul_left]
  grind

/-- A message sent as `m + pad s` is the hidden value `padded (m + pad s) s`, and it evaluates to
`m` (characteristic 2). -/
theorem eval_padded (h2 : (2 : F) = 0) (n s : Nat) (hs : s < n) (m : F) (pad : Nat → F) :
    (padded (m + pad s) s).eval n pad = m := by
  simp only [eval, padded]
  have : (fun k => (if k = s then (1 : F) else 0) * pad k) = fun k => if k = s then pad s else 0 := by
    funext k
    by_cases h : k = s
    · subst h; simp only [ite_true]; grind
    · simp only [h, ite_false]; grind
  rw [this, psum_single n s hs]
  grind

/-- The linear query the verifier records for the check `x = 0` (`Σ_s coef s * pad s = c`) holds
of the pads exactly when the clear value is zero (characteristic 2). -/
theorem query_iff (h2 : (2 : F) = 0) (n : Nat) (x : Hid F) (pad : Nat → F) :
    psum n (fun s => x.coef s * pad s) = x.c ↔ x.eval n pad = 0 := by
  simp only [eval]
  constructor
  · intro h; rw [h]; grind
  · intro h; grind

end Hid

end Hidden

section QuadRound

variable {F : Type} [CommRing F]

/-- The reduced claim of a degree-2 sum-check round sent as `(c0, c2)`, from the round's claim
(Rust `hidden::verify_quad_rounds`). -/
def quadNext (claim c0 c2 r : F) : F := c0 + (claim + c2 + c2 * r) * r

/-- In characteristic 2 it is `g(r)` for the quadratic `g = c0 + c1 X + c2 X^2` whose values at `0`
and `1` sum to the claim: that sum is `c1 + c2`, which fixes `c1`. -/
theorem quadNext_eq (h2 : (2 : F) = 0) (c0 c1 c2 r : F) :
    quadNext (c0 + (c0 + c1 + c2)) c0 c2 r = c0 + c1 * r + c2 * (r * r) := by
  simp only [quadNext]
  grind

/-- The same reduction on hidden values. -/
def Hid.quadNext (claim c0 c2 : Hid F) (r : F) : Hid F :=
  Hid.add c0 (Hid.smul r (Hid.add (Hid.add claim c2) (Hid.smul r c2)))

/-- Under any pads the hidden reduction evaluates to the reduction on the values the pads hide: a
hidden round is the transparent round on the hidden values. -/
theorem Hid.eval_quadNext (n : Nat) (claim c0 c2 : Hid F) (r : F) (pad : Nat → F) :
    (Hid.quadNext claim c0 c2 r).eval n pad
      = HiddenAlgebra.quadNext (claim.eval n pad) (c0.eval n pad) (c2.eval n pad) r := by
  simp only [Hid.quadNext, HiddenAlgebra.quadNext, Hid.eval_add, Hid.eval_smul]
  grind

end QuadRound

section View

variable {F : Type} [CommRing F]

/-- A witness's run under fixed coins: its clear messages and its products' factors. -/
structure Clear (F : Type) where
  msg : Nat → F
  a : Nat → F
  b : Nat → F

/-- The pads: one per message, and per product its pad, `alpha` and the cross term's pad. -/
structure Pads (F : Type) where
  msg : Nat → F
  prod : Nat → F
  alpha : Nat → F
  cross : Nat → F

/-- What the verifier sees of a hiding run before the opening. -/
structure View (F : Type) where
  sent : Nat → F
  product : Nat → F
  cross : Nat → F
  opened : Nat → F

def view (e : F) (w : Clear F) (p : Pads F) : View F where
  sent := fun i => w.msg i + p.msg i
  product := fun j => w.a j * w.b j + p.prod j
  cross := fun j => p.alpha j * w.b j + p.cross j
  opened := fun j => e * w.a j + p.alpha j

/-- The pads of `w'` that show the view `w` shows under `p`. -/
def shift (e : F) (w w' : Clear F) (p : Pads F) : Pads F where
  msg := fun i => p.msg i + w.msg i + w'.msg i
  prod := fun j => p.prod j + w.a j * w.b j + w'.a j * w'.b j
  alpha := fun j => p.alpha j + e * w.a j + e * w'.a j
  cross := fun j => p.cross j + p.alpha j * w.b j + (p.alpha j + e * w.a j + e * w'.a j) * w'.b j

/-- **Simulator, part 1.** Two witnesses show the same view under pads related by `shift`. -/
theorem view_shift (h2 : (2 : F) = 0) (e : F) (w w' : Clear F) (p : Pads F) :
    view e w p = view e w' (shift e w w' p) := by
  simp only [view, shift]
  congr 1 <;> funext k <;> grind

/-- **Simulator, part 2.** Shifting back is the identity, so `shift` is a bijection of the pads
and preserves the uniform distribution. -/
theorem shift_shift (h2 : (2 : F) = 0) (e : F) (w w' : Clear F) (p : Pads F) :
    shift e w' w (shift e w w' p) = p := by
  cases p
  simp only [shift]
  congr 1 <;> funext k <;> grind

/-- The tooth: with one pad under two messages, equal views force equal differences of the
messages, whatever the pads. A witness with another difference has no pads that explain the
view, and the view tells the two apart. -/
theorem reused_pad_view_differs (m0 m1 m0' m1' pad pad' : F)
    (h0 : m0 + pad = m0' + pad') (h1 : m1 + pad = m1' + pad') : m0 - m1 = m0' - m1' := by
  grind

end View

section Product

variable {F : Type} [CommRing F]

/-- The product check's two linear checks on the clear values: the opened `z` is `e a + alpha`,
and `z b = e w + t` for the committed product `w` and cross term `t`. -/
def productCheck (e a b w alpha t z : F) : Prop := z = e * a + alpha ∧ z * b = e * w + t

theorem product_check_complete (e a b alpha : F) :
    productCheck e a b (a * b) alpha (alpha * b) (e * a + alpha) := by
  refine ⟨rfl, ?_⟩
  grind

/-- **Soundness.** If the checks hold for two challenges whose difference is a unit, the committed
product is the product of the factors. Every other value is fixed before the challenge, so a
false product passes for at most one challenge of the field. -/
theorem product_check_sound (e e' d a b w alpha t z z' : F) (hd : (e - e') * d = 1)
    (h : productCheck e a b w alpha t z) (h' : productCheck e' a b w alpha t z') : w = a * b := by
  obtain ⟨hz, hc⟩ := h
  obtain ⟨hz', hc'⟩ := h'
  subst hz hz'
  have key : (e - e') * (a * b - w) = 0 := by grind
  have : a * b - w = (e - e') * d * (a * b - w) := by rw [hd]; grind
  have : a * b - w = 0 := by grind
  grind

end Product

/-! ## A satisfiable instance and the tooth on it

`BitVec 1` is a commutative ring with `2 = 0`, so the hypotheses above are met by a ring. On it a
false product (`1 * 1` committed as `0`) fails the check at the challenge `1` whatever the prover
opens, and passes at `0` with a suitable cross term: one challenge of the two. -/

example : (2 : BitVec 1) = 0 := by decide

example (w w' : Clear (BitVec 1)) (p : Pads (BitVec 1)) : view 1 w p = view 1 w' (shift 1 w w' p) :=
  view_shift (by decide) 1 w w' p

example (alpha t z z' : BitVec 1) : ¬ (productCheck 1 1 1 0 alpha t z ∧ productCheck 0 1 1 0 alpha t z') := by
  intro ⟨h, h'⟩
  exact absurd (product_check_sound 1 0 1 1 1 0 alpha t z z' (by decide) h h') (by decide)

example : productCheck (0 : BitVec 1) 1 1 0 1 1 1 := ⟨by decide, by decide⟩

/-- The quadratic round on the instance, and its tooth: without `2 = 0` the reduction is not the
quadratic's value (over `Int`, `g = 1` has `g(0) + g(1) = 2` and `g(1) = 1`, not `3`). -/
example (c0 c1 c2 r : BitVec 1) : quadNext (c0 + (c0 + c1 + c2)) c0 c2 r = c0 + c1 * r + c2 * (r * r) :=
  quadNext_eq (by decide) c0 c1 c2 r

example : quadNext (1 + (1 + 0 + 0)) 1 0 (1 : Int) ≠ 1 + 0 * 1 + 0 * (1 * 1) := by decide

#assert_std_axioms psum_single
#assert_std_axioms Hid.eval_add
#assert_std_axioms Hid.eval_smul
#assert_std_axioms Hid.eval_padded
#assert_std_axioms Hid.query_iff
#assert_std_axioms view_shift
#assert_std_axioms shift_shift
#assert_std_axioms reused_pad_view_differs
#assert_std_axioms product_check_complete
#assert_std_axioms product_check_sound
#assert_std_axioms quadNext_eq
#assert_std_axioms Hid.eval_quadNext

end Dsig.Crypto.HiddenAlgebra
