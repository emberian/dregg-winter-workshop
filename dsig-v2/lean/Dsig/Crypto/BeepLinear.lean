-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# BEEP for two rows of an arbitrary linear code

The geometry behind ePrint 2026/2930, §§3 and 6. A pair of distinct challenges is
a basis. Its two codewords determine a pair of explanations by inverting the
two-by-two matrix of folding weights. The residual of a third codeword plays the
role of the determinant in Lemma 3.8, divided by the nonzero basis determinant.

* `pret_line` bounds the number of pretenders explained by the same pair. Fix
  one of them. Each other pretender uses a different error coordinate of the
  first one, so at most the Hamming radius plus one can occur.
* `off_freq` bounds the number of seeds on which an unexplained triple passes
  the consistency equations, even if the two replies depend on the seed.

Dimension plays no role in these two lemmas. A zero evader is given directly on
the code's image, equivalently on messages via an injective linear encoding.
-/

namespace Dsig.Crypto.Beep

open Dsig.Piop CommRingOps LawfulCommRing Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulField F] {n m D L E : Nat} {Z : Type}

/-- Linear subspace of the words of blocklength `n`. -/
structure Code (F : Type) [LawfulField F] (n : Nat) where
  mem : (Fin n → F) → Prop
  zero_mem : mem (fun _ => zero)
  closed : ∀ (a b : F) (x y : Fin n → F), mem x → mem y →
    mem (fun i => add (mul a (x i)) (mul b (y i)))

abbrev CW (C : Code F n) := {v : Fin n → F // C.mem v}

instance (C : Code F n) : Nonempty (CW C) := ⟨⟨_, C.zero_mem⟩⟩

def combine (C : Code F n) (a b : F) (x y : CW C) : CW C :=
  ⟨_, C.closed a b x.val y.val x.property y.property⟩

/-- The evader has error at most `E / zs.length`, counting seeds with multiplicity. -/
structure ZeroEvader (C : Code F n) (zs : List Z) (m E : Nat) where
  eval : Z → CW C → Fin m → F
  linear : ∀ z a b x y i,
    eval z (combine C a b x y) i = add (mul a (eval z x i)) (mul b (eval z y i))
  rare : ∀ x : CW C, x.val ≠ (fun _ => zero) →
    zs.countP (fun z => decide (∀ i, eval z x i = zero)) ≤ E

/-- Any two distinct folding seeds give independent rows. -/
structure Weights (F : Type) [LawfulField F] where
  left : F → F
  right : F → F
  independent : ∀ a b, a ≠ b →
    sub (mul (left a) (right b)) (mul (right a) (left b)) ≠ zero

/-- All the affine weight pairs of §3, including `(1, α)` and `(1 - α, α)`. -/
def affineWeights (a₁ a₂ d₁ d₂ : F) (h : mul a₁ d₂ ≠ mul a₂ d₁) : Weights F where
  left a := add a₁ (mul a d₁)
  right a := add a₂ (mul a d₂)
  independent a b hab := by
    rw [show sub (mul (add a₁ (mul a d₁)) (add a₂ (mul b d₂)))
        (mul (add a₂ (mul a d₂)) (add a₁ (mul b d₁))) =
        mul (sub (mul a₁ d₂) (mul a₂ d₁)) (sub b a) by field_alg]
    exact LawfulIntegralDomain.mul_ne_zero (fun e => h (eq_of_sub_eq_zero e))
      (fun e => hab (eq_of_sub_eq_zero e).symm)

def lineWeights (F : Type) [LawfulField F] : Weights F where
  left _ := one
  right a := a
  independent a b hab := by
    rw [one_mul, mul_one]
    exact fun e => hab (eq_of_sub_eq_zero e).symm

def mix (w : Weights F) (a x y : F) : F := add (mul (w.left a) x) (mul (w.right a) y)

noncomputable def errors (u v : Fin n → F) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (u i ≠ v i)

/-- List decodability at integral Hamming radius `D = ⌊δ n⌋`. -/
def ListDecodable (C : Code F n) (D L : Nat) : Prop :=
  ∀ u : Fin n → F, ∃ cs : List (CW C), cs.length ≤ L ∧
    ∀ c : CW C, (errors u c.val).length ≤ D → c ∈ cs

/-- Definition 3.2. Failure of correlated agreement on some witnessing set is
equivalent to its failure on the entire set of matching coordinates. -/
def pret (C : Code F n) (w : Weights F) (D : Nat) (u v : Fin n → F) (a : F) (c : CW C) : Prop :=
  (errors (fun i => mix w a (u i) (v i)) c.val).length ≤ D ∧
  ¬ ∃ x y : CW C, ∀ i, mix w a (u i) (v i) = c.val i → u i = x.val i ∧ v i = y.val i

variable {C : Code F n} {zs : List Z}

theorem pret_lists (w : Weights F) (u v : Fin n → F) (hL : ListDecodable C D L) :
    ∀ a, ∃ cs : List (CW C), cs.length ≤ L ∧ ∀ c, pret C w D u v a c → c ∈ cs := by
  intro a
  obtain ⟨cs, hcs, hcover⟩ := hL fun i => mix w a (u i) (v i)
  exact ⟨cs, hcs, fun c hc => hcover c hc.1⟩

/-- Definition 3.3, allowing the prover to choose replies after seeing `z`. -/
def consistent (w : Weights F) (φ : ZeroEvader C zs m E) (b₁ b₂ : Z → Fin m → F)
    (z : Z) (a : F) (c : CW C) : Prop :=
  ∀ i, φ.eval z c i = mix w a (b₁ z i) (b₂ z i)

private def det (w : Weights F) (a b : F) : F :=
  sub (mul (w.left a) (w.right b)) (mul (w.right a) (w.left b))

private def solve (w : Weights F) (a b : F) (p q : CW C) : CW C × CW C :=
  let d := LawfulField.inv (det w a b)
  (combine C (mul d (w.right b)) (mul d (neg (w.right a))) p q,
   combine C (mul d (neg (w.left b))) (mul d (w.left a)) p q)

private theorem recover (w : Weights F) (a b x y : F) (hab : a ≠ b) :
    let d := LawfulField.inv (det w a b)
    add (mul (mul d (w.right b)) (mix w a x y))
      (mul (mul d (neg (w.right a))) (mix w b x y)) = x ∧
    add (mul (mul d (neg (w.left b))) (mix w a x y))
      (mul (mul d (w.left a)) (mix w b x y)) = y := by
  have hd : det w a b ≠ zero := w.independent a b hab
  constructor
  · apply Eq.trans _ (Dsig.Tactics.FieldAlg.mul_inv_mul_cancel_left (det w a b) x hd)
    unfold det mix
    field_alg
  · apply Eq.trans _ (Dsig.Tactics.FieldAlg.mul_inv_mul_cancel_left (det w a b) y hd)
    unfold det mix
    field_alg

/-- At an error of either original row, at most one seed can match the
explanation. This is a property of the folding weights alone. -/
theorem mix_unique (w : Weights F) {a b x y x' y' : F}
    (h : ¬ (x = x' ∧ y = y')) (ha : mix w a x y = mix w a x' y')
    (hb : mix w b x y = mix w b x' y') : a = b := by
  apply Classical.byContradiction
  intro hne
  have h₁ := recover w a b x y hne
  have h₂ := recover w a b x' y' hne
  rw [ha, hb] at h₁
  exact h ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

/-- The third codeword contradicts the explanation of the first two. -/
def off (C : Code F n) (w : Weights F) (p q r : F × CW C) : Prop :=
  let xy := solve w p.1 q.1 p.2 q.2
  p.1 ≠ q.1 ∧ r.2 ≠ combine C (w.left r.1) (w.right r.1) xy.1 xy.2

/-- An injection specified by a relation, with no choice of a default index. -/
private theorem capacity {A I : Type} [DecidableEq I] (R : A → I → Prop)
    (unique : ∀ a b i, R a i → R b i → a = b)
    (xs : List A) (ys : List I) (hn : xs.Nodup)
    (h : ∀ a ∈ xs, ∃ i ∈ ys, R a i) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨i, hi, hai⟩ := h a (by simp)
    obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
    have ht : xs.length ≤ (ys.erase i).length := by
      apply ih _ hn'
      intro b hb
      obtain ⟨j, hj, hbj⟩ := h b (List.mem_cons_of_mem _ hb)
      have hne : j ≠ i := by
        intro e
        subst j
        exact ha ((unique b a i hbj hai) ▸ hb)
      exact ⟨j, (List.mem_erase_of_ne hne).mpr hj, hbj⟩
    rw [List.length_erase_of_mem hi] at ht
    have hy : 0 < ys.length := List.length_pos_of_mem hi
    rw [List.length_cons]
    omega

/-- Count a whole symbol at once, including a vector of entries from an
interleaving. For a fixed explanation, each additional pretender uses
a different mismatch position of the first one. -/
theorem line_capacity {B : Type} (op : F → B → B → B)
    (separate : ∀ {a b : F} {x y x' y' : B}, ¬ (x = x' ∧ y = y') →
      op a x y = op a x' y' → op b x y = op b x' y' → a = b)
    (u v x y : Fin n → B) (xs : List F) (hn : xs.Nodup)
    (hp : ∀ a ∈ xs,
      (errors (fun i => op a (u i) (v i)) (fun i => op a (x i) (y i))).length ≤ D ∧
      ¬ ∀ i, op a (u i) (v i) = op a (x i) (y i) → u i = x i ∧ v i = y i) :
    xs.length ≤ D + 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    let R := fun (b : F) (i : Fin n) =>
      ¬ (u i = x i ∧ v i = y i) ∧ op b (u i) (v i) = op b (x i) (y i)
    have unique : ∀ b c i, R b i → R c i → b = c :=
      fun _ _ _ hb hc => separate hb.1 hb.2 hc.2
    obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
    apply Nat.succ_le_succ
    apply Nat.le_trans _ (hp a (by simp)).1
    apply capacity R unique xs _ hn'
    intro b hb
    have hp' := (hp b (List.mem_cons_of_mem _ hb)).2
    have hex : ∃ i, R b i := by
      apply Classical.byContradiction
      intro h
      apply hp'
      intro i hi
      apply Classical.byContradiction
      intro h'
      exact h ⟨i, h', hi⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ?_⟩, hi⟩
    intro he
    exact ha ((unique b a i hi ⟨hi.1, he⟩) ▸ hb)

/-- Lemma 3.7 for a fixed pair of explanations. -/
theorem explained_le (w : Weights F) (u v : Fin n → F) (x y : CW C)
    (xs : List F) (hn : xs.Nodup)
    (hp : ∀ a ∈ xs, pret C w D u v a (combine C (w.left a) (w.right a) x y)) :
    xs.length ≤ D + 1 := by
  apply line_capacity (mix w) (fun h ha hb => mix_unique w h ha hb) u v x.val y.val xs hn
  intro a ha
  exact ⟨(hp a ha).1, fun h => (hp a ha).2 ⟨x,y,h⟩⟩

/-- Two independent challenges fix the whole pair of codewords, even
when the Hamming test observes a different grouping of coordinates. -/
theorem explanation (w : Weights F) (p q : F × CW C) (hne : p.1 ≠ q.1) :
    ∃ x y : CW C, ∀ a c, ¬ off C w p q (a,c) → c = combine C (w.left a) (w.right a) x y :=
  let xy := solve w p.1 q.1 p.2 q.2
  ⟨xy.1, xy.2, fun _ _ h => Classical.byContradiction fun ne => h ⟨hne, ne⟩⟩

/-- The collinear part of the count in Lemma 3.10. -/
theorem pret_line (C : Code F n) (w : Weights F) (D : Nat) (u v : Fin n → F)
    (p q : F × CW C) (hne : p.1 ≠ q.1) (xs : List F) (f : F → CW C)
    (hn : xs.Nodup) (hp : ∀ a ∈ xs, pret C w D u v a (f a))
    (ho : ∀ a ∈ xs, ¬ off C w p q (a, f a)) : xs.length ≤ D + 1 := by
  obtain ⟨x,y,he⟩ := explanation w p q hne
  apply explained_le w u v x y xs hn
  intro a ha
  rw [← he a (f a) (ho a ha)]
  exact hp a ha

/-- Lemmas 3.8–3.9, in the basis form of Lemma 6.11. The residual is a fixed
nonzero codeword, independent of the seed and the prover's two replies. -/
theorem off_freq (w : Weights F) (φ : ZeroEvader C zs m E) (b₁ b₂ : Z → Fin m → F)
    (p q r : F × CW C) (ho : off C w p q r) :
    zs.countP (fun z => decide (consistent w φ b₁ b₂ z p.1 p.2 ∧
      consistent w φ b₁ b₂ z q.1 q.2 ∧ consistent w φ b₁ b₂ z r.1 r.2)) ≤ E := by
  let xy := solve w p.1 q.1 p.2 q.2
  let prediction := combine C (w.left r.1) (w.right r.1) xy.1 xy.2
  let residual := combine C one (neg one) r.2 prediction
  have hn : residual.val ≠ (fun _ => zero) := by
    intro hz
    apply ho.2
    apply Subtype.ext
    funext i
    apply eq_of_sub_eq_zero
    have hi := congrFun hz i
    change add (mul one (r.2.val i)) (mul (neg one) (prediction.val i)) = zero at hi
    rw [one_mul, neg_mul, one_mul, ← sub_eq_add_neg] at hi
    exact hi
  apply Nat.le_trans _ (φ.rare residual hn)
  apply List.countP_mono_left
  intro z _ hz
  obtain ⟨hp, hq, hr⟩ := of_decide_eq_true hz
  apply decide_eq_true
  intro i
  have hb := recover w p.1 q.1 (b₁ z i) (b₂ z i) ho.1
  have hx : φ.eval z xy.1 i = b₁ z i := by
    simp only [xy, solve, φ.linear, hp i, hq i]
    exact hb.1
  have hy : φ.eval z xy.2 i = b₂ z i := by
    simp only [xy, solve, φ.linear, hp i, hq i]
    exact hb.2
  simp only [residual, prediction, φ.linear, hr i, hx, hy, mix, one_mul, neg_mul, add_right_neg]

/-- Two zero codewords determine the zero explanation. Any nonzero
third codeword contradicts it at every third challenge. -/
theorem off_of_zero_pair (w : Weights F) (a b c : F) (hab : a ≠ b)
    (r : CW C) (hr : r.val ≠ (fun _ => zero)) :
    off C w (a, ⟨_, C.zero_mem⟩) (b, ⟨_, C.zero_mem⟩) (c, r) := by
  refine ⟨hab, fun h => hr ?_⟩
  change r = _ at h
  rw [h]
  funext i
  simp [solve, combine, mul_zero, add_zero]

namespace Repetition

/-- The length-three repetition code. -/
def code (F : Type) [LawfulField F] : Code F 3 where
  mem f := ∀ i j, f i = f j
  zero_mem := fun _ _ => rfl
  closed a b x y hx hy i j := by simp only [hx i j, hy i j]

def word (a : F) : CW (code F) := ⟨fun _ => a, fun _ _ => rfl⟩

private theorem two_matches (u v : Fin 3 → F) (a c : F) (i j k : Fin 3)
    (cover : ∀ t, t = i ∨ t = j ∨ t = k)
    (hi : mix (lineWeights F) a (u i) (v i) = c)
    (hj : mix (lineWeights F) a (u j) (v j) = c)
    (hne : ¬ (u i = u j ∧ v i = v j)) :
    pret (code F) (lineWeights F) 1 u v a (word c) := by
  constructor
  · apply List.Nodup.length_le_of_subset (l₂ := [k])
      ((List.nodup_finRange 3).sublist List.filter_sublist)
    intro t ht
    have h := of_decide_eq_true (List.mem_filter.mp ht).2
    rcases cover t with rfl | rfl | rfl
    · exact False.elim (h hi)
    · exact False.elim (h hj)
    · exact List.mem_singleton.mpr rfl
  · rintro ⟨x,y,h⟩
    exact hne ⟨(h i hi).1.trans ((x.property i j).trans (h j hj).1.symm),
      (h i hi).2.trans ((y.property i j).trans (h j hj).2.symm)⟩

/-- The folded entries are 0, α and 2−α. Three challenges yield
three pretenders, more than the radius plus one. The three do not
share an explanation. A bound on a *single* line would miss this. -/
#tooth three_pretenders : (add one one : F) ≠ zero →
    let u : Fin 3 → F := fun i => if i = 2 then add one one else zero
    let v : Fin 3 → F := fun i => if i = 0 then zero else if i = 1 then one else neg one
    let w := lineWeights F
    pret (code F) w 1 u v zero (word zero) ∧
    pret (code F) w 1 u v (add one one) (word zero) ∧
    pret (code F) w 1 u v one (word one) ∧
    off (code F) w (zero, word zero) (add one one, word zero) (one, word one) := by
  intro h₂ u v w
  refine ⟨two_matches u v _ _ 0 1 2 (by decide) ?_ ?_ ?_,
    two_matches u v _ _ 0 2 1 (by decide) ?_ ?_ ?_,
    two_matches u v _ _ 1 2 0 (by decide) ?_ ?_ ?_,
    off_of_zero_pair w _ _ _ (Ne.symm h₂) _ (fun e =>
      LawfulIntegralDomain.zero_ne_one (congrFun e 0).symm)⟩
  all_goals simp [mix, lineWeights, u, v, Ne.symm h₂, LawfulIntegralDomain.zero_ne_one] <;> field_alg

end Repetition

#assert_std_axioms Repetition.three_pretenders affineWeights pret_lists pret_line off_freq

end Dsig.Crypto.Beep
