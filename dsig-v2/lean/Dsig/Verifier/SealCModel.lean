import Dsig.Verifier.SealC
import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.FieldAlg

/-! # What the compiled product check states

`Dsig.Verifier.SealC.check` (`se_seal`) at a model whose handles are field elements: the value
of each carried handle under the mask bank `b` (a factor's value, a slot's pad), the products,
cross terms and opened values the proof sent, and the challenge `e` the transcript drew.

* `Env`, `St`, `model`: the model instance. `factor j i` is factor `i` of product `j` under the
  bank, `slot s` is `b s`, `recv` pushes the proof's message, `draw` pushes `e`, `assertZero`
  accumulates whether its value is zero.
* `opensAt`, `tiesAt`: product `j`'s two facts in the field, `a e + b(s + 1) + z_j` and
  `b z_j + (w_j + b s) e + (x_j + b(s + 2))` with `s = base + sends + 3 j`.
* `check_ok`: on words whose slot arithmetic does not wrap (`WordsOk`), the check accepts iff
  every product's two facts are zero; the scratch list is the products, the cross terms, `e`
  and the opened values.
* `check_binds`: when the check accepts, each product's wire under the bank `W_j` is the product
  of its factors, or `e` is the one value `(b α - X_j) / (W_j - a b)`, which is fixed by what the
  transcript absorbed before `e` was drawn.
* `fold_ok`: the bank fold (`SealC.fold`, `se_fold`) on `n ≥ 1` queries accepts iff
  `Σ_{i < n} e^i q_i = 0` (`psum`), `q_i` query `i`'s value under the bank and `e` the drawn `λ`.
* `fold_binds`: when some query is not zero under the bank, at most `n - 1` of any distinct values
  of `λ` make the fold accept (they are roots of `Σ q_i X^i`, `psum_eq_eval`).

The theorem is about the definition `se_seal` runs, at this model. That the facts being zero
under the bank binds each product (`w_j` is `a b` except when `e` is one of few values) is
`Dsig.Crypto.HiddenAlgebra`'s product check; the bank is what the opening proves. -/

namespace Dsig.Verifier.SealCModel

open Dsig.Verifier.SealC (checkFrom check opens ties sub_succ_lt foldFrom fold)
open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-- The environment: the run's words (`base, sends, p`), the proof's messages by tag (`0` the
products, `1` the cross terms, `2` the opened values), the drawn `e`, the factors' values under
the bank by product and side, and the bank. -/
structure Env (F : Type) where
  w : UInt64 → UInt64
  msg : Nat → List F
  e : F
  fac : Nat → Nat → F
  bank : Nat → F
  /-- The bank queries' values under the bank (the bank fold's `query i`). -/
  q : Nat → F

/-- The scratch list and whether every check so far held. -/
structure St (F : Type) where
  s : List F
  ok : Bool

abbrev Model (_ : Env F) : Type := F
abbrev Tok (_ : Env F) : Type := St F

noncomputable instance model (env : Env F) : SealC.Ops (Model env) (Tok env) where
  mul a b := (mul a b : F)
  add a b := (add a b : F)
  word := env.w
  get t i := t.s.getD i.toNat zero
  recv t tag k := { t with s := t.s ++ (List.range k.toNat).map fun i => (env.msg tag.toNat).getD i zero }
  draw t := { t with s := t.s ++ [env.e] }
  assertZero t h := { t with ok := t.ok && @decide ((h : F) = zero) (Classical.propDecidable _) }
  factor j i := env.fac j.toNat i.toNat
  slot s := env.bank s.toNat
  query i := env.q i.toNat

variable {env : Env F}

/-- Entry `i` of message `tag`, zero past it. -/
def m (env : Env F) (tag i : Nat) : F := (env.msg tag).getD i zero

/-- Product `j`'s first fact under the bank, its slots from `o = base + sends`. -/
def opensAt (env : Env F) (o j : Nat) : F :=
  add (add (mul (env.fac j 0) env.e) (env.bank (o + 3 * j + 1))) (m env 2 j)

/-- Product `j`'s second fact under the bank. -/
def tiesAt (env : Env F) (o j : Nat) : F :=
  add (add (mul (env.fac j 1) (m env 2 j)) (mul (add (m env 0 j) (env.bank (o + 3 * j))) env.e))
    (add (m env 1 j) (env.bank (o + 3 * j + 2)))

/-- The slot arithmetic of the words does not wrap: `base + sends + 3 p + 2` and `3 p + 1` fit
in a word. -/
def WordsOk (env : Env F) : Prop :=
  (env.w 0).toNat + (env.w 1).toNat + 3 * (env.w 2).toNat + 2 < 2 ^ 64

/-- The scratch list the check reads: the products, the cross terms, `e`, the opened values. -/
def scr (env : Env F) (p : Nat) : List F :=
  (List.range p).map (m env 0) ++ (List.range p).map (m env 1) ++ [env.e] ++ (List.range p).map (m env 2)

theorem scr_get_lo (p j : Nat) (hj : j < p) : (scr env p).getD j zero = m env 0 j := by
  simp [scr, List.getD_eq_getElem?_getD, List.getElem?_append_left, hj, List.length_range]

theorem scr_get_mid (p j : Nat) (hj : j < p) : (scr env p).getD (p + j) zero = m env 1 j := by
  simp only [scr, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_append_left, hj]

theorem scr_get_e (p : Nat) : (scr env p).getD (2 * p) zero = env.e := by
  simp only [scr, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  simp [show 2 * p - p - p = 0 by omega]

theorem scr_get_hi (p j : Nat) (hj : j < p) : (scr env p).getD (2 * p + 1 + j) zero = m env 2 j := by
  simp only [scr, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  simp [show 2 * p + 1 + j - p - p - 1 = j by omega, hj]

/-- Each product's facts in order from `j`, as `checkFrom` states them. -/
noncomputable def allFrom (env : Env F) (o p : Nat) (j : Nat) : Bool :=
  if j < p then
    (@decide (opensAt env o j = zero) (Classical.propDecidable _) &&
      @decide (tiesAt env o j = zero) (Classical.propDecidable _)) && allFrom env o p (j + 1)
  else true
termination_by p - j

theorem allFrom_iff (o p j : Nat) :
    allFrom env o p j = true ↔ ∀ k, j ≤ k → k < p → opensAt env o k = zero ∧ tiesAt env o k = zero := by
  induction h : p - j generalizing j with
  | zero =>
    rw [allFrom, if_neg (by omega)]
    exact ⟨fun _ k hk hk' => absurd hk' (by omega), fun _ => rfl⟩
  | succ n ih =>
    rw [allFrom, if_pos (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [ih (j + 1) (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩ k hk hk'
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨h1, h2⟩
      · exact hr k hlt hk'
    · intro hall
      exact ⟨hall j (Nat.le_refl _) (by omega), fun k hk hk' => hall k (by omega) hk'⟩

theorem u_toNat_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem u_toNat_mul {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

/-- **The loop**: from `j ≤ p`, on the scratch list `scr env p`, `checkFrom` keeps the list and
accumulates `allFrom`. -/
theorem checkFrom_eq (hw : WordsOk env) (j : UInt64) (t : Tok env) (hs : t.s = scr env (env.w 2).toNat)
    (hj : j.toNat ≤ (env.w 2).toNat) :
    checkFrom (Model env) (env.w 0 + env.w 1) (env.w 2) j t
      = { t with ok := t.ok && allFrom env ((env.w 0).toNat + (env.w 1).toNat) (env.w 2).toNat j.toNat } := by
  have hp := (env.w 2).toNat_lt
  induction h : (env.w 2).toNat - j.toNat generalizing j t with
  | zero =>
    have hge : ¬ j < env.w 2 := fun hlt => by have := UInt64.lt_iff_toNat_lt.1 hlt; omega
    rw [checkFrom]; simp only [hge, dif_neg, not_false_eq_true]
    rw [allFrom, if_neg (show ¬ j.toNat < (env.w 2).toNat by omega)]; simp
  | succ n ih =>
    have hlt : j < env.w 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := u_toNat_add (by simp; omega)
    rw [checkFrom]; simp only [hlt, dif_pos]
    unfold WordsOk at hw
    have e3j : (3 * j).toNat = 3 * j.toNat := u_toNat_mul (by simp; omega)
    have eo : (env.w 0 + env.w 1).toNat = (env.w 0).toNat + (env.w 1).toNat := u_toNat_add (by omega)
    have es : (env.w 0 + env.w 1 + 3 * j).toNat = (env.w 0).toNat + (env.w 1).toNat + 3 * j.toNat := by
      rw [u_toNat_add (by rw [eo, e3j]; omega), eo, e3j]
    have es1 : (env.w 0 + env.w 1 + 3 * j + 1).toNat = (env.w 0).toNat + (env.w 1).toNat + 3 * j.toNat + 1 := by
      rw [u_toNat_add (by rw [es]; simp; omega), es]; simp
    have es2 : (env.w 0 + env.w 1 + 3 * j + 2).toNat = (env.w 0).toNat + (env.w 1).toNat + 3 * j.toNat + 2 := by
      rw [u_toNat_add (by rw [es]; simp; omega), es]; simp
    have e2p : (2 * env.w 2).toNat = 2 * (env.w 2).toNat := u_toNat_mul (by simp; omega)
    have ez : (2 * env.w 2 + 1 + j).toNat = 2 * (env.w 2).toNat + 1 + j.toNat := by
      rw [u_toNat_add (by rw [u_toNat_add (by rw [e2p]; simp; omega), e2p]; simp; omega),
        u_toNat_add (by rw [e2p]; simp; omega), e2p]; simp
    have epj : (env.w 2 + j).toNat = (env.w 2).toNat + j.toNat := u_toNat_add (by omega)
    have hpj : j.toNat < (env.w 2).toNat := by omega
    have ho : (opens (H := Model env) (T := Tok env) (env.w 0 + env.w 1 + 3 * j) (SealC.Ops.get t (2 * env.w 2))
        (SealC.Ops.get t (2 * env.w 2 + 1 + j)) j : Model env)
        = opensAt env ((env.w 0).toNat + (env.w 1).toNat) j.toNat := by
      show add (add (mul (env.fac j.toNat 0) (t.s.getD (2 * env.w 2).toNat zero))
        (env.bank (env.w 0 + env.w 1 + 3 * j + 1).toNat)) (t.s.getD (2 * env.w 2 + 1 + j).toNat zero) = _
      rw [hs, e2p, scr_get_e, ez, scr_get_hi _ _ hpj, es1]; rfl
    have ht : (ties (H := Model env) (T := Tok env) (env.w 0 + env.w 1 + 3 * j) (SealC.Ops.get t (2 * env.w 2))
        (SealC.Ops.get t (2 * env.w 2 + 1 + j)) (SealC.Ops.get t j) (SealC.Ops.get t (env.w 2 + j)) j : Model env)
        = tiesAt env ((env.w 0).toNat + (env.w 1).toNat) j.toNat := by
      show add (add (mul (env.fac j.toNat 1) (t.s.getD (2 * env.w 2 + 1 + j).toNat zero))
          (mul (add (t.s.getD j.toNat zero) (env.bank (env.w 0 + env.w 1 + 3 * j).toNat))
            (t.s.getD (2 * env.w 2).toNat zero)))
        (add (t.s.getD (env.w 2 + j).toNat zero) (env.bank (env.w 0 + env.w 1 + 3 * j + 2).toNat)) = _
      rw [hs, e2p, scr_get_e, ez, scr_get_hi _ _ hpj, scr_get_lo _ _ hpj, epj, scr_get_mid _ _ hpj, es, es2]; rfl
    rw [ih (j + 1) _ (by simp [SealC.Ops.assertZero, hs]) (by omega) (by omega)]
    simp only [ho, ht]
    simp only [SealC.Ops.assertZero, hj1]
    conv => rhs; rw [allFrom, if_pos hpj]
    simp only [Bool.and_assoc]

/-- **What the compiled product check accepts**: from an empty scratch list, on words whose slot
arithmetic does not wrap, `check` accepts iff every product's two facts are zero under the bank;
with no product it changes nothing. -/
theorem check_eq (t : Tok env) :
    check (Model env) t = if env.w 2 == 0 then t else
      checkFrom (Model env) (env.w 0 + env.w 1) (env.w 2) 0
        (SealC.Ops.recv (Model env) (SealC.Ops.draw (Model env) (SealC.Ops.recv (Model env)
          (SealC.Ops.recv (Model env) t 0 (env.w 2)) 1 (env.w 2))) 2 (env.w 2)) := rfl

/-- **What the compiled product check accepts**: from an empty scratch list, on words whose slot
arithmetic does not wrap, `check` accepts iff every product's two facts are zero under the bank;
with no product it changes nothing. -/
theorem check_ok (hw : WordsOk env) :
    (check (Model env) (⟨[], true⟩ : Tok env)).ok = true ↔
      ∀ j, j < (env.w 2).toNat →
        opensAt env ((env.w 0).toNat + (env.w 1).toNat) j = zero ∧
          tiesAt env ((env.w 0).toNat + (env.w 1).toNat) j = zero := by
  rw [check_eq]
  by_cases h0 : env.w 2 == 0
  · have hp : (env.w 2).toNat = 0 := by
      have := beq_iff_eq.1 h0; rw [this]; rfl
    rw [if_pos h0]
    exact ⟨fun _ j hj => absurd hj (by omega), fun _ => rfl⟩
  · rw [if_neg h0]
    have hs : (SealC.Ops.recv (Model env) (SealC.Ops.draw (Model env) (SealC.Ops.recv (Model env)
        (SealC.Ops.recv (Model env) (⟨[], true⟩ : Tok env) 0 (env.w 2)) 1 (env.w 2))) 2 (env.w 2)).s
        = scr env (env.w 2).toNat := by
      simp only [SealC.Ops.recv, SealC.Ops.draw, scr, List.nil_append, List.append_assoc]
      rfl
    rw [checkFrom_eq hw 0 _ hs (by simp)]
    show (true && allFrom env _ _ (0 : UInt64).toNat) = true ↔ _
    rw [Bool.true_and, UInt64.toNat_zero, allFrom_iff]
    exact ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩

/-! ## The product check binds each product -/

/-- The two facts of one product leave `e` one value when the wire is not the product: with
`a e + α + z = 0` and `b z + W e + X = 0`, `e (W - a b) = b α - X`. -/
theorem facts_bind {K : Type} [LawfulCommRing K] (a b α z W X e : K)
    (h1 : add (add (mul a e) α) z = zero) (h2 : add (add (mul b z) (mul W e)) X = zero) :
    mul e (sub W (mul a b)) = sub (mul b α) X := by
  apply eq_of_sub_eq_zero
  have : sub (mul e (sub W (mul a b))) (sub (mul b α) X)
      = sub (add (add (mul b z) (mul W e)) X) (mul b (add (add (mul a e) α) z)) := by
    field_alg
  rw [this, h1, h2, mul_zero, sub_self]

/-- **The compiled product check binds each product.** If `check` (what `se_seal` runs) accepts at
the model from an empty scratch list, on words whose slot arithmetic does not wrap, then for each
product `j` (slots from `s = base + sends + 3 j`) the padded wire's value under the bank,
`W_j = w_j + b(s)`, is the product of the factors' values `a b`, or `e` is the one value
`(b · b(s + 1) - X_j) / (W_j - a b)` with `X_j = x_j + b(s + 2)`. Every term of that value (the
factors, the bank, the products and cross terms) is fixed before the transcript draws `e`, so the
second case is the event `HiddenAlgebra.product_check_sound` bounds by `1 / |F|` per product.
Hypotheses: `hw` by the caller's shape (the slots are bank slots); `h` the check's verdict. -/
theorem check_binds {K : Type} [LawfulField K] (env : Env K) (hw : WordsOk env)
    (h : (check (Model env) (⟨[], true⟩ : Tok env)).ok = true) (j : Nat) (hj : j < (env.w 2).toNat) :
    let s := (env.w 0).toNat + (env.w 1).toNat + 3 * j
    let W := add (m env 0 j) (env.bank s)
    let ab := mul (env.fac j 0) (env.fac j 1)
    W = ab ∨
      env.e = mul (sub (mul (env.fac j 1) (env.bank (s + 1))) (add (m env 1 j) (env.bank (s + 2))))
        (LawfulField.inv (sub W ab)) := by
  intro s W ab
  obtain ⟨h1, h2⟩ := (check_ok hw).1 h j hj
  have hb := facts_bind (env.fac j 0) (env.fac j 1) (env.bank (s + 1)) (m env 2 j) W
    (add (m env 1 j) (env.bank (s + 2))) env.e h1 h2
  by_cases hW : W = ab
  · exact Or.inl hW
  · right
    have hne : sub W ab ≠ zero := fun h0 => hW (eq_of_sub_eq_zero h0)
    rw [← hb, mul_assoc, LawfulField.mul_inv_cancel _ hne, mul_one]

/-! ## The bank fold -/

/-- `λ^k`. -/
def pw (lam : F) : Nat → F
  | 0 => one
  | k + 1 => mul (pw lam k) lam

/-- `Σ_{i < n} λ^i q_i`. -/
def psum (q : Nat → F) (lam : F) : Nat → F
  | 0 => zero
  | n + 1 => add (psum q lam n) (mul (pw lam n) (q n))

theorem foldFrom_eq (n : UInt64) (i : UInt64) (hi : i ≤ n) :
    foldFrom (Model env) (T := Tok env) n env.e i (psum env.q env.e i.toNat) (pw env.e i.toNat)
      = psum env.q env.e n.toNat := by
  induction h : (n - i).toNat generalizing i with
  | zero =>
    have : i = n := by
      have := UInt64.le_iff_toNat_le.1 hi
      rw [UInt64.toNat_sub_of_le _ _ hi] at h
      exact UInt64.toNat_inj.1 (by omega)
    subst this
    rw [foldFrom]; simp
  | succ k ih =>
    have hlt : i < n := by
      rcases UInt64.le_iff_lt_or_eq.1 hi with h' | h'
      · exact h'
      · subst h'; simp at h
    have hn := UInt64.lt_iff_toNat_lt.1 hlt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; have := n.toNat_lt; omega
    rw [foldFrom, dif_pos hlt]
    have e1 : (add (psum env.q env.e i.toNat) (mul (pw env.e i.toNat) (env.q i.toNat)) : F)
        = psum env.q env.e (i + 1).toNat := by rw [hi1]; rfl
    have e2 : (mul (pw env.e i.toNat) env.e : F) = pw env.e (i + 1).toNat := by rw [hi1]; rfl
    have h' := h
    rw [UInt64.toNat_sub_of_le _ _ hi] at h'
    have := ih (i + 1) (UInt64.le_iff_toNat_le.2 (by omega))
      (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi1]; omega)
    rw [← e1, ← e2] at this
    exact this

/-- **What the compiled bank fold accepts**: on `n ≥ 1` queries (the word `0`), from an empty
scratch list, `fold` draws `e` and accepts iff `Σ_{i < n} e^i q_i = 0` under the bank. About the
definition `se_fold` runs, at this model. That this binds every `q_i = 0` except for at most
`n - 1` values of `e` is the one-variable root bound; the bank is what the opening proves. -/
theorem fold_ok (hn : env.w 0 ≠ 0) :
    (fold (Model env) (⟨[], true⟩ : Tok env)).ok = true ↔ psum env.q env.e (env.w 0).toNat = zero := by
  have hb : (env.w 0 == 0) = false := by simp [hn]
  have h1 : (1 : UInt64) ≤ env.w 0 := by
    apply UInt64.le_iff_toNat_le.2
    have : (env.w 0).toNat ≠ 0 := fun h => hn (UInt64.toNat_inj.1 (by simpa using h))
    simp; omega
  have hq0 : (env.q (0 : UInt64).toNat : F) = psum env.q env.e (1 : UInt64).toNat := by
    show env.q 0 = add zero (mul one (env.q 0))
    rw [zero_add, one_mul]
  have hl : (env.e : F) = pw env.e (1 : UInt64).toNat := by
    show env.e = mul one env.e
    rw [one_mul]
  have hw0 : (SealC.Ops.word (Model env) 0 == 0) = false := hb
  unfold fold
  simp only []
  rw [hw0]
  change (true && @decide (foldFrom (Model env) (T := Tok env) (env.w 0) env.e 1 (env.q (0 : UInt64).toNat)
      env.e = zero) (Classical.propDecidable _)) = true ↔ _
  have e := foldFrom_eq (env := env) (env.w 0) 1 h1
  rw [← hq0, ← hl] at e
  simp only [Bool.true_and, decide_eq_true_eq, e]

/-! ## The bank fold binds every query -/

/-- `Σ_{i < n+1} λ^i q_i = q_0 + λ Σ_{i < n} λ^i q_{i+1}`. -/
theorem psum_succ' (q : Nat → F) (lam : F) (n : Nat) :
    psum q lam (n + 1) = add (q 0) (mul lam (psum (fun i => q (i + 1)) lam n)) := by
  induction n with
  | zero => show add zero (mul one (q 0)) = add (q 0) (mul lam zero); field_alg
  | succ n ih =>
    show add (psum q lam (n + 1)) (mul (mul (pw lam n) lam) (q (n + 1)))
      = add (q 0) (mul lam (add (psum (fun i => q (i + 1)) lam n) (mul (pw lam n) (q (n + 1)))))
    rw [ih]; field_alg

/-- The fold's sum is the polynomial with coefficients `q_0 .. q_{n-1}` at `λ` (Horner's form,
`UniPoly.eval`). -/
theorem psum_eq_eval (q : Nat → F) (lam : F) (n : Nat) :
    psum q lam n = UniPoly.eval ⟨(List.range n).map q⟩ lam := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [psum_succ', ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- **The compiled bank fold binds every query.** Fix the queries' values under the bank
(`env.q`, which the transcript fixes before it draws `λ`) and suppose one of the `n ≥ 1` of them is
not zero. Then among any distinct candidate values of `λ` at most `n - 1` make `fold` (what
`se_fold` runs, at its model with `e := λ`) accept: they are roots of the nonzero polynomial
`Σ_{i < n} q_i X^i`. So acceptance at a `λ` drawn after the queries implies every query is zero
under the bank except with probability `(n - 1) / |F|`. Hypotheses: `hn` and `hq` are what is
being bounded (the word `0` the queries' count, some query nonzero); `hS` that the candidates are
distinct. About the definition that runs, at its model. -/
theorem fold_binds {K : Type} [LawfulField K] [DecidableEq K] (env : Env K) (hn : env.w 0 ≠ 0)
    (hq : ∃ i < (env.w 0).toNat, env.q i ≠ zero) (S : List K) (hS : S.Nodup) :
    (S.filter fun l => (fold (Model { env with e := l }) (⟨[], true⟩ : Tok { env with e := l })).ok).length
      ≤ (env.w 0).toNat - 1 := by
  have hcongr : (S.filter fun l => (fold (Model { env with e := l })
      (⟨[], true⟩ : Tok { env with e := l })).ok)
      = S.filter fun l => decide (UniPoly.eval ⟨(List.range (env.w 0).toNat).map env.q⟩ l = zero) := by
    apply List.filter_congr
    intro l _
    have h := fold_ok (env := { env with e := l }) hn
    rw [psum_eq_eval] at h
    simp only [] at h
    by_cases hz : UniPoly.eval ⟨(List.range (env.w 0).toNat).map env.q⟩ l = zero
    · rw [decide_eq_true hz]; exact h.2 hz
    · rw [decide_eq_false hz]; exact Bool.eq_false_iff.2 fun h' => hz (h.1 h')
  rw [hcongr]
  obtain ⟨i, hi, hne⟩ := hq
  have hpos : 0 < (env.w 0).toNat := by omega
  exact schwartzZippel_roots_le_deg ((env.w 0).toNat - 1) _ S hS (by simp; omega)
    ⟨env.q i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hne⟩

end Dsig.Verifier.SealCModel

#assert_std_axioms Dsig.Verifier.SealCModel.check_ok Dsig.Verifier.SealCModel.fold_ok
  Dsig.Verifier.SealCModel.facts_bind Dsig.Verifier.SealCModel.check_binds
  Dsig.Verifier.SealCModel.psum_eq_eval Dsig.Verifier.SealCModel.fold_binds
