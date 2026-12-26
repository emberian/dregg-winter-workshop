-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BeepProximity
import Dsig.Crypto.BeepReduction

/-!
# The BEEP reduction (ePrint 2026/2930, Construction 4.1 and Theorem 4.3)

Construction 4.1 as a `Reduction` of three rounds, from a claim on two bundles of `k` interleaved
words to a claim on their fold, and its round-by-round knowledge soundness with relaxation.

**The statements.** A codeword stands for its message: a linear claim `⟨𝐟, 𝐯⟩ = μ` is a linear
functional on the code (`Functional`), as the zero evader of `BeepLinear` is a map on codewords.
`PairClaim` is a statement of `ℛ_{𝒞^{≡2}}`, with `𝒞` the `k`-row interleaving `Columns.code C k`,
and `Claim` one of `ℛ_𝒞`. `PairNear D` and `Near D` are the relaxed relations of Definition 4.2 at
Hamming radius `D`, counted in columns; at `D = 0` they are the relations themselves.

**The protocol** (`reduction`). Round 1: the verifier draws a seed `z`. Round 2: the prover sends
`𝐛₁, 𝐛₂` and the three coefficients of `h`; the verifier draws `α`. Round 3: the verifier draws
`γ ∈ S^{m+1}`. The check is `h(0) + h(1) = μ`; the new claim (`outClaim`) is on the fold
`(1-α)·f₁ + α·f₂`, of the functional `γ·(𝐯_α, φ_z)` with value `γ·(h(α), (1-α)·𝐛₁ + α·𝐛₂)`.

**Soundness** (`knowledge`, Appendix A). The state after `z` is "more than `D + 1` challenges admit
a consistent pretender for some replies (`Heavy`), or the witness is in the relaxed relation";
after `α` it is `Heavy` or `Folded`; after `γ` it is the check and the relaxed relation of the new
claim. The extractor of round 2 (`ext`) is the erasure decoding of the paper: the two codewords
that agree with the bundles wherever the witness agrees with the fold.

* `flip₁`: `Columns.beep_support`, Theorem 3.4.
* `flip₂`, `round₂`, `count₂`: outside the at most `D + 1` pretender challenges and the two roots
  of each `h_𝐰' - h`, `𝐰'` in the list of the pair, the extracted pair is in the relation.
* `flip₃`, `count₃`: a codeword of the list with a wrong value passes a batching challenge on
  one hyperplane.
* `within`, `binary_rbr`: the three counts over the numbers of challenges are at most the entries
  of `Params.Row.binary`.
* `complete`: the honest prover's run passes the check and names a true claim.
-/

namespace Dsig.Crypto.Beep.Fold

open Classical Dsig.Piop CommRingOps LawfulCommRing Dsig.Crypto.LiftWhir Dsig.ConcreteSecurity

set_option autoImplicit false

noncomputable section

variable {F Z : Type} [LawfulField F] {n k m : Nat}

/-! ## Weights, claims and relations -/

/-- The weights `(1 - α, α)` of Construction 4.1. -/
def weights (F : Type) [LawfulField F] : Weights F where
  left a := sub one a
  right a := a
  independent a b hab := by
    rw [show sub (mul (sub one a) b) (mul a (sub one b)) = sub b a by field_alg]
    exact fun e => hab (eq_of_sub_eq_zero e).symm

theorem left_eq (a : F) : (weights F).left a = sub one a := rfl
theorem right_eq (a : F) : (weights F).right a = a := rfl
theorem mix_eq (a x y : F) : mix (weights F) a x y = add (mul (sub one a) x) (mul a y) := rfl

/-- A codeword of the `k`-row interleaving. -/
abbrev Bundle (C : Code F n) (k : Nat) := CW (Columns.code C k)

/-- A linear functional on a code: the claim `⟨𝐟, 𝐯⟩` as a function of the codeword of `𝐟`. -/
structure Functional {N : Nat} (K : Code F N) where
  app : CW K → F
  linear : ∀ a b x y, app (combine K a b x y) = add (mul a (app x)) (mul b (app y))

/-- A statement of `ℛ_{𝒞^{≡2}}`: the two bundles `u`, `v` and the claim
`⟨𝐟₁, 𝐯₁⟩ + ⟨𝐟₂, 𝐯₂⟩ = μ`. -/
structure PairClaim (C : Code F n) (k : Nat) where
  μ : F
  v₁ : Functional (Columns.code C k)
  v₂ : Functional (Columns.code C k)
  u : Fin n → Fin k → F
  v : Fin n → Fin k → F

/-- A statement of `ℛ_𝒞`: the bundle `f` and the claim `⟨𝐟, 𝐯⟩ = μ`. -/
structure Claim (C : Code F n) (k : Nat) where
  μ : F
  v : Functional (Columns.code C k)
  f : Fin n → Fin k → F

/-- Definition 4.2 for two bundles: at most `D` columns of the pair differ from the two
codewords, and the codewords meet the claim. -/
def PairNear {C : Code F n} (D : Nat) (x : PairClaim C k) (p : Bundle C k × Bundle C k) : Prop :=
  (errors (fun i => (x.u i, x.v i)) (fun i => (Columns.read p.1 i, Columns.read p.2 i))).length ≤ D ∧
    add (x.v₁.app p.1) (x.v₂.app p.2) = x.μ

/-- Definition 4.2: at most `D` columns differ from the codeword, which meets the claim. -/
def Near {C : Code F n} (D : Nat) (x : Claim C k) (c : Bundle C k) : Prop :=
  (errors x.f (Columns.read c)).length ≤ D ∧ x.v.app c = x.μ

theorem errors_mono {A B : Type} (f g : Fin n → A) (f' g' : Fin n → B)
    (h : ∀ i, f i ≠ g i → f' i ≠ g' i) : (errors f g).length ≤ (errors f' g').length := by
  unfold errors
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ hi
  exact decide_eq_true (h i (of_decide_eq_true hi))

theorem pair_eq {A B : Type} {a a' : A} {b b' : B} (h₁ : a = a') (h₂ : b = b') :
    (a, b) = (a', b') := by rw [h₁, h₂]

theorem read_combine (C : Code F n) (a : F) (p q : Bundle C k) (i : Fin n) :
    Columns.read (combine (Columns.code C k) ((weights F).left a) ((weights F).right a) p q) i =
      Columns.fold (weights F) a (Columns.read p i) (Columns.read q i) := rfl

/-! ## The sum-check polynomial -/

/-- `c₀ + c₁·a + c₂·a²`. -/
def quad (c₀ c₁ c₂ a : F) : F := add c₀ (mul a (add c₁ (mul a c₂)))

/-- The coefficients of `h(X) = ⟨(1-X)·𝐟₁ + X·𝐟₂, (1-X)·𝐯₁ + X·𝐯₂⟩`. -/
def sum₀ {C : Code F n} (x : PairClaim C k) (p _q : Bundle C k) : F := x.v₁.app p

def sum₁ {C : Code F n} (x : PairClaim C k) (p q : Bundle C k) : F :=
  sub (add (x.v₁.app q) (x.v₂.app p)) (add (x.v₁.app p) (x.v₁.app p))

def sum₂ {C : Code F n} (x : PairClaim C k) (p q : Bundle C k) : F :=
  add (sub (x.v₁.app p) (add (x.v₁.app q) (x.v₂.app p))) (x.v₂.app q)

/-- The folded functional of the folded codeword is `h` at the challenge. -/
theorem sum_fold {C : Code F n} (x : PairClaim C k) (p q : Bundle C k) (a : F) :
    mix (weights F) a
        (x.v₁.app (combine _ ((weights F).left a) ((weights F).right a) p q))
        (x.v₂.app (combine _ ((weights F).left a) ((weights F).right a) p q)) =
      quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) a := by
  rw [x.v₁.linear, x.v₂.linear, mix_eq, left_eq, right_eq]
  unfold quad sum₀ sum₁ sum₂
  field_alg

/-- `h(0) + h(1)` is the claimed sum. -/
theorem sum_ends {C : Code F n} (x : PairClaim C k) (p q : Bundle C k) :
    add (quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) zero)
        (quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) one) =
      add (x.v₁.app p) (x.v₂.app q) := by
  unfold quad sum₀ sum₁ sum₂
  field_alg

/-- Two different quadratics agree on at most two points. -/
theorem quad_agree_count (S : List F) (hS : S.Nodup) (c₀ c₁ c₂ d₀ d₁ d₂ : F) :
    S.countP (fun a => decide (¬ (c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂) ∧
      quad c₀ c₁ c₂ a = quad d₀ d₁ d₂ a)) ≤ 2 := by
  by_cases hne : c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂
  · have h0 : S.countP (fun a => decide (¬ (c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂) ∧
        quad c₀ c₁ c₂ a = quad d₀ d₁ d₂ a)) = 0 :=
      List.countP_eq_zero.mpr fun a _ ha => (of_decide_eq_true ha).1 hne
    rw [h0]
    exact Nat.zero_le 2
  · have hev : ∀ a, (⟨[sub c₀ d₀, sub c₁ d₁, sub c₂ d₂]⟩ : UniPoly F).eval a =
        sub (quad c₀ c₁ c₂ a) (quad d₀ d₁ d₂ a) := by
      intro a
      show add (sub c₀ d₀) (mul a (add (sub c₁ d₁) (mul a (add (sub c₂ d₂) (mul a zero))))) =
        sub (quad c₀ c₁ c₂ a) (quad d₀ d₁ d₂ a)
      unfold quad
      field_alg
    have nz : ∃ c ∈ (⟨[sub c₀ d₀, sub c₁ d₁, sub c₂ d₂]⟩ : UniPoly F).coeffs, c ≠ zero := by
      apply Classical.byContradiction
      intro h
      apply hne
      have z : ∀ c ∈ [sub c₀ d₀, sub c₁ d₁, sub c₂ d₂], c = zero :=
        fun c hc => Classical.byContradiction fun e => h ⟨c, hc, e⟩
      exact ⟨eq_of_sub_eq_zero (z _ List.mem_cons_self),
        eq_of_sub_eq_zero (z _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        eq_of_sub_eq_zero (z _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    have h := schwartzZippel_roots_le_deg 2 (⟨[sub c₀ d₀, sub c₁ d₁, sub c₂ d₂]⟩ : UniPoly F) S hS
      (Nat.le_refl 3) nz
    rw [← List.countP_eq_length_filter] at h
    refine Nat.le_trans (List.countP_mono_left ?_) h
    intro a _ ha
    apply decide_eq_true
    rw [hev, (of_decide_eq_true ha).2, sub_self]

/-! ## The protocol -/

/-- The parameters of the reduction: the code, the challenge set `S`, the seeds and the zero
evader on the `k`-row interleaving. -/
structure Setup (F Z : Type) [LawfulField F] (n k m : Nat) where
  C : Code F n
  S : List F
  zs : List Z
  E : Nat
  φ : ZeroEvader (Columns.code C k) zs m E
  z₀ : Z
  hS : S.Nodup
  hq : 0 < S.length
  hz : 0 < zs.length

/-- The prover's message of round 2: the replies `𝐛₁`, `𝐛₂` and `h = h₀ + h₁·X + h₂·X²`. Rounds 1
and 3 begin with a message that nothing reads. -/
structure Reply (F : Type) (m : Nat) where
  b₁ : Fin m → F
  b₂ : Fin m → F
  h₀ : F
  h₁ : F
  h₂ : F

/-- The seed, the fold challenge and the batching challenge with a given number. -/
def seed (P : Setup F Z n k m) (i : Nat) : Z := P.zs.getD i P.z₀
def point (P : Setup F Z n k m) (i : Nat) : F := P.S.getD i zero
def batch (P : Setup F Z n k m) (i : Nat) : List F := (tuples P.S (m + 1)).getD i []

/-- The claims batched in round 3: the sum-check claim, then the `m` rows of the evader. -/
def slots (m : Nat) : List (Option (Fin m)) := none :: (List.finRange m).map some

theorem mem_slots (o : Option (Fin m)) : o ∈ slots m := by
  cases o with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem length_slots {A : Type} (f : Option (Fin m) → A) : ((slots m).map f).length = m + 1 := by
  show ((none :: (List.finRange m).map some).map f).length = m + 1
  rw [List.length_map, List.length_cons, List.length_map, List.length_finRange]

/-- `𝐯_α` and the rows of `φ_z`, at a codeword. -/
def forms (P : Setup F Z n k m) (x : PairClaim P.C k) (z : Z) (a : F) (c : Bundle P.C k) :
    Option (Fin m) → F
  | none => mix (weights F) a (x.v₁.app c) (x.v₂.app c)
  | some i => P.φ.eval z c i

/-- The values the prover's message gives them: `h(α)` and `(1-α)·𝐛₁ + α·𝐛₂`. -/
def targets (r : Reply F m) (a : F) : Option (Fin m) → F
  | none => quad r.h₀ r.h₁ r.h₂ a
  | some i => mix (weights F) a (r.b₁ i) (r.b₂ i)

theorem forms_linear (P : Setup F Z n k m) (x : PairClaim P.C k) (z : Z) (a s t : F)
    (c d : Bundle P.C k) (o : Option (Fin m)) :
    forms P x z a (combine _ s t c d) o =
      add (mul s (forms P x z a c o)) (mul t (forms P x z a d o)) := by
  cases o with
  | none =>
    show mix (weights F) a (x.v₁.app (combine _ s t c d)) (x.v₂.app (combine _ s t c d)) =
      add (mul s (mix (weights F) a (x.v₁.app c) (x.v₂.app c)))
        (mul t (mix (weights F) a (x.v₁.app d) (x.v₂.app d)))
    rw [x.v₁.linear, x.v₂.linear]
    unfold mix
    field_alg
  | some i => exact P.φ.linear z s t c d i

theorem dot_nil_right (g : List F) : dot g [] = zero := by cases g <;> rfl

theorem dot_map_lin {I : Type} (s t : F) (f₁ f₂ : I → F) : ∀ (l : List I) (g : List F),
    dot g (l.map fun o => add (mul s (f₁ o)) (mul t (f₂ o))) =
      add (mul s (dot g (l.map f₁))) (mul t (dot g (l.map f₂)))
  | [], g => by
    rw [List.map_nil, List.map_nil, List.map_nil, dot_nil_right, mul_zero, mul_zero, add_zero]
  | o :: l, [] => by
    show (zero : F) = add (mul s zero) (mul t zero)
    rw [mul_zero, mul_zero, add_zero]
  | o :: l, a :: g => by
    show add (mul a (add (mul s (f₁ o)) (mul t (f₂ o))))
        (dot g (l.map fun o => add (mul s (f₁ o)) (mul t (f₂ o)))) =
      add (mul s (add (mul a (f₁ o)) (dot g (l.map f₁))))
        (mul t (add (mul a (f₂ o)) (dot g (l.map f₂))))
    rw [dot_map_lin s t f₁ f₂ l g]
    field_alg

/-- The claim the reduction names: the fold of the two bundles, the batched functional and the
batched value. -/
def outClaim (P : Setup F Z n k m) (x : PairClaim P.C k) (z : Z) (r : Reply F m) (a : F)
    (g : List F) : Claim P.C k where
  μ := dot g ((slots m).map (targets r a))
  v := ⟨fun c => dot g ((slots m).map (forms P x z a c)), fun s t c d => by
    show dot g ((slots m).map (forms P x z a (combine _ s t c d))) =
      add (mul s (dot g ((slots m).map (forms P x z a c))))
        (mul t (dot g ((slots m).map (forms P x z a d))))
    rw [show (slots m).map (forms P x z a (combine _ s t c d)) =
        (slots m).map (fun o => add (mul s (forms P x z a c o)) (mul t (forms P x z a d o))) from
      List.map_congr_left fun o _ => forms_linear P x z a s t c d o]
    exact dot_map_lin s t _ _ _ g⟩
  f := fun i => Columns.fold (weights F) a (x.u i) (x.v i)

/-- **Construction 4.1.** -/
def reduction (P : Setup F Z n k m) :
    Reduction (PairClaim P.C k) (Claim P.C k) (Reply F m) 3 where
  challengeCard r :=
    match r.1 with
    | 0 => P.zs.length
    | 1 => P.S.length
    | _ => (tuples P.S (m + 1)).length
  h_chal_pos r := by
    rcases r with ⟨r, hr⟩
    rcases r with _ | _ | r
    · exact P.hz
    · exact P.hq
    · show 0 < (tuples P.S (m + 1)).length
      rw [length_tuples]
      exact Nat.pow_pos P.hq
  check x tr :=
    match tr with
    | [_, (r, _), _] => decide (add (quad r.h₀ r.h₁ r.h₂ zero) (quad r.h₀ r.h₁ r.h₂ one) = x.μ)
    | _ => false
  out x tr :=
    match tr with
    | [(_, i₁), (r, i₂), (_, i₃)] => outClaim P x (seed P i₁) r (point P i₂) (batch P i₃)
    | _ => ⟨x.μ, x.v₁, x.u⟩

/-! ## The knowledge state function -/

/-- A state witness: two codewords before the fold challenge, one after. -/
inductive Wit (C : Code F n) (k : Nat) where
  | pair (p q : Bundle C k)
  | one (c : Bundle C k)

/-- For some replies, more than `D + 1` challenges admit a consistent pretender. -/
def Heavy (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) (z : Z) : Prop :=
  ∃ b₁ b₂ : Fin m → F,
    D + 1 < Columns.foldCount P.C P.S (weights F) D x.u x.v P.φ z b₁ b₂

/-- The state after the fold challenge: the sum-check equation, the batched claims one by one,
and the distance of the codeword to the fold. -/
def Folded (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) (z : Z) (r : Reply F m) (a : F)
    (c : Bundle P.C k) : Prop :=
  add (quad r.h₀ r.h₁ r.h₂ zero) (quad r.h₀ r.h₁ r.h₂ one) = x.μ ∧
    (∀ o, forms P x z a c o = targets r a o) ∧
    (errors (fun i => Columns.fold (weights F) a (x.u i) (x.v i)) (Columns.read c)).length ≤ D

/-- The knowledge state function of Appendix A. -/
def State (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) :
    List (Reply F m × Nat) → Wit P.C k → Prop
  | [], .pair p q => PairNear D x (p, q)
  | [(_, i₁)], .pair p q => Heavy P D x (seed P i₁) ∨ PairNear D x (p, q)
  | [(_, i₁)], .one _ => Heavy P D x (seed P i₁)
  | [(_, i₁), (_, _)], .pair _ _ => Heavy P D x (seed P i₁)
  | [(_, i₁), (r, i₂)], .one c =>
      Heavy P D x (seed P i₁) ∨ Folded P D x (seed P i₁) r (point P i₂) c
  | [(_, i₁), (r, i₂), (_, i₃)], .one c =>
      add (quad r.h₀ r.h₁ r.h₂ zero) (quad r.h₀ r.h₁ r.h₂ one) = x.μ ∧
        Near D (outClaim P x (seed P i₁) r (point P i₂) (batch P i₃)) c
  | _, _ => False

/-- The extractor. At the fold challenge it finds two codewords that agree with the two bundles
on every column where the witness agrees with the fold; elsewhere it keeps the witness. -/
def ext (P : Setup F Z n k m) (x : PairClaim P.C k) :
    List (Reply F m × Nat) → Reply F m → Nat → Wit P.C k → Wit P.C k
  | [_], _, i₂, .one c =>
    if h : ∃ p q : Bundle P.C k, ∀ i,
        Columns.fold (weights F) (point P i₂) (x.u i) (x.v i) = Columns.read c i →
          x.u i = Columns.read p i ∧ x.v i = Columns.read q i
    then .pair h.choose h.choose_spec.choose else .one c
  | _, _, _, w => w

theorem ext_pair (P : Setup F Z n k m) (x : PairClaim P.C k) (e₁ : Reply F m × Nat)
    (r : Reply F m) (i₂ : Nat) (c : Bundle P.C k)
    (hex : ∃ p q : Bundle P.C k, ∀ i,
      Columns.fold (weights F) (point P i₂) (x.u i) (x.v i) = Columns.read c i →
        x.u i = Columns.read p i ∧ x.v i = Columns.read q i) :
    ∃ p q : Bundle P.C k, ext P x [e₁] r i₂ (.one c) = .pair p q ∧ ∀ i,
      Columns.fold (weights F) (point P i₂) (x.u i) (x.v i) = Columns.read c i →
        x.u i = Columns.read p i ∧ x.v i = Columns.read q i :=
  ⟨hex.choose, hex.choose_spec.choose, dite_eq_left hex, hex.choose_spec.choose_spec⟩

theorem state_of_heavy (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) (m₁ : Reply F m)
    (i₁ : Nat) (h : Heavy P D x (seed P i₁)) (w : Wit P.C k) : State P D x [(m₁, i₁)] w := by
  cases w with
  | pair p q => exact Or.inl h
  | one c => exact h

/-! ### Round 1: the seed -/

theorem flip₁ (P : Setup F Z n k m) {D L M : Nat} (hL : Columns.Decodable P.C k D L)
    (hM : ∀ u v : Fin n → Fin k → F,
      P.S.countP (fun a => decide (∃ c, Columns.pretender P.C (weights F) D u v a c)) ≤ M)
    (x : PairClaim P.C k) (m₁ : Reply F m) (L' : List (Fin P.zs.length)) (hnd : L'.Nodup)
    (hbad : ∀ ch ∈ L', ∃ w, State P D x ([] ++ [(m₁, ch.1)]) w ∧
      ¬ State P D x [] (ext P x [] m₁ ch.1 w)) :
    L'.length ≤ (M * L) ^ 3 * P.E / (D + 1) ^ 2 := by
  refine index_count P.z₀ P.zs (Heavy P D x) ?_ L' hnd ?_
  · exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos D))).mpr
      (Columns.beep_support P.S P.hS (weights F) x.u x.v P.φ hL (hM x.u x.v))
  · intro ch hch
    obtain ⟨w, hw, hno⟩ := hbad ch hch
    cases w with
    | pair p q =>
      have hw' : Heavy P D x (seed P ch.1) ∨ PairNear D x (p, q) := hw
      have hno' : ¬ PairNear D x (p, q) := hno
      exact hw'.resolve_right hno'
    | one c => exact hw

/-! ### Round 2: the fold and sum-check challenge -/

/-- The challenge has a pretender consistent with the replies of the message. -/
def Pret₂ (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) (z : Z) (r : Reply F m)
    (a : F) : Prop :=
  ∃ c, Columns.pretender P.C (weights F) D x.u x.v a c ∧
    consistent (weights F) P.φ (fun _ => r.b₁) (fun _ => r.b₂) z a c

/-- The challenge is a root of `h_𝐰' - h` for a pair `𝐰'` whose polynomial is not `h`. -/
def Root₂ {C : Code F n} (x : PairClaim C k) (r : Reply F m) (p : Bundle C k × Bundle C k)
    (a : F) : Prop :=
  ¬ (sum₀ x p.1 p.2 = r.h₀ ∧ sum₁ x p.1 p.2 = r.h₁ ∧ sum₂ x p.1 p.2 = r.h₂) ∧
    quad (sum₀ x p.1 p.2) (sum₁ x p.1 p.2) (sum₂ x p.1 p.2) a = quad r.h₀ r.h₁ r.h₂ a

/-- A codeword in the folded state whose extraction is not in the state before is a consistent
pretender, or the challenge is a root for a pair of the list. -/
theorem round₂ (P : Setup F Z n k m) {D : Nat}
    (hdist : ∀ c d : Bundle P.C k, c ≠ d →
      D < (errors (Columns.read c) (Columns.read d)).length)
    (x : PairClaim P.C k) (m₁ : Reply F m) (i₁ : Nat) (r : Reply F m) (i₂ : Nat)
    (ps : List (Bundle P.C k × Bundle P.C k))
    (hps : ∀ p : Bundle P.C k × Bundle P.C k,
      (errors (fun i => (x.u i, x.v i))
        (fun i => (Columns.read p.1 i, Columns.read p.2 i))).length ≤ D → p ∈ ps)
    (c : Bundle P.C k) (hF : Folded P D x (seed P i₁) r (point P i₂) c)
    (hno : ¬ State P D x [(m₁, i₁)] (ext P x [(m₁, i₁)] r i₂ (.one c))) :
    Pret₂ P D x (seed P i₁) r (point P i₂) ∨ ∃ p ∈ ps, Root₂ x r p (point P i₂) := by
  obtain ⟨hsum, hforms, hnear⟩ := hF
  by_cases hpret : Columns.pretender P.C (weights F) D x.u x.v (point P i₂) c
  · exact Or.inl ⟨c, hpret, fun i => hforms (some i)⟩
  · have hex : ∃ p q : Bundle P.C k, ∀ i,
        Columns.fold (weights F) (point P i₂) (x.u i) (x.v i) = Columns.read c i →
          x.u i = Columns.read p i ∧ x.v i = Columns.read q i :=
      Classical.byContradiction fun h => hpret ⟨hnear, h⟩
    obtain ⟨p, q, he, hspec⟩ := ext_pair P x (m₁, i₁) r i₂ c hex
    rw [he] at hno
    have hno' : ¬ PairNear D x (p, q) := fun h => hno (Or.inr h)
    have herr : (errors (fun i => (x.u i, x.v i))
        (fun i => (Columns.read p i, Columns.read q i))).length ≤ D :=
      Nat.le_trans (errors_mono _ _ _ _ fun i hi hfold =>
        hi (pair_eq (hspec i hfold).1 (hspec i hfold).2)) hnear
    have hc : c = combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂)) p q := by
      apply Classical.byContradiction
      intro hne
      have hd := hdist _ _ hne
      have hle : (errors (Columns.read c) (Columns.read
          (combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂)) p q))).length
          ≤ D :=
        Nat.le_trans (errors_mono _ _ _ _ fun i hi hfold => hi (by
          rw [read_combine, ← (hspec i hfold).1, ← (hspec i hfold).2]
          exact hfold.symm)) hnear
      omega
    have hq : quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) (point P i₂) =
        quad r.h₀ r.h₁ r.h₂ (point P i₂) := by
      rw [← sum_fold x p q (point P i₂), ← hc]
      exact hforms none
    by_cases hco : sum₀ x p q = r.h₀ ∧ sum₁ x p q = r.h₁ ∧ sum₂ x p q = r.h₂
    · exfalso
      apply hno'
      refine ⟨herr, ?_⟩
      show add (x.v₁.app p) (x.v₂.app q) = x.μ
      rw [← sum_ends x p q, hco.1, hco.2.1, hco.2.2]
      exact hsum
    · exact Or.inr ⟨(p, q), hps (p, q) herr, hco, hq⟩

/-- The challenges that `round₂` leaves: a consistent pretender, or a root for a pair of the
list. -/
def Bad₂ (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) (z : Z) (r : Reply F m)
    (ps : List (Bundle P.C k × Bundle P.C k)) (a : F) : Prop :=
  Pret₂ P D x z r a ∨ ∃ p ∈ ps, Root₂ x r p a

/-- Without a heavy seed, the challenges of `round₂` number at most `D + 1` and two for each pair
of the list. -/
theorem count₂ (P : Setup F Z n k m) (D : Nat) (x : PairClaim P.C k) (z : Z) (r : Reply F m)
    (ps : List (Bundle P.C k × Bundle P.C k)) (hH : ¬ Heavy P D x z) :
    P.S.countP (fun a => decide (Bad₂ P D x z r ps a)) ≤ D + 1 + 2 * ps.length := by
  have hA : P.S.countP (fun a => decide (Pret₂ P D x z r a)) ≤ D + 1 :=
    Nat.le_of_not_lt fun h => hH ⟨r.b₁, r.b₂, h⟩
  have hB : P.S.countP (fun a => ps.any fun p => decide (Root₂ x r p a)) * 1 ≤ ps.length * 2 :=
    countP_any_le P.S ps (fun p a => decide (Root₂ x r p a)) 2 1 fun p _ => by
      rw [Nat.mul_one]
      refine Nat.le_trans (List.countP_mono_left ?_) (quad_agree_count P.S P.hS
        (sum₀ x p.1 p.2) (sum₁ x p.1 p.2) (sum₂ x p.1 p.2) r.h₀ r.h₁ r.h₂)
      intro a _ ha
      have hr : Root₂ x r p a := of_decide_eq_true ha
      exact decide_eq_true hr
  rw [Nat.mul_one, Nat.mul_comm] at hB
  refine Nat.le_trans (List.countP_mono_left
    (q := fun a => decide (Pret₂ P D x z r a) || ps.any fun p => decide (Root₂ x r p a)) ?_)
    (Nat.le_trans (LiftWhir.countP_or_le _ _ _) (Nat.add_le_add hA hB))
  intro a _ ha
  rw [Bool.or_eq_true]
  have hb : Bad₂ P D x z r ps a := of_decide_eq_true ha
  have hb' : Pret₂ P D x z r a ∨ ∃ p ∈ ps, Root₂ x r p a := hb
  rcases hb' with h | ⟨p, hp, hQ⟩
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (List.any_eq_true.mpr ⟨p, hp, decide_eq_true hQ⟩)

theorem flip₂ (P : Setup F Z n k m) {D L₂ : Nat}
    (hdist : ∀ c d : Bundle P.C k, c ≠ d →
      D < (errors (Columns.read c) (Columns.read d)).length)
    (hL₂ : Columns.PairDecodable P.C k D L₂)
    (x : PairClaim P.C k) (m₁ : Reply F m) (i₁ : Nat) (r : Reply F m)
    (L' : List (Fin P.S.length)) (hnd : L'.Nodup)
    (hbad : ∀ ch ∈ L', ∃ w, State P D x ([(m₁, i₁)] ++ [(r, ch.1)]) w ∧
      ¬ State P D x [(m₁, i₁)] (ext P x [(m₁, i₁)] r ch.1 w)) :
    L'.length ≤ D + 1 + 2 * L₂ := by
  by_cases hH : Heavy P D x (seed P i₁)
  · cases L' with
    | nil => exact Nat.zero_le _
    | cons ch rest =>
      obtain ⟨w, _, hno⟩ := hbad ch List.mem_cons_self
      exact (hno (state_of_heavy P D x m₁ i₁ hH _)).elim
  · obtain ⟨ps, hlen, hps⟩ := hL₂ x.u x.v
    refine index_count zero P.S (Bad₂ P D x (seed P i₁) r ps) ?_ L' hnd ?_
    · exact Nat.le_trans (count₂ P D x (seed P i₁) r ps hH)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hlen) _)
    · intro ch hch
      obtain ⟨w, hw, hno⟩ := hbad ch hch
      cases w with
      | pair p q => exact (hH hw).elim
      | one c =>
        have hw' : Heavy P D x (seed P i₁) ∨ Folded P D x (seed P i₁) r (point P ch.1) c := hw
        exact round₂ P hdist x m₁ i₁ r ch.1 ps hps c (hw'.resolve_left hH) hno

/-! ### Round 3: the batching challenge -/

/-- The codeword has a batched claim with a wrong value, and the batch hides it. -/
def Miss₃ (P : Setup F Z n k m) (x : PairClaim P.C k) (z : Z) (r : Reply F m) (a : F)
    (c : Bundle P.C k) (g : List F) : Prop :=
  (slots m).map (forms P x z a c) ≠ (slots m).map (targets r a) ∧
    dot g ((slots m).map (forms P x z a c)) = dot g ((slots m).map (targets r a))

/-- Some codeword of the list is missed by the batch. -/
def Bad₃ (P : Setup F Z n k m) (x : PairClaim P.C k) (z : Z) (r : Reply F m) (a : F)
    (cs : List (Bundle P.C k)) (g : List F) : Prop :=
  ∃ c ∈ cs, Miss₃ P x z r a c g

theorem count₃ (P : Setup F Z n k m) (x : PairClaim P.C k) (z : Z) (r : Reply F m) (a : F)
    (cs : List (Bundle P.C k)) :
    (tuples P.S (m + 1)).countP (fun g => decide (Bad₃ P x z r a cs g)) ≤
      cs.length * P.S.length ^ m := by
  apply Nat.le_of_mul_le_mul_right _ P.hq
  have h := countP_any_le (tuples P.S (m + 1)) cs (fun c g => decide (Miss₃ P x z r a c g))
    (P.S.length ^ (m + 1)) P.S.length fun c _ => by
      by_cases hne : (slots m).map (forms P x z a c) = (slots m).map (targets r a)
      · have h0 : (tuples P.S (m + 1)).countP (fun g => decide (Miss₃ P x z r a c g)) = 0 :=
          List.countP_eq_zero.mpr fun g _ hg => (of_decide_eq_true hg).1 hne
        rw [h0, Nat.zero_mul]
        exact Nat.zero_le _
      · have hd := dot_eq_count_le P.S P.hS _ _
          (by rw [length_slots, length_slots] :
            ((slots m).map (forms P x z a c)).length = ((slots m).map (targets r a)).length) hne
        rw [length_slots] at hd
        refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) hd
        intro g _ hg
        exact decide_eq_true (of_decide_eq_true hg).2
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) (Nat.le_trans h ?_)
  · intro g _ hg
    have hb : Bad₃ P x z r a cs g := of_decide_eq_true hg
    have hb' : ∃ c ∈ cs, Miss₃ P x z r a c g := hb
    obtain ⟨c, hc, hm⟩ := hb'
    exact List.any_eq_true.mpr ⟨c, hc, decide_eq_true hm⟩
  · exact Nat.le_of_eq (by rw [Nat.pow_succ, Nat.mul_assoc])

theorem flip₃ (P : Setup F Z n k m) {D L : Nat} (hL : Columns.Decodable P.C k D L)
    (x : PairClaim P.C k) (m₁ : Reply F m) (i₁ : Nat) (r : Reply F m) (i₂ : Nat) (m₃ : Reply F m)
    (L' : List (Fin (tuples P.S (m + 1)).length)) (hnd : L'.Nodup)
    (hbad : ∀ ch ∈ L', ∃ w, State P D x ([(m₁, i₁), (r, i₂)] ++ [(m₃, ch.1)]) w ∧
      ¬ State P D x [(m₁, i₁), (r, i₂)] (ext P x [(m₁, i₁), (r, i₂)] m₃ ch.1 w)) :
    L'.length ≤ L * P.S.length ^ m := by
  obtain ⟨cs, hlen, hcs⟩ := hL (fun i => Columns.fold (weights F) (point P i₂) (x.u i) (x.v i))
  refine index_count [] (tuples P.S (m + 1))
    (Bad₃ P x (seed P i₁) r (point P i₂) cs) ?_ L' hnd ?_
  · exact Nat.le_trans (count₃ P x (seed P i₁) r (point P i₂) cs) (Nat.mul_le_mul_right _ hlen)
  · intro ch hch
    obtain ⟨w, hw, hno⟩ := hbad ch hch
    cases w with
    | pair p q => exact (hw : False).elim
    | one c =>
      have hw' : add (quad r.h₀ r.h₁ r.h₂ zero) (quad r.h₀ r.h₁ r.h₂ one) = x.μ ∧
          Near D (outClaim P x (seed P i₁) r (point P i₂) (batch P ch.1)) c := hw
      have hno' : ¬ (Heavy P D x (seed P i₁) ∨ Folded P D x (seed P i₁) r (point P i₂) c) := hno
      obtain ⟨hsum, hnear, hclaim⟩ := hw'
      exact ⟨c, hcs c hnear, fun heq => hno' (Or.inr ⟨hsum,
        fun o => List.map_inj_left.mp heq o (mem_slots o), hnear⟩), hclaim⟩

/-! ## Theorem 4.3 -/

theorem eq_two {α : Type} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => by have h' : (0 : Nat) = 2 := h; omega
  | [_], h => by have h' : (1 : Nat) = 2 := h; omega
  | _ :: _ :: _ :: l, h => by have h' : l.length + 1 + 1 + 1 = 2 := h; omega

theorem eq_three {α : Type} : ∀ {l : List α}, l.length = 3 → ∃ a b c, l = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h => by have h' : (0 : Nat) = 3 := h; omega
  | [_], h => by have h' : (1 : Nat) = 3 := h; omega
  | [_, _], h => by have h' : (2 : Nat) = 3 := h; omega
  | _ :: _ :: _ :: _ :: l, h => by have h' : l.length + 1 + 1 + 1 + 1 = 3 := h; omega

/-- **Theorem 4.3, soundness.** Construction 4.1 has round-by-round knowledge soundness with
relaxation `(PairNear D, Near D)`. The hypotheses are those of the paper: the code is list
decodable at radius `D` with lists of `L` (`hL`), its pairs with lists of `L₂` (`hL₂`), the radius
is below the minimum distance (`hdist`), and at most `M` challenges admit a pretender (`hM`;
`M = |S|` always). The counts are `⌊(M·L)³·E / (D+1)²⌋` seeds, `D + 1 + 2·L₂` fold challenges and
`L·|S|^m` of the `|S|^(m+1)` batching challenges. -/
def knowledge (P : Setup F Z n k m) {D L L₂ M : Nat}
    (hL : Columns.Decodable P.C k D L) (hL₂ : Columns.PairDecodable P.C k D L₂)
    (hdist : ∀ c d : Bundle P.C k, c ≠ d →
      D < (errors (Columns.read c) (Columns.read d)).length)
    (hM : ∀ u v : Fin n → Fin k → F,
      P.S.countP (fun a => decide (∃ c, Columns.pretender P.C (weights F) D u v a c)) ≤ M) :
    (reduction P).Knowledge (Wit P.C k) (PairNear D) (Near D) where
  State := State P D
  ext := ext P
  lower w :=
    match w with
    | .pair p q => (p, q)
    | .one c => (c, c)
  lift c := .one c
  badCard r :=
    match r.1 with
    | 0 => (M * L) ^ 3 * P.E / (D + 1) ^ 2
    | 1 => D + 1 + 2 * L₂
    | _ => L * P.S.length ^ m
  init x w h := by
    cases w with
    | pair p q => exact h
    | one c => exact (h : False).elim
  final x tr c hlen hcheck hnear := by
    obtain ⟨⟨m₁, i₁⟩, ⟨r, i₂⟩, ⟨m₃, i₃⟩, rfl⟩ := eq_three hlen
    exact ⟨of_decide_eq_true hcheck, hnear⟩
  flip x r pref mm hlen L' hnd hbad := by
    rcases r with ⟨r, hr⟩
    rcases r with _ | _ | _ | r
    · have hp : pref = [] := List.eq_nil_of_length_eq_zero hlen
      subst hp
      exact flip₁ P hL hM x mm L' hnd hbad
    · obtain ⟨⟨m₁, i₁⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact flip₂ P hdist hL₂ x m₁ i₁ mm L' hnd hbad
    · obtain ⟨⟨m₁, i₁⟩, ⟨r₂, i₂⟩, rfl⟩ := eq_two hlen
      exact flip₃ P hL x m₁ i₁ r₂ i₂ mm L' hnd hbad
    · omega

/-- The errors of Theorem 4.3: `κ₁ = (M·L)³·ε / (D+1)²` with the evader error `ε ≤ (degree/q)^m`,
`κ₂ = (D + 1 + 2·L₂) / q` and `κ₃ = L / q`, for `q` challenges. -/
theorem within (P : Setup F Z n k m) {D L L₂ M q degree : Nat}
    (hL : Columns.Decodable P.C k D L) (hL₂ : Columns.PairDecodable P.C k D L₂)
    (hdist : ∀ c d : Bundle P.C k, c ≠ d →
      D < (errors (Columns.read c) (Columns.read d)).length)
    (hM : ∀ u v : Fin n → Fin k → F,
      P.S.countP (fun a => decide (∃ c, Columns.pretender P.C (weights F) D u v a c)) ≤ M)
    (hq : P.S.length = q) (hE : P.E * q ^ m ≤ degree ^ m * P.zs.length) :
    (knowledge P hL hL₂ hdist hM).Within
      [Params.scalarDeep q M L D degree m, Frac.ofDiv (D + 1 + 2 * L₂) q, Frac.ofDiv L q] := by
  subst hq
  refine ⟨rfl, fun r => ?_⟩
  rcases r with ⟨r, hr⟩
  rcases r with _ | _ | _ | r
  · show Frac.ofDiv ((M * L) ^ 3 * P.E / (D + 1) ^ 2) P.zs.length ≤
      Params.scalarDeep P.S.length M L D degree m
    unfold Params.scalarDeep Frac.ofDiv
    rw [dite_eq_left P.hz,
      dite_eq_left (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (Nat.pow_pos P.hq)), Frac.le_def]
    show (M * L) ^ 3 * P.E / (D + 1) ^ 2 * ((D + 1) ^ 2 * P.S.length ^ m) ≤
      (M * L) ^ 3 * degree ^ m * P.zs.length
    calc (M * L) ^ 3 * P.E / (D + 1) ^ 2 * ((D + 1) ^ 2 * P.S.length ^ m)
        = (M * L) ^ 3 * P.E / (D + 1) ^ 2 * (D + 1) ^ 2 * P.S.length ^ m :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ (M * L) ^ 3 * P.E * P.S.length ^ m :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (M * L) ^ 3 * (P.E * P.S.length ^ m) := Nat.mul_assoc _ _ _
      _ ≤ (M * L) ^ 3 * (degree ^ m * P.zs.length) := Nat.mul_le_mul_left _ hE
      _ = (M * L) ^ 3 * degree ^ m * P.zs.length := (Nat.mul_assoc _ _ _).symm
  · show Frac.ofDiv (D + 1 + 2 * L₂) P.S.length ≤ Frac.ofDiv (D + 1 + 2 * L₂) P.S.length
    exact Frac.le_refl _
  · show Frac.ofDiv (L * P.S.length ^ m) (tuples P.S (m + 1)).length ≤ Frac.ofDiv L P.S.length
    rw [length_tuples]
    unfold Frac.ofDiv
    rw [dite_eq_left (Nat.pow_pos P.hq), dite_eq_left P.hq, Frac.le_def]
    show L * P.S.length ^ m * P.S.length ≤ L * P.S.length ^ (m + 1)
    exact Nat.le_of_eq (by rw [Nat.pow_succ, Nat.mul_assoc])
  · omega

/-- **Theorem 4.3 with the errors of `Row.binary`.** For a row with radius `x.r` and list size
`x.L` for the code and for its pairs, the three fractions are at most the three entries of
`Params.Row.binary`. -/
theorem binary_rbr (P : Setup F Z n k m) (x : Params.Row) {M q degree : Nat}
    (hL : Columns.Decodable P.C k x.r x.L) (hL₂ : Columns.PairDecodable P.C k x.r x.L)
    (hdist : ∀ c d : Bundle P.C k, c ≠ d →
      x.r < (errors (Columns.read c) (Columns.read d)).length)
    (hM : ∀ u v : Fin n → Fin k → F,
      P.S.countP (fun a => decide (∃ c, Columns.pretender P.C (weights F) x.r u v a c)) ≤ M)
    (hq : P.S.length = q) (hE : P.E * q ^ m ≤ degree ^ m * P.zs.length) :
    (knowledge P hL hL₂ hdist hM).Within (x.binary q M degree m) :=
  within P hL hL₂ hdist hM hq hE

/-! ## Completeness -/

/-- The honest prover's message of round 2. -/
def honest (P : Setup F Z n k m) (x : PairClaim P.C k) (p q : Bundle P.C k) (z : Z) :
    Reply F m where
  b₁ := P.φ.eval z p
  b₂ := P.φ.eval z q
  h₀ := sum₀ x p q
  h₁ := sum₁ x p q
  h₂ := sum₂ x p q

/-- **Theorem 4.3, completeness.** From a true statement, whatever the challenges, the honest
prover's run passes the check, and the fold of the two codewords is a witness of the new claim. -/
theorem complete (P : Setup F Z n k m) (x : PairClaim P.C k) (p q : Bundle P.C k)
    (h : PairNear 0 x (p, q)) (m₁ m₃ : Reply F m) (i₁ i₂ i₃ : Nat) :
    (reduction P).check x [(m₁, i₁), (honest P x p q (seed P i₁), i₂), (m₃, i₃)] = true ∧
      Near 0 ((reduction P).out x [(m₁, i₁), (honest P x p q (seed P i₁), i₂), (m₃, i₃)])
        (combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂)) p q) := by
  obtain ⟨herr, hclaim⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show decide (add (quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) zero)
      (quad (sum₀ x p q) (sum₁ x p q) (sum₂ x p q) one) = x.μ) = true
    exact decide_eq_true (by rw [sum_ends]; exact hclaim)
  · show (errors (fun i => Columns.fold (weights F) (point P i₂) (x.u i) (x.v i))
      (Columns.read (combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂))
        p q))).length ≤ 0
    refine Nat.le_trans (errors_mono _ _ _ _ fun i hi heq => hi ?_) herr
    have h1 : x.u i = Columns.read p i := congrArg Prod.fst heq
    have h2 : x.v i = Columns.read q i := congrArg Prod.snd heq
    show Columns.fold (weights F) (point P i₂) (x.u i) (x.v i) =
      Columns.read (combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂))
        p q) i
    rw [read_combine, h1, h2]
  · have hmap : (slots m).map (forms P x (seed P i₁) (point P i₂)
        (combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂)) p q)) =
        (slots m).map (targets (honest P x p q (seed P i₁)) (point P i₂)) :=
      List.map_congr_left fun o _ => by
        cases o with
        | none => exact sum_fold x p q (point P i₂)
        | some i => exact P.φ.linear (seed P i₁) _ _ p q i
    show dot (batch P i₃) ((slots m).map (forms P x (seed P i₁) (point P i₂)
        (combine _ ((weights F).left (point P i₂)) ((weights F).right (point P i₂)) p q))) =
      dot (batch P i₃) ((slots m).map (targets (honest P x p q (seed P i₁)) (point P i₂)))
    rw [hmap]

/-! ## The evaders of `BeepProximity` as parameters -/

/-- `m` univariate samples of the entries on an information set `I` of the interleaving. -/
def Setup.univariate (C : Code F n) (k : Nat) (S : List F) (hS : S.Nodup) (hq : 0 < S.length)
    (I : List (Fin (k * n)))
    (detect : ∀ x : Bundle C k, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero) (m : Nat) :
    Setup F (List F) n k m where
  C := C
  S := S
  zs := tuples S m
  E := (I.length - 1) ^ m
  φ := Beep.univariate (Columns.code C k) S hS I detect m
  z₀ := []
  hS := hS
  hq := hq
  hz := by rw [length_tuples]; exact Nat.pow_pos hq

/-- The univariate evader has error at most `(degree / q)^m` for every `degree ≥ |I| - 1`. -/
theorem Setup.univariate_error (C : Code F n) (k : Nat) (S : List F) (hS : S.Nodup)
    (hq : 0 < S.length) (I : List (Fin (k * n)))
    (detect : ∀ x : Bundle C k, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero) (m : Nat)
    {degree : Nat} (hdeg : I.length - 1 ≤ degree) :
    (Setup.univariate C k S hS hq I detect m).E * S.length ^ m ≤
      degree ^ m * (Setup.univariate C k S hS hq I detect m).zs.length := by
  show (I.length - 1) ^ m * S.length ^ m ≤ degree ^ m * (tuples S m).length
  rw [length_tuples]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdeg m)

/-- `m` samples of the multilinear extension of the entries on `I`, on `log₂(|I| - 1) + 1`
variables. -/
def Setup.multilinear (C : Code F n) (k : Nat) (S : List F) (hS : S.Nodup) (hq : 0 < S.length)
    (I : List (Fin (k * n)))
    (detect : ∀ x : Bundle C k, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero) (m : Nat) :
    Setup F (List (List F)) n k m where
  C := C
  S := S
  zs := tuples (Twist.tuples S (Nat.log2 (I.length - 1) + 1)) m
  E := ((Nat.log2 (I.length - 1) + 1) * S.length ^ Nat.log2 (I.length - 1)) ^ m
  φ := Beep.multilinear (Columns.code C k) S hS hq I detect (Nat.log2 (I.length - 1)) m
    (by have := Nat.lt_log2_self (n := I.length - 1); omega)
  z₀ := []
  hS := hS
  hq := hq
  hz := by
    rw [length_tuples, Twist.FrobOneHot.tuples_card]
    exact Nat.pow_pos (Nat.pow_pos hq)

/-- The multilinear evader has error `(degree / q)^m` with `degree = log₂(|I| - 1) + 1`, the
degree of `Params.Check.multilinear`. -/
theorem Setup.multilinear_error (C : Code F n) (k : Nat) (S : List F) (hS : S.Nodup)
    (hq : 0 < S.length) (I : List (Fin (k * n)))
    (detect : ∀ x : Bundle C k, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero) (m : Nat) :
    (Setup.multilinear C k S hS hq I detect m).E * S.length ^ m ≤
      (Nat.log2 (I.length - 1) + 1) ^ m * (Setup.multilinear C k S hS hq I detect m).zs.length := by
  show ((Nat.log2 (I.length - 1) + 1) * S.length ^ Nat.log2 (I.length - 1)) ^ m * S.length ^ m ≤
    (Nat.log2 (I.length - 1) + 1) ^ m *
      (tuples (Twist.tuples S (Nat.log2 (I.length - 1) + 1)) m).length
  rw [length_tuples, Twist.FrobOneHot.tuples_card, Nat.pow_succ S.length]
  simp only [Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

/-! ## The hypotheses hold: the repetition code -/

theorem errors_all {A : Type} (f g : Fin n → A) (h : ∀ i, f i ≠ g i) :
    (errors f g).length = n := by
  unfold errors
  rw [← List.countP_eq_length_filter]
  refine Eq.trans (List.countP_eq_length.mpr ?_) List.length_finRange
  intro i _
  exact decide_eq_true (h i)

namespace Rep

/-- Two different words of the repetition code differ everywhere. -/
theorem distance (x y : CW (Repetition.code F)) (h : x ≠ y) : 3 ≤ (errors x.val y.val).length := by
  have h0 : x.val 0 ≠ y.val 0 := fun e => h (Subtype.ext (funext fun i =>
    (x.property i 0).trans (e.trans (y.property 0 i))))
  exact Nat.le_of_eq (errors_all _ _ fun i e =>
    h0 ((x.property 0 i).trans (e.trans (y.property i 0)))).symm

/-- Two words over the repetition code of length three, `m` samples of all coordinates. -/
def setup (S : List F) (hS : S.Nodup) (hq : 0 < S.length) (m : Nat) : Setup F (List F) 3 1 m :=
  Setup.univariate (Repetition.code F) 1 S hS hq (List.finRange (1 * 3))
    (fun x h => funext fun i => h i (List.mem_finRange i)) m

/-- Theorem 4.3 at the repetition code, radius one: the lists have one entry (Johnson), the
distance is three, and every challenge is charged (`M = |S|`). -/
def knowledge (S : List F) (hS : S.Nodup) (hq : 0 < S.length) (m : Nat) :
    (reduction (setup S hS hq m)).Knowledge (Wit (Repetition.code F) 1) (PairNear 1) (Near 1) :=
  Fold.knowledge (D := 1) (L := 1) (L₂ := 1) (M := S.length) (setup S hS hq m)
    (Columns.decodable_of_distance (Repetition.code F) distance (by decide))
    (Columns.pairDecodable_of_distance (Repetition.code F) distance (by decide))
    (fun c d h => Nat.lt_of_lt_of_le (by decide)
      (Columns.column_distance (Repetition.code F) distance c d h))
    (fun _ _ => List.countP_le_length)

/-- Its errors: `(q·1)³·2^m / (4·q^m)`, `4 / q` and `1 / q` over `q = |S|` challenges. -/
theorem within (S : List F) (hS : S.Nodup) (hq : 0 < S.length) (m : Nat) :
    (knowledge S hS hq m).Within
      [Params.scalarDeep S.length S.length 1 1 2 m, Frac.ofDiv 4 S.length, Frac.ofDiv 1 S.length] :=
  Fold.within (setup S hS hq m) _ _ _ _ rfl
    (Setup.univariate_error (Repetition.code F) 1 S hS hq (List.finRange (1 * 3)) _ m
      (by rw [List.length_finRange]; decide))

end Rep

/-! ## The sum-check term is needed -/

/-- The zero functional and the zero codeword. -/
def zeroF {N : Nat} (K : Code F N) : Functional K :=
  ⟨fun _ => zero, fun a b _ _ => by
    show (zero : F) = add (mul a zero) (mul b zero)
    field_alg⟩

theorem eval_zero {N E : Nat} {K : Code F N} {zs : List Z} (φ : ZeroEvader K zs m E) (z : Z)
    (i : Fin m) : φ.eval z ⟨_, K.zero_mem⟩ i = zero := by
  have hz : combine K zero zero ⟨_, K.zero_mem⟩ ⟨_, K.zero_mem⟩ = ⟨_, K.zero_mem⟩ :=
    Subtype.ext (funext fun _ => by
      show add (mul zero zero) (mul zero zero) = (zero : F)
      field_alg)
  have h := φ.linear z zero zero ⟨_, K.zero_mem⟩ ⟨_, K.zero_mem⟩ i
  rw [hz] at h
  exact h.trans (by field_alg)

theorem errors_eq {A : Type} (f g : Fin n → A) (h : ∀ i, f i = g i) :
    (errors f g).length = 0 := by
  unfold errors
  rw [← List.countP_eq_length_filter]
  exact List.countP_eq_zero.mpr fun i _ hi => of_decide_eq_true hi (h i)

/-- For the false claim `0 = 1 - a` on two zero words, a prover who sends `h = X·(X - a)` passes
at both roots of `h`: the state function flips at the two challenges `0` and `a`, at every
radius and for every code. At `D = 0` the count `D + 1` of pretender challenges is one, so the
count of round 2 needs its sum-check term. -/
#tooth sumcheck_roots_flip : ∀ (P : Setup F Z n k m) (D : Nat) (a : F) (i j i₁ : Nat)
    (m₁ : Reply F m), point P i = zero → point P j = a → a ≠ zero → a ≠ one →
    let x : PairClaim P.C k :=
      ⟨sub one a, zeroF _, zeroF _, fun _ _ => zero, fun _ _ => zero⟩
    let r : Reply F m := ⟨fun _ => zero, fun _ => zero, zero, neg a, one⟩
    i ≠ j ∧ (¬ ∃ p, PairNear D x p) ∧
      ∀ ch, ch = i ∨ ch = j → ∃ w, State P D x [(m₁, i₁), (r, ch)] w ∧
        ¬ State P D x [(m₁, i₁)] (ext P x [(m₁, i₁)] r ch w) := by
  intro P D a i j i₁ m₁ hi hj ha0 ha1 x r
  have hfalse : ∀ p, ¬ PairNear D x p := by
    intro p hp
    have h2 : add (zero : F) zero = sub one a := hp.2
    exact ha1 (eq_of_sub_eq_zero (h2.symm.trans (by field_alg))).symm
  have hlight : ¬ Heavy P D x (seed P i₁) := by
    rintro ⟨b₁, b₂, hc⟩
    have h0 : Columns.foldCount P.C P.S (weights F) D x.u x.v P.φ (seed P i₁) b₁ b₂ = 0 :=
      List.countP_eq_zero.mpr fun α _ hα => by
        obtain ⟨c, hp, _⟩ := of_decide_eq_true hα
        exact hp.2 ⟨⟨_, (Columns.code P.C k).zero_mem⟩, ⟨_, (Columns.code P.C k).zero_mem⟩,
          fun _ _ => ⟨rfl, rfl⟩⟩
    rw [h0] at hc
    exact Nat.not_lt_zero _ hc
  have hno : ∀ w, ¬ State P D x [(m₁, i₁)] w := by
    intro w hw
    cases w with
    | pair p q =>
      have hw' : Heavy P D x (seed P i₁) ∨ PairNear D x (p, q) := hw
      exact hw'.elim hlight (hfalse (p, q))
    | one c => exact hlight hw
  refine ⟨fun e => ha0 (by rw [← hj, ← e, hi]), fun ⟨p, hp⟩ => hfalse p hp, ?_⟩
  intro ch hch
  have hroot : mix (weights F) (point P ch) (zero : F) zero =
      quad zero (neg a) one (point P ch) := by
    rcases hch with e | e
    · rw [e, hi, mix_eq]
      unfold quad
      field_alg
    · rw [e, hj, mix_eq]
      unfold quad
      field_alg
  refine ⟨.one ⟨_, (Columns.code P.C k).zero_mem⟩, Or.inr ⟨?_, ?_, ?_⟩, hno _⟩
  · show add (quad zero (neg a) one zero) (quad zero (neg a) one one) = sub one a
    unfold quad
    field_alg
  · intro o
    cases o with
    | none => exact hroot
    | some t =>
      show P.φ.eval (seed P i₁) ⟨_, (Columns.code P.C k).zero_mem⟩ t =
        mix (weights F) (point P ch) zero zero
      rw [eval_zero, mix_eq]
      field_alg
  · refine Nat.le_trans (Nat.le_of_eq (errors_eq _ _ fun t => funext fun _ => ?_)) (Nat.zero_le D)
    show add (mul (sub one (point P ch)) zero) (mul (point P ch) zero) = (zero : F)
    field_alg

end

#assert_std_axioms weights quad_agree_count outClaim reduction flip₁ round₂ count₂ flip₂ count₃
  flip₃ knowledge within binary_rbr complete Setup.univariate Setup.univariate_error
  Setup.multilinear Setup.multilinear_error Rep.knowledge Rep.within sumcheck_roots_flip

end Dsig.Crypto.Beep.Fold
