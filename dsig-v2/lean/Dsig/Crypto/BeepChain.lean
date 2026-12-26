-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BeepFold

/-!
# Folding `2^d` interleaved rows by BEEP reductions (ePrint 2026/2930, Construction 4.5, step 1)

Construction 4.1 composed with itself `d` times: a claim on a bundle of `2^d` rows is reduced to a
claim on one row, in `3·d` rounds.

* `join`, `halve`, `near_join`: a codeword of the interleaving with `2k` rows is two codewords of
  the interleaving with `k` rows, side by side, and a claim on it is a claim on the pair. A
  witness of the pair's relaxed relation is a witness of the relaxed relation of the `2k` rows.
* `Levels`: what Theorem 4.3 asks of the code at every width `2^j`: its list size `L j`, the list
  size `L (j+1)` of its pairs, a radius below the distance, and the count `M` of challenges with a
  pretender; with them the parameters of the reduction at that width.
* `chain`, `chainKnowledge`: the composition, by `Reduction.Knowledge.comp` (Lemma 2.13), and its
  round-by-round knowledge soundness.
* `chain_within`: its errors are those of Theorem 4.6 for the folding rounds: for the fold from
  `2^(j+1)` rows to `2^j`, `(M·L_j)³·ε_j / (D+1)²`, `(D + 1 + 2·L_{j+1}) / q` and `L_j / q`.
* `folding_rbr`: with one list size for every width (the Johnson list of a row) these are the
  entries of `Params.Row.folding`.
-/

namespace Dsig.Crypto.Beep.Fold

open Classical Dsig.Piop CommRingOps LawfulCommRing Dsig.Crypto.LiftWhir Dsig.ConcreteSecurity

set_option autoImplicit false

noncomputable section

variable {F Z : Type} [LawfulField F] {n k m : Nat} {C : Code F n}

/-! ## A bundle of `2k` rows as two bundles of `k` rows -/

/-- The first `k` rows of a word of `k * 2` rows. -/
def lowRows (f : Fin n → Fin (k * 2) → F) (i : Fin n) (j : Fin k) : F :=
  f i ⟨j.1, by have := j.2; omega⟩

/-- Its last `k` rows. -/
def highRows (f : Fin n → Fin (k * 2) → F) (i : Fin n) (j : Fin k) : F :=
  f i ⟨k + j.1, by have := j.2; omega⟩

/-- The scalars of two bundles, one bundle after the other. -/
def joinVal (x y : Fin (k * n) → F) (t : Fin (k * 2 * n)) : F :=
  if h : t.1 < k * n then x ⟨t.1, h⟩
  else y ⟨t.1 - k * n, by have := t.2; have h2 := Nat.mul_right_comm k 2 n; omega⟩

theorem joinVal_low (x y : Fin (k * n) → F) (J : Fin (k * 2)) (h : J.1 < k) (i : Fin n) :
    joinVal x y (Columns.slot J i) = x (Columns.slot ⟨J.1, h⟩ i) :=
  dite_eq_left (Columns.slot (⟨J.1, h⟩ : Fin k) i).isLt

theorem joinVal_high (x y : Fin (k * n) → F) (J : Fin (k * 2)) (h : k ≤ J.1) (hJ : J.1 - k < k)
    (i : Fin n) : joinVal x y (Columns.slot J i) = y (Columns.slot ⟨J.1 - k, hJ⟩ i) := by
  have hle : k * n ≤ J.1 * n := Nat.mul_le_mul_right n h
  have hsub : (J.1 - k) * n = J.1 * n - k * n := Nat.sub_mul J.1 k n
  have hn : ¬ (Columns.slot J i).1 < k * n := by
    show ¬ J.1 * n + i.1 < k * n
    omega
  refine Eq.trans (dite_eq_right hn) (congrArg y (Fin.ext ?_))
  show J.1 * n + i.1 - k * n = (J.1 - k) * n + i.1
  omega

/-- Two bundles of `k` rows as one bundle of `k * 2` rows. -/
def join (x y : Bundle C k) : Bundle C (k * 2) :=
  ⟨joinVal x.val y.val, fun J => by
    by_cases h : J.1 < k
    · have e : (fun i => joinVal x.val y.val (Columns.slot J i)) =
          fun i => x.val (Columns.slot ⟨J.1, h⟩ i) :=
        funext fun i => joinVal_low x.val y.val J h i
      show C.mem (fun i => joinVal x.val y.val (Columns.slot J i))
      rw [e]
      exact x.property ⟨J.1, h⟩
    · have hJ : J.1 - k < k := by have := J.2; omega
      have e : (fun i => joinVal x.val y.val (Columns.slot J i)) =
          fun i => y.val (Columns.slot ⟨J.1 - k, hJ⟩ i) :=
        funext fun i => joinVal_high x.val y.val J (Nat.le_of_not_lt h) hJ i
      show C.mem (fun i => joinVal x.val y.val (Columns.slot J i))
      rw [e]
      exact y.property ⟨J.1 - k, hJ⟩⟩

theorem read_join_low (x y : Bundle C k) (i : Fin n) (J : Fin (k * 2)) (h : J.1 < k) :
    Columns.read (join x y) i J = Columns.read x i ⟨J.1, h⟩ :=
  joinVal_low x.val y.val J h i

theorem read_join_high (x y : Bundle C k) (i : Fin n) (J : Fin (k * 2)) (h : k ≤ J.1)
    (hJ : J.1 - k < k) : Columns.read (join x y) i J = Columns.read y i ⟨J.1 - k, hJ⟩ :=
  joinVal_high x.val y.val J h hJ i

/-- A column of the `k * 2` rows is the column of the joined bundle when its halves are the
columns of the two bundles. -/
theorem word_of_halves (f : Fin n → Fin (k * 2) → F) (x y : Bundle C k) (i : Fin n)
    (hl : lowRows f i = Columns.read x i) (hh : highRows f i = Columns.read y i) :
    f i = Columns.read (join x y) i := by
  funext J
  by_cases h : J.1 < k
  · rw [read_join_low x y i J h]
    exact congrFun hl ⟨J.1, h⟩
  · have hk : k ≤ J.1 := Nat.le_of_not_lt h
    have hJ : J.1 - k < k := by have := J.2; omega
    have eJ : J = ⟨k + (J.1 - k), by have := J.2; omega⟩ := Fin.ext (by
      show J.1 = k + (J.1 - k)
      omega)
    rw [read_join_high x y i J hk hJ]
    refine Eq.trans ?_ (congrFun hh ⟨J.1 - k, hJ⟩)
    show f i J = f i ⟨k + (J.1 - k), by have := J.2; omega⟩
    exact congrArg (f i) eJ

theorem join_combine (a b : F) (x x' y y' : Bundle C k) :
    join (combine _ a b x x') (combine _ a b y y') = combine _ a b (join x y) (join x' y') := by
  apply Subtype.ext
  funext t
  show joinVal (fun i => add (mul a (x.val i)) (mul b (x'.val i)))
      (fun i => add (mul a (y.val i)) (mul b (y'.val i))) t =
    add (mul a (joinVal x.val y.val t)) (mul b (joinVal x'.val y'.val t))
  unfold joinVal
  by_cases h : t.1 < k * n
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]

/-- The zero bundle. -/
def zeroB (C : Code F n) (k : Nat) : Bundle C k := ⟨_, (Columns.code C k).zero_mem⟩

theorem combine_zeroB (a b : F) : combine _ a b (zeroB C k) (zeroB C k) = zeroB C k :=
  Subtype.ext (funext fun _ => by
    show add (mul a zero) (mul b zero) = (zero : F)
    field_alg)

theorem join_split (x y : Bundle C k) :
    join x y = combine _ one one (join x (zeroB C k)) (join (zeroB C k) y) := by
  have h₁ : combine _ one one x (zeroB C k) = x := Subtype.ext (funext fun t => by
    show add (mul one (x.val t)) (mul one zero) = x.val t
    field_alg)
  have h₂ : combine _ one one (zeroB C k) y = y := Subtype.ext (funext fun t => by
    show add (mul one zero) (mul one (y.val t)) = y.val t
    field_alg)
  rw [← join_combine, h₁, h₂]

/-- The claim on `k * 2` rows as a claim on its two halves. -/
def halve (x : Claim C (k * 2)) : PairClaim C k where
  μ := x.μ
  v₁ := ⟨fun p => x.v.app (join p (zeroB C k)), fun a b p p' => by
    show x.v.app (join (combine _ a b p p') (zeroB C k)) =
      add (mul a (x.v.app (join p (zeroB C k)))) (mul b (x.v.app (join p' (zeroB C k))))
    rw [← x.v.linear, ← join_combine, combine_zeroB]⟩
  v₂ := ⟨fun p => x.v.app (join (zeroB C k) p), fun a b p p' => by
    show x.v.app (join (zeroB C k) (combine _ a b p p')) =
      add (mul a (x.v.app (join (zeroB C k) p))) (mul b (x.v.app (join (zeroB C k) p')))
    rw [← x.v.linear, ← join_combine, combine_zeroB]⟩
  u := lowRows x.f
  v := highRows x.f

/-- A witness of the relaxed relation of the two halves, joined, is one of the `k * 2` rows. -/
theorem near_join (D : Nat) (x : Claim C (k * 2)) (w : Bundle C k × Bundle C k)
    (h : PairNear D (halve x) w) : Near D x (join w.1 w.2) := by
  obtain ⟨herr, hclaim⟩ := h
  refine ⟨Nat.le_trans (errors_mono _ _ _ _ fun i hi heq => hi ?_) herr, ?_⟩
  · exact word_of_halves x.f w.1 w.2 i (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · show x.v.app (join w.1 w.2) = x.μ
    rw [join_split, x.v.linear, one_mul, one_mul]
    exact hclaim

/-! ## The chain of folds -/

/-- The parameters of the reduction at every width `2^j`, with what Theorem 4.3 asks of the code
there: lists of `L j` codewords within `D` columns, lists of `L (j+1)` pairs, the radius below the
distance, and at most `M` challenges with a pretender. -/
structure Levels (C : Code F n) (Z : Type) (m D M : Nat) (L : Nat → Nat) where
  P : (j : Nat) → Setup C Z (2 ^ j) m
  list : ∀ j, Columns.Decodable C (2 ^ j) D (L j)
  pairs : ∀ j, Columns.PairDecodable C (2 ^ j) D (L (j + 1))
  dist : ∀ j (c d : Bundle C (2 ^ j)), c ≠ d →
    D < (errors (Columns.read c) (Columns.read d)).length
  mca : ∀ j (u v : Fin n → Fin (2 ^ j) → F),
    (P j).S.countP (fun a => decide (∃ c, Columns.pretender C (weights F) D u v a c)) ≤ M

variable {D M : Nat} {L : Nat → Nat}

/-- Three rounds for each fold. -/
def rounds : Nat → Nat
  | 0 => 0
  | d + 1 => 3 + rounds d

/-- **Construction 4.5, step 1.** From `2^d` rows to one row by `d` reductions of Construction
4.1, the widest first. -/
def chain (V : Levels C Z m D M L) :
    (d : Nat) → Reduction (Claim C (2 ^ d)) (Claim C 1) (Reply F m) (rounds d)
  | 0 => Reduction.idle (Claim C 1) (Reply F m)
  | d + 1 => ((reduction (V.P d)).pullback halve).comp (chain V d)

/-- The state witnesses of the chain: those of its first fold, or those of the rest. -/
def ChainWit (C : Code F n) : Nat → Type
  | 0 => Bundle C 1
  | d + 1 => Wit C (2 ^ d) ⊕ ChainWit C d

/-- The chain has round-by-round knowledge soundness with relaxation `(Near D, Near D)`: from the
`2^d`-row interleaving to the code, both at radius `D`. -/
def chainKnowledge (V : Levels C Z m D M L) :
    (d : Nat) → (chain V d).Knowledge (ChainWit C d) (Near D) (Near D)
  | 0 => Reduction.Knowledge.idle (Near D)
  | d + 1 =>
    ((knowledge (V.P d) (V.list d) (V.pairs d) (V.dist d) (V.mca d)).pullback halve
      (fun w => join w.1 w.2) (near_join D)).comp (chainKnowledge V d)

/-- The errors of the folding rounds in Theorem 4.6, the widest fold first: for the fold from
`2^(j+1)` rows to `2^j`, with `deg j / q` the error of one sample of the evader at width `2^j`. -/
def chainErrors (q M D : Nat) (L deg : Nat → Nat) (m : Nat) : Nat → List Frac
  | 0 => []
  | d + 1 =>
    [Params.scalarDeep q M (L d) D (deg d) m, Frac.ofDiv (D + 1 + 2 * L (d + 1)) q,
      Frac.ofDiv (L d) q] ++ chainErrors q M D L deg m d

/-- **Theorem 4.6, the folding rounds.** -/
theorem chain_within (V : Levels C Z m D M L) {q : Nat} {deg : Nat → Nat}
    (hq : ∀ j, (V.P j).S.length = q)
    (hE : ∀ j, (V.P j).E * q ^ m ≤ deg j ^ m * (V.P j).zs.length) :
    ∀ d, (chainKnowledge V d).Within (chainErrors q M D L deg m d)
  | 0 => Reduction.Knowledge.within_idle (Near D)
  | d + 1 =>
    Reduction.Knowledge.within_comp _ _
      (Reduction.Knowledge.within_pullback _ halve _ _
        (within (V.P d) (V.list d) (V.pairs d) (V.dist d) (V.mca d) (hq d) (hE d)))
      (chain_within V hq hE d)

/-! ## The entries of `Row.folding` -/

theorem folding_succ (x : Params.Row) (q depth m : Nat) (c : Params.Check) :
    x.folding q (depth + 1) m c =
      x.binary q q (c.degree (x.dim * 2 ^ depth)) m ++ x.folding q depth m c := by
  have h1 : ∀ a : Nat, depth + 1 - (Nat.succ a + 1) = depth - (a + 1) :=
    fun a => Nat.add_sub_add_right depth 1 (a + 1)
  unfold Params.Row.folding
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [h1, Nat.zero_add, Nat.add_sub_cancel]

theorem folding_eq (x : Params.Row) (q m : Nat) (c : Params.Check) : ∀ depth,
    x.folding q depth m c =
      chainErrors q q x.r (fun _ => x.L) (fun j => c.degree (x.dim * 2 ^ j)) m depth
  | 0 => rfl
  | depth + 1 =>
    (folding_succ x q depth m c).trans
      (congrArg (x.binary q q (c.degree (x.dim * 2 ^ depth)) m ++ ·) (folding_eq x q m c depth))

/-- **The folding rounds with the errors of `Row.folding`.** With one list size `x.L` at radius
`x.r` for every width, every challenge charged, and an evader of error `(degree / q)^m` at width
`2^j` for `degree = c.degree (x.dim · 2^j)`, the `3·depth` fractions of the chain are at most the
entries of `Params.Row.folding`, in order. -/
theorem folding_rbr (x : Params.Row) (q : Nat) (c : Params.Check)
    (V : Levels C Z m x.r q (fun _ => x.L)) (hq : ∀ j, (V.P j).S.length = q)
    (hE : ∀ j, (V.P j).E * q ^ m ≤ c.degree (x.dim * 2 ^ j) ^ m * (V.P j).zs.length)
    (depth : Nat) : (chainKnowledge V depth).Within (x.folding q depth m c) := by
  rw [folding_eq]
  exact chain_within V hq hE depth

end

#assert_std_axioms join halve near_join chain chainKnowledge chain_within folding_eq folding_rbr

end Dsig.Crypto.Beep.Fold
