import Dsig.Spine.ClaimBatch

/-! The SDG2 binary inner reduction in dsig-sheetpan/src/transition/pair.rs.
The two prefix results and all boundary claims are fixed before fresh coins.
The only evaluation passed out is a claim on the joint table. -/
namespace BinaryInner

open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch
open Dsig.BinField CommRingOps LawfulCommRing

set_option autoImplicit false
variable {R : Type} [LawfulIntegralDomain R]

/-- Accumulate x + c₀ y₀ + c₁ y₁ + … in transcript order. -/
def mix : R → List R → List R → R
  | x, c :: cs, y :: ys => mix (add x (mul c y)) cs ys
  | x, _, _ => x

private theorem mix_cancel (cs ys : List R) (x x' : R) :
    mix x cs ys = mix x' cs ys → x = x' := by
  induction cs generalizing x x' ys with
  | nil => simp [mix]
  | cons c cs ih =>
    cases ys with
    | nil => simp [mix]
    | cons y ys => exact fun h => add_right_cancel (ih ys _ _ h)

omit [LawfulIntegralDomain R] in
private theorem vectors_succ (S : List R) (n : Nat) :
    challengeVectors S (n+1) =
      (coinPairs S (challengeVectors S n)).map (fun p => p.1 :: p.2) := by
  simp [challengeVectors, coinPairs, List.map_flatMap, List.map_map, Function.comp_def]

section Counting
variable [DecidableEq R]

/-- Even when many inputs are wrong, at most one in |S| independent
coefficient vectors can hide the discrepancy. At the last differing
coordinate uniqueness follows from the two-term polynomial bound. -/
theorem mix_bound (S : List R) (hS : S.Nodup)
    (x x' : R) (ys ys' : List R) (hlen : ys.length = ys'.length)
    (bad : x :: ys ≠ x' :: ys') :
    ((challengeVectors S ys.length).filter fun cs =>
      decide (mix x cs ys = mix x' cs ys')).length * S.length ≤ S.length ^ ys.length := by
  induction ys generalizing x x' ys' with
  | nil =>
    have : ys' = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst ys'
    simp [challengeVectors, mix, show x ≠ x' from fun e => bad (by rw [e])]
  | cons y ys ih =>
    cases ys' with
    | nil => simp at hlen
    | cons y' ys' =>
      rw [List.length_cons, vectors_succ, List.filter_map, List.length_map]
      let pass := fun p : R × List R =>
        decide (mix (add x (mul p.1 y)) p.2 ys = mix (add x' (mul p.1 y')) p.2 ys')
      change ((coinPairs S (challengeVectors S ys.length)).filter pass).length * _ ≤ _
      by_cases h : ys = ys'
      · subst ys'
        have diff : [x',y'] ≠ [x,y] := by
          intro e
          simp only [List.cons.injEq] at e
          exact bad (by rw [e.1, e.2.1])
        have roots := batch_bad_challenges_le [x',y'] [x,y] rfl diff S hS
        simp only [rlc, UniPoly.evalCoeffs, mul_zero, add_zero, List.length_cons,
          List.length_nil] at roots
        have t := two_stage_weighted_le S (challengeVectors S ys.length)
          (fun c => decide (add x (mul c y) = add x' (mul c y'))) pass 1 0 S.length roots
          (fun c _ hc => by
            have none : (challengeVectors S ys.length).filter (fun cs => pass (c,cs)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro cs _ hpass
              exact (of_decide_eq_false hc) (mix_cancel cs ys _ _ (of_decide_eq_true hpass))
            rw [none]; simp)
        simpa only [Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, challengeVectors_length,
          Nat.pow_succ, Nat.mul_comm S.length] using t
      · have t := two_stage_weighted_le S (challengeVectors S ys.length)
          (fun _ => false) pass 0 1 S.length (by simp) (fun c _ _ => by
            rw [Nat.one_mul, challengeVectors_length]
            exact ih (add x (mul c y)) (add x' (mul c y')) ys' (Nat.succ.inj hlen) (fun e => h (List.cons.inj e).2))
        simpa only [Nat.one_mul, Nat.zero_mul, Nat.mul_one, Nat.zero_add, challengeVectors_length,
          Nat.pow_succ, Nat.mul_comm S.length] using t
end Counting

abbrev Table (R : Type) := List Bool → R

/-- Joint table restricted to one Boolean value of its final coordinate. -/
def side (b : Bool) (M : Table R) : Table R := fun u => M (u ++ [b])

theorem selector_restriction (M : Table R) (u : List R) (b : Bool) :
    mle (u ++ [bit b]) M = mle u (side b M) := mle_lift [b] u M

/-- Place a child weight on its half, with zeros elsewhere. -/
def place (b : Bool) (W : Table R) : Table R :=
  fun bs => if bs.getLast? = some b then W bs.dropLast else zero

theorem place_eval (b : Bool) (W : Table R) (u : List R) (s : R) :
    mle (u ++ [s]) (place b W) = mul (if b then s else sub one s) (mle u W) := by
  rw [mle_append_split, ← mle_mul_left_fn]
  congr 1
  funext bs
  cases b <;> simp [mle, mle_step_eq, place, mul_zero, add_zero, zero_add]

def inner (n : Nat) (M W : Table R) : R := boolSum n fun bs => mul (W bs) (M bs)

theorem place_inner (n : Nat) (M W : Table R) (b : Bool) :
    inner (n+1) M (place b W) = inner n (side b M) W := by
  unfold inner
  rw [Nat.add_comm n 1, boolSum_append]
  apply boolSum_congr_len
  intro bs _
  cases b <;> simp [boolSum, place, side, zero_mul, add_zero, zero_add]

private theorem inner_add (n : Nat) (M W V : Table R) (c : R) :
    inner n M (fun bs => add (W bs) (mul c (V bs))) =
      add (inner n M W) (mul c (inner n M V)) := by
  induction n generalizing M W V with
  | zero => simp only [inner, boolSum]; field_alg
  | succ n ih =>
    simp only [inner, boolSum]
    unfold inner at ih
    rw [ih (fun bs => M (false :: bs)) (fun bs => W (false :: bs)) (fun bs => V (false :: bs)),
      ih (fun bs => M (true :: bs)) (fun bs => W (true :: bs)) (fun bs => V (true :: bs))]
    field_alg

private theorem inner_scale (n : Nat) (M W : Table R) (c : R) :
    inner n M (fun bs => mul c (W bs)) = mul c (inner n M W) := by
  induction n generalizing M W with
  | zero => simp only [inner, boolSum]; field_alg
  | succ n ih =>
    simp only [inner, boolSum]
    unfold inner at ih
    rw [ih (fun bs => M (false :: bs)) (fun bs => W (false :: bs)),
      ih (fun bs => M (true :: bs)) (fun bs => W (true :: bs))]
    field_alg

theorem boundary_inner (z : List R) (M : Table R) :
    inner z.length M (weightCube (eqPairs z)) = mle z M := by
  induction z generalizing M with
  | nil => simp [inner, boolSum, eqPairs, weightCube, mle, one_mul]
  | cons r z ih =>
    rw [List.length_cons, mle, mle_step_eq, ← ih, ← ih, ← inner_scale, ← inner_scale]
    rfl

/-- Every linear functional, including evaluation and inner product,
commutes with the same independent mixing operation. -/
theorem linear_mix (f : Table R → R) (hf : ∀ W V c,
    f (fun bs => add (W bs) (mul c (V bs))) = add (f W) (mul c (f V)))
    (W : Table R) (cs : List R) (ws : List (Table R)) :
    f (fun bs => mix (W bs) cs (ws.map fun v => v bs)) =
      mix (f W) cs (ws.map f) := by
  induction cs generalizing W ws with
  | nil => simp [mix]
  | cons c cs ih =>
    cases ws with
    | nil => simp [mix]
    | cons v ws =>
      simp only [List.map_cons, mix]
      rw [← hf, ih (fun bs => add (W bs) (mul c (v bs)))]

/-- Output of two verify_prefix calls and the shared coprocessors.
n is the number of bits *before* the selector. -/
structure Frame (R : Type) (n : Nat) where
  left : Table R
  right : Table R
  x : R
  y : R
  boundary : List (Claim R)
  count : boundary.length = 4
  width : ∀ c ∈ boundary, c.1.length = n+1

namespace Frame
variable {n : Nat} (a : Frame R n)

def Holds (M : Table R) : Prop :=
  a.x = inner n (side false M) a.left ∧
  a.y = inner n (side true M) a.right ∧
  ∀ c ∈ a.boundary, c.Holds M

def target (cs : List R) : R := mix a.x cs (a.y :: a.boundary.map Prod.snd)

def truth (M : Table R) (cs : List R) : R :=
  mix (inner n (side false M) a.left) cs
    (inner n (side true M) a.right :: a.boundary.map (fun c => mle c.1 M))

def weight (cs : List R) : Table R :=
  let ws := place true a.right :: a.boundary.map (fun c => weightCube (eqPairs c.1))
  fun bs => mix (place false a.left bs) cs (ws.map fun w => w bs)

def summand (M : Table R) (cs z : List R) : R :=
  mul (mle z (a.weight cs)) (mle z M)

/-- The joint sum, with no cross terms. -/
theorem fusion (M : Table R) (cs : List R) :
    hsum (n+1) (a.summand M cs) = a.truth M cs := by
  simp only [hsum, summand, mle_bits]
  change inner (n+1) M (a.weight cs) = _
  unfold weight truth
  rw [linear_mix _ (inner_add _ _)]
  simp only [List.map_cons, place_inner, List.map_map]
  congr 2
  apply List.map_congr_left
  intro c hc
  exact a.width c hc ▸ boundary_inner c.1 M

theorem honest_target (M : Table R) (ok : a.Holds M) (cs : List R) :
    hsum (n+1) (a.summand M cs) = a.target cs := by
  rw [a.fusion, truth, target, ok.1, ok.2.1]
  congr 2
  exact List.map_congr_left fun c hc => ok.2.2 c hc

/-- Verifier's final weight at (low, selector). In characteristic two
sub one s = add one s. The first coefficient is for the right child. -/
def terminal (cs u : List R) (s : R) : R :=
  mix (mul (sub one s) (mle u a.left)) cs
    (mul s (mle u a.right) :: a.boundary.map (fun c => eqPt c.1 (u ++ [s])))

theorem terminal_eval (cs u : List R) (s : R) (hu : u.length = n) :
    mle (u ++ [s]) (a.weight cs) = a.terminal cs u s := by
  unfold weight terminal
  rw [linear_mix (mle _) (fun W V c => by rw [mle_add_fn, mle_mul_left_fn])]
  simp only [List.map_cons, place_eval, Bool.false_eq_true, ↓reduceIte, List.map_map]
  congr 2
  apply List.map_congr_left
  intro c hc
  exact (mle_weightCube _ _ (by simp [eqPairs, a.width c hc, hu])).trans (weightPt_eqPairs _ _)

theorem quadratic (M : Table R) (cs : List R) :
    IndivDegLe 2 (a.summand M cs) :=
  fun pre suf => (mle_indivDegLe (a.weight cs) pre suf).mul (mle_indivDegLe M pre suf)

theorem mixing_error [DecidableEq R] (M : Table R) (bad : ¬ a.Holds M)
    (S : List R) (hS : S.Nodup) :
    ((challengeVectors S 5).filter fun cs =>
      decide (a.target cs = a.truth M cs)).length * S.length ≤ S.length ^ 5 := by
  unfold target truth
  have diff : a.x :: a.y :: a.boundary.map Prod.snd ≠
      inner n (side false M) a.left :: inner n (side true M) a.right ::
      a.boundary.map (fun c => mle c.1 M) := by
    intro e
    simp only [List.cons.injEq] at e
    exact bad ⟨e.1, e.2.1, fun c hc => (List.map_inj_left.mp e.2.2 c hc).symm⟩
  simpa only [List.length_cons, List.length_map, a.count] using
    mix_bound S hS _ _ _ _ (by simp) diff
end Frame

/-! Compressed quadratic messages, as in structured.rs::quad_next_claim.
The strategy sees only the preceding coins when sending each pair. -/

abbrev Strategy (R : Type) := List R → R × R

def nextClaim (claim : R) (msg : R × R) (r : R) : R :=
  add msg.1 (mul r (add (add claim msg.2) (mul msg.2 r)))

/-- Traversing the prefix in reverse lets each round use the claim
computed at the shorter prefix. -/
def replay (x : R) (P : Strategy R) : List R → R
  | [] => x
  | r :: rs => nextClaim (replay x P rs) (P rs.reverse) r

def running (x : R) (P : Strategy R) (pre : List R) := replay x P pre.reverse

def polynomial (x : R) (P : Strategy R) (pre : List R) : UniPoly R :=
  ⟨[(P pre).1, add (running x P pre) (P pre).2, (P pre).2]⟩

theorem next_eval (x : R) (P : Strategy R) (pre : List R) (r : R) :
    (polynomial x P pre).eval r = running x P (pre ++ [r]) := by
  simp only [polynomial, UniPoly.eval, UniPoly.evalCoeffs, running, List.reverse_append,
    List.reverse_singleton, List.cons_append, List.nil_append, replay, List.reverse_reverse,
    nextClaim, mul_zero, add_zero]
  rw [mul_comm r (P pre).2]

theorem consistent (h₂ : ∀ r : R, add r r = zero) (x : R) (P : Strategy R) (pre : List R) :
    add ((polynomial x P pre).eval zero) ((polynomial x P pre).eval one) = running x P pre := by
  simp only [polynomial, UniPoly.eval, UniPoly.evalCoeffs, zero_mul, one_mul, add_zero]
  rw [← add_assoc, h₂, zero_add, add_assoc, h₂, add_zero]

variable [DecidableEq R]

theorem replay_ok (h₂ : ∀ r : R, add r r = zero) (x : R) (P : Strategy R)
    (F : List R → R) (pre rs : List R) :
    sumcheckAccepts 2 F (polynomial x P) (running x P pre) pre rs =
      decide (running x P (pre ++ rs) = F (pre ++ rs)) := by
  induction rs generalizing pre with
  | nil => simp [sumcheckAccepts]
  | cons r rs ih =>
    rw [sumcheckAccepts, consistent h₂, next_eval, ih]
    simp [polynomial]

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem point_length (S : List R) (k : Nat) (rs : List R)
    (h : rs ∈ challengeVectors S k) : rs.length = k := by
  induction k generalizing rs with
  | zero => simp [challengeVectors] at h; simp [h]
  | succ k ih =>
    simp only [challengeVectors, List.mem_flatMap, List.mem_map] at h
    obtain ⟨r, _, t, ht, rfl⟩ := h
    simp [ih t ht]

namespace Frame
variable {n : Nat} (a : Frame R n)

/-- Exactly n+1 round coins are drawn in the experiment. The final
value e is supplied by the prover after seeing every challenge. -/
def accepts (cs : List R) (P : Strategy R) (ρ : List R) (e : R) : Bool :=
  match ρ.getLast? with
  | none => false
  | some s => decide (mul (a.terminal cs ρ.dropLast s) e = running (a.target cs) P ρ)

/-- With a true output claim, acceptance is precisely that of degree-two
sumcheck on the product of the joint weight MLE and the table MLE. -/
theorem accepts_true (h₂ : ∀ r : R, add r r = zero)
    (M : Table R) (cs : List R) (P : Strategy R) (ρ : List R) (len : ρ.length = n+1) :
    a.accepts cs P ρ (mle ρ M) =
      sumcheckAccepts 2 (a.summand M cs) (polynomial (a.target cs) P) (a.target cs) [] ρ := by
  have h := replay_ok h₂ (a.target cs) P (a.summand M cs) [] ρ
  change sumcheckAccepts _ _ _ (a.target cs) [] ρ = decide (running _ _ ρ = a.summand M cs ρ) at h
  rw [h]
  have ne : ρ ≠ [] := by intro e; simp [e] at len
  obtain ⟨u, eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  have hu : u.length = n := by rw [eq] at len; simpa using len
  rw [eq]
  simp [accepts, summand, a.terminal_eval _ _ _ hu, eq_comm]

/-- The bad event for a reduction to one PCS claim. -/
def survives (M : Table R) (P : List R → Strategy R) (e : List R → List R → R)
    (p : List R × List R) : Bool :=
  a.accepts p.1 (P p.1) p.2 (e p.1 p.2) && decide (mle p.2 M = e p.1 p.2)

/-- Adaptive interactive bound. For a fixed false input, at most
(1 + 2(n+1))/|S| of all tapes accept with a true output claim.
No assumed round polynomials, degree certificates or endpoint laws. -/
theorem sound (h₂ : ∀ r : R, add r r = zero) (M : Table R)
    (bad : ¬ a.Holds M) (S : List R) (hS : S.Nodup)
    (P : List R → Strategy R) (e : List R → List R → R) :
    ((coinPairs (challengeVectors S 5) (challengeVectors S (n+1))).filter
      (a.survives M P e)).length * S.length ≤
        (1 + (n+1)*2) * S.length ^ (5 + (n+1)) := by
  let cancels := fun cs => decide (a.target cs = a.truth M cs)
  let B := ((challengeVectors S 5).filter cancels).length
  have t := two_stage_weighted_le (challengeVectors S 5) (challengeVectors S (n+1))
    cancels (a.survives M P e) B ((n+1)*2) S.length (Nat.le_refl _) (fun cs _ good => by
      have wrong : a.target cs ≠ hsum (n+1) (fun z => a.summand M cs ([] ++ z)) := by
        simpa [a.fusion] using of_decide_eq_false good
      have sc := sumcheck_false_claim_accept_bound 2 _ (a.quadratic M cs)
        S hS (polynomial (a.target cs) (P cs)) _ [] _ wrong
      rw [challengeVectors_length]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) sc
      intro ρ hρ accept
      change a.survives M P e (cs, ρ) = true at accept
      simp only [survives, Bool.and_eq_true, decide_eq_true_eq] at accept
      rw [← a.accepts_true h₂ M cs _ _ (point_length _ _ _ hρ), accept.2]
      exact accept.1)
  rw [challengeVectors_length, challengeVectors_length] at t
  refine Nat.le_trans t ?_
  rw [Nat.pow_add _ 5 (n+1), ← Nat.mul_assoc (1 + (n+1)*2),
    Nat.add_mul 1, Nat.one_mul, Nat.mul_comm ((n+1)*2) (S.length ^ 5)]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (a.mixing_error M bad S hS) (Nat.le_refl _))

end Frame


omit [DecidableEq R] in
private theorem compress (h₂ : ∀ r : R, add r r = zero) (g : R → R) (hg : DegLe 2 g) :
    ∃ msg : R × R, ∀ r, nextClaim (add (g zero) (g one)) msg r = g r := by
  have repr : ∃ a b c : R, ∀ r, g r = add a (mul r (add b (mul r c))) := by
    obtain ⟨⟨l⟩, hl, he⟩ := hg
    change l.length ≤ 3 at hl
    match l with
    | [] => exact ⟨zero,zero,zero,fun r => by simp [he, UniPoly.eval, UniPoly.evalCoeffs,
        mul_zero, add_zero]⟩
    | [a] => exact ⟨a,zero,zero,fun r => by simp [he, UniPoly.eval, UniPoly.evalCoeffs,
        mul_zero, add_zero]⟩
    | [a,b] => exact ⟨a,b,zero,fun r => by simp [he, UniPoly.eval, UniPoly.evalCoeffs,
        mul_zero, add_zero]⟩
    | [a,b,c] => exact ⟨a,b,c,fun r => by simp [he, UniPoly.eval, UniPoly.evalCoeffs,
        mul_zero, add_zero]⟩
    | _ :: _ :: _ :: _ :: _ => simp at hl
  obtain ⟨a,b,c,h⟩ := repr
  refine ⟨(a,c), fun r => ?_⟩
  simp only [h, nextClaim, zero_mul, one_mul, add_zero]
  rw [← add_assoc a a, h₂, zero_add, add_assoc b, h₂, add_zero, mul_comm c r]

omit [DecidableEq R] in
private theorem honest_replay (h₂ : ∀ r : R, add r r = zero)
    (F : List R → R) (hF : IndivDegLe 2 F) (N : Nat) :
    ∃ P : Strategy R, ∀ ρ : List R, ρ.length = N → running (hsum N F) P ρ = F ρ := by
  have round := fun pre : List R =>
    compress h₂ _ (degLe_roundPoly hF (N - (pre.length + 1)) pre)
  let P := fun pre => Classical.choose (round pre)
  have partial_sum (rs : List R) (len : rs.length ≤ N) :
      replay (hsum N F) P rs =
        hsum (N - rs.length) (fun z => F (rs.reverse ++ z)) := by
    induction rs with
    | nil => simp [replay]
    | cons r rs ih =>
      rw [List.length_cons] at len
      rw [replay, ih (by omega), show N - rs.length = N - (rs.length + 1) + 1 by omega]
      have step := Classical.choose_spec (round rs.reverse) r
      change nextClaim _ (P rs.reverse) _ = _ at step
      rw [List.length_reverse] at step
      rw [List.length_cons, List.reverse_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact step
  refine ⟨P, fun ρ h => ?_⟩
  have done := partial_sum ρ.reverse (by simp [h])
  simpa [running, h, hsum, boolSum] using done

/-- One honest prefix-dependent strategy works for all full challenge
points, using the same two coefficients per round as the verifier. -/
theorem Frame.complete {n : Nat} (a : Frame R n) (h₂ : ∀ r : R, add r r = zero)
    (M : Table R) (ok : a.Holds M) (cs : List R) :
    ∃ P : Strategy R, ∀ ρ : List R, ρ.length = n+1 → a.accepts cs P ρ (mle ρ M) = true := by
  obtain ⟨P,hP⟩ := honest_replay h₂ _ (a.quadratic M cs) (n+1)
  rw [a.honest_target M ok cs] at hP
  refine ⟨P, fun ρ len => ?_⟩
  rw [a.accepts_true h₂ M cs P ρ len]
  have replayed := replay_ok h₂ (a.target cs) P (a.summand M cs) [] ρ
  rw [List.nil_append, hP ρ len, decide_eq_true rfl] at replayed
  exact replayed

omit [DecidableEq R] in
theorem Frame.terminal_binary {n : Nat} (a : Frame R n) (h₂ : ∀ r : R, add r r = zero)
    (m : R) (cs u : List R) (s : R) (hu : u.length = n) :
    mle (u ++ [s]) (a.weight (m :: cs)) =
      mix (add (mul (add one s) (mle u a.left)) (mul (mul m s) (mle u a.right))) cs
        (a.boundary.map fun c => eqPt c.1 (u ++ [s])) := by
  have neg_s : neg s = s := add_right_cancel ((add_left_neg s).trans (h₂ s).symm)
  rw [a.terminal_eval _ _ _ hu, terminal, mix, sub_eq_add_neg, neg_s, mul_assoc]

theorem binExt_charTwo (x : BinExt320) : add x x = zero := by
  have two : add (one : BinExt320) one = zero := by decide
  simpa only [left_distrib, mul_one, mul_zero] using congrArg (mul x) two

set_option exponentiation.threshold 320 in
/-- SDG2's two 28-variable views, four boundary claims and 29 rounds.
Five independent mixing coins plus 29 sumcheck coins give 34 draws. -/
theorem binary_inner_sound (a : Frame BinExt320 28)
    (M : Table BinExt320) (bad : ¬ a.Holds M)
    (P : List BinExt320 → Strategy BinExt320)
    (e : List BinExt320 → List BinExt320 → BinExt320) :
    ((coinPairs (challengeVectors BinExt320.elems 5) (challengeVectors BinExt320.elems 29)).filter
      (a.survives M P e)).length * 2^320 ≤ 59 * (2^320)^34 := by
  have h := a.sound binExt_charTwo M bad BinExt320.elems BinExt320.nodup_elems P e
  rw [BinExt320.length_elems] at h
  exact h

#assert_std_axioms mix_bound selector_restriction place_eval place_inner boundary_inner
  Frame.fusion Frame.honest_target Frame.terminal_eval Frame.quadratic Frame.mixing_error
  next_eval consistent replay_ok Frame.accepts_true Frame.sound Frame.complete
  Frame.terminal_binary binary_inner_sound
end BinaryInner
