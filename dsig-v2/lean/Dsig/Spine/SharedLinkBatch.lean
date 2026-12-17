/-
# `Dsig.Spine.SharedLinkBatch` — joint soundness of the shared pointer-link batch

`crates/dsig-slab/src/pointer_link/shared.rs` (taken when `PointerLink::shared_batches` is set)
reduces the claim batches of every host of a pointer link, the `SegClaims` pairs `pending` that
`row_claims` builds, with one degree-2 sum-check instead of one sum-check per batch. A segment
`s` has `vars_s` free variables (`SegClaims::free_vars`), a table `m_s` over them (the
segment's fold) and claims `⟨L_si, m_s⟩ = v_si`. Over `n ≥ max_s vars_s` variables:

1. one coefficient challenge `β_s` per segment; target `t_s = Σ_i β_s^i v_si`, weight
   `w_s = Σ_i β_s^i L_si`;
2. for `i = 0, …, n`: each segment with `n - vars_s = i` draws its own mix `μ_s` and the claim
   gains `μ_s t_s`; then, for `i < n`, the sender's round polynomial of degree at most two must
   sum over `{0, 1}` to the claim, a challenge `r_i` is drawn, and the claim becomes the
   polynomial's value at `r_i`;
3. the sender sends `v_s` per segment and the verifier checks
   `claim = Σ_s μ_s v_s W_s(β_s, point[n - vars_s ..])`; each `(point_s, v_s)` is handed on as
   a claim on the table.

A segment enters exactly when the variables left are its own, so it never carries a dummy
variable and the batch is sound over any integral domain. The characteristic-2 remark in the
Rust header explains why a segment cannot enter earlier: summed over `n - vars_s` dummy
variables its sum would be multiplied by `2^(n - vars_s) = 0`.

* `shared_link_batch_sound`: if some claim of some segment is false, then for any sender whose
  round polynomials and terminal values depend on every coin drawn before them, the coin tuples
  on which the verifier accepts *and* every reduced claim `m~_s(point_s) = v_s` is true are at
  most `(Σ_s (K_s - 1) + E + 2n) · |S|^(2E + n - 1)` of the `|S|^(2E + n)`, `E` the number of
  segments and `K_s` the claims of segment `s`. The coefficient challenges are counted here:
  the hypothesis is a false claim before `β_s` is drawn, and `β_s` hides it on at most
  `K_s - 1` values (`batch_bad_challenges_le`). Each mix hides a false target on at most one
  value (the gap `(c - T) + μ (t_s - T_s)` is linear in `μ` and not zero), and each round on at
  most two (`sumcheck_round_agree_le`). The count is `Twist.rbr_count` over the coins in
  transcript order (`schedule`), with the state function `Live`: the claim is the true value
  `Σ_{entered} μ_s psum_s` and every segment not yet entered is true.
* `shared_link_batch_complete`: with true claims, the sender of the true round polynomials
  (`honestP`) and terminal values (`honestE`) is accepted on every coin tuple.
* `example_bound`, `example_zero_mix`: two segments of one and zero free variables, one false
  claim; at most half of the `8^5` tuples get through, and the one bad value of the false
  segment's mix does let the false claim through.

Correspondence with `shared.rs`:

* `schedule`: `verify` draws `t.challenge_exts(2 * groups.len())`, one per segment with the
  groups flattened as host, pointer, host, pointer, …, then runs `for i in 0..=n`, drawing the
  mixes of the segments with `n - free_vars = i` in that order and then the round challenge.
* `claimStep`: a mix is `claim = claim + h.target(c[0]) * mix[0]`; a round is
  `a.reduce_round(claim, &recv, 2, r)`.
* `Seg.target`, `Seg.wt`, `Seg.weightAt`: `SegClaims::target`, `SegClaims::weights`,
  `SegClaims::weight_eval`.
* `segPoint`, `finalSum`, `accepts`: `&point[n - h.free_vars()..]`, the closing loop over the
  groups, and `a.zero(claim)`; `reducedTrue`: the claims pushed onto `claims`.
* `honestP`, `honestE`: `prove`, whose terms with `w.len() == 1 << (n - i)` are exactly the
  entered segments.

Separate obligations:

* `dsig_field::sumcheck::reduce_round` of degree 2 on `[h(0), h(x_2)]` evaluates at `r` the
  polynomial of degree at most two with those values and `h(0) + h(1) = claim`, so every Rust
  round message is a polynomial that passes the round check here.
* `Weight::eval` (a point or a `Gather`) is the multilinear extension of the table
  `Weight::add_to` writes, which makes `weight_eval` equal to `weightAt`.
* `fold_shared` is the segment's table with the shared block bound, `dsig_field::poly::fold`
  binds the lowest index bit first as `mle` binds its first coordinate, and `layout.lift` with
  `SegClaims::point` places `(point_s, v_s)` on the slab.
* The counts are for fresh independent public coins; the Fiat–Shamir framing over
  `BinTranscript`, including that every claim and round message is absorbed before the coins
  after it, is separate.
* This is the transparent mode; the hidden `Algebra` mode is separate. -/
import Dsig.Spine.ClaimBatch

namespace Dsig.Spine.SharedLinkBatch

open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {R : Type}

/-! ## Segments -/

/-- One term of the batch: a table `m` over `vars` free variables (the segment's fold) and the
claims on it, each a weight `L` on the cube and a claimed value of `⟨L, m⟩ = Σ_x L(x) m(x)`. -/
structure Seg (R : Type) where
  vars : Nat
  table : List Bool → R
  claims : List ((List Bool → R) × R)

namespace Seg

variable [CommRingOps R]

/-- `Σ_i β^i L_i(x)`, the weights at the coefficient challenge `β` (Rust `SegClaims::weights`). -/
def wt (g : Seg R) (β : R) (x : List Bool) : R := rlc β (g.claims.map fun c => c.1 x)

/-- `Σ_i β^i v_i`, the segment's target (Rust `SegClaims::target`). -/
def target (g : Seg R) (β : R) : R := rlc β (g.claims.map fun c => c.2)

/-- `⟨L, m⟩ = Σ_x L(x) m(x)` over the segment's cube. -/
def value (g : Seg R) (L : List Bool → R) : R := boolSum g.vars fun x => mul (L x) (g.table x)

/-- The true value of the target, `⟨Σ_i β^i L_i, m⟩`. -/
def truth (g : Seg R) (β : R) : R := g.value (g.wt β)

/-- `Σ_i β^i L~_i(ρ)`, the verifier's weight at the bound point (Rust `SegClaims::weight_eval`). -/
def weightAt (g : Seg R) (β : R) (ρ : List R) : R := rlc β (g.claims.map fun c => mle ρ c.1)

/-- Every claim on the segment is true. -/
def Holds (g : Seg R) : Prop := ∀ c ∈ g.claims, g.value c.1 = c.2

/-- The true partial sum after binding `ρ`, with `k` variables still summed:
`Σ_{x ∈ {0,1}^k} w~(ρ, x) m~(ρ, x)`. -/
def psum (g : Seg R) (k : Nat) (β : R) (ρ : List R) : R :=
  boolSum k fun x => mul (mle ρ fun bs => g.wt β (bs ++ x)) (mle ρ fun bs => g.table (bs ++ x))

end Seg

/-- `t~(ρ, 0, x)` and `t~(ρ, 1, x)`: a table's extension at `ρ` with the next variable `0` or `1`. -/
def lo [CommRingOps R] (t : List Bool → R) (ρ : List R) (x : List Bool) : R :=
  mle ρ fun bs => t (bs ++ false :: x)

def hi [CommRingOps R] (t : List Bool → R) (ρ : List R) (x : List Bool) : R :=
  mle ρ fun bs => t (bs ++ true :: x)

namespace Seg

variable [CommRingOps R]

/-- The coefficients of `X ↦ psum k β (ρ ++ [X])`, a polynomial of degree two. -/
def c0 (g : Seg R) (k : Nat) (β : R) (ρ : List R) : R :=
  boolSum k fun x => mul (lo (g.wt β) ρ x) (lo g.table ρ x)

def c1 (g : Seg R) (k : Nat) (β : R) (ρ : List R) : R :=
  boolSum k fun x => add (mul (lo (g.wt β) ρ x) (sub (hi g.table ρ x) (lo g.table ρ x)))
    (mul (sub (hi (g.wt β) ρ x) (lo (g.wt β) ρ x)) (lo g.table ρ x))

def c2 (g : Seg R) (k : Nat) (β : R) (ρ : List R) : R :=
  boolSum k fun x => mul (sub (hi (g.wt β) ρ x) (lo (g.wt β) ρ x))
    (sub (hi g.table ρ x) (lo g.table ρ x))

end Seg

def blank [CommRingOps R] : Seg R := ⟨0, fun _ => zero, []⟩

/-- Segment `s` of the batch (segments are numbered as the Rust flattens the groups: host,
pointer, host, pointer, …). -/
def seg [CommRingOps R] (segs : List (Seg R)) (s : Nat) : Seg R := segs[s]?.getD blank

/-! ## The schedule of coins -/

/-- What a coin is used for: segment `s`'s coefficient challenge, segment `s`'s mix, or a
sum-check round challenge. -/
inductive Stage where
  | coef (s : Nat)
  | mix (s : Nat)
  | round
  deriving DecidableEq, Repr

/-- The number of round challenges in a list of stages. -/
def rounds : List Stage → Nat
  | [] => 0
  | .round :: L => rounds L + 1
  | .coef _ :: L => rounds L
  | .mix _ :: L => rounds L

section Schedule

variable [CommRingOps R]

/-- The mixes of the segments with `j` free variables, in segment order. -/
def mixesAt (segs : List (Seg R)) (j : Nat) : List Stage :=
  ((List.range segs.length).filter fun s => (seg segs s).vars == j).map Stage.mix

/-- The rounds with `j` variables left: the segments of `j` free variables enter, then (if
`j > 0`) one round binds a variable. -/
def body (segs : List (Seg R)) : Nat → List Stage
  | 0 => mixesAt segs 0
  | j + 1 => mixesAt segs (j + 1) ++ Stage.round :: body segs j

/-- The coins of `shared::verify` in transcript order over `n` variables: one coefficient
challenge per segment, then round `i = 0, …, n` mixes in the segments with `n - vars = i` and
(for `i < n`) draws the round challenge. -/
def schedule (segs : List (Seg R)) (n : Nat) : List Stage :=
  (List.range segs.length).map Stage.coef ++ body segs n

/-- How many values of each coin can bring a false statement back to a true one. -/
def stageDeg (segs : List (Seg R)) : Stage → Nat
  | .coef s => (seg segs s).claims.length - 1
  | .mix _ => 1
  | .round => 2

end Schedule

/-! ## The verifier -/

/-- The public part of the verifier's state: the coins so far, the coefficient challenge and
the mix of each segment, and the round challenges. -/
structure Pub (R : Type) where
  coins : List R
  beta : Nat → R
  mix : Nat → R
  point : List R

def upd (f : Nat → R) (s : Nat) (r : R) : Nat → R := fun t => if t = s then r else f t

def Pub.init [CommRingOps R] : Pub R := ⟨[], fun _ => zero, fun _ => zero, []⟩

def pubStep (p : Pub R) : Stage → R → Pub R
  | .coef s, r => ⟨p.coins ++ [r], upd p.beta s r, p.mix, p.point⟩
  | .mix s, r => ⟨p.coins ++ [r], p.beta, upd p.mix s r, p.point⟩
  | .round, r => ⟨p.coins ++ [r], p.beta, p.mix, p.point ++ [r]⟩

section Verifier

variable [CommRingOps R] [DecidableEq R]

/-- The running claim. A mix adds `mix · target`; a round accepts the sender's polynomial
`P coins` of degree at most two whose values at `0` and `1` sum to the claim, and moves to its
value at the challenge. -/
def claimStep (segs : List (Seg R)) (P : List R → UniPoly R) (p : Pub R) :
    Stage → R → Option R → Option R
  | _, _, none => none
  | .coef _, _, some c => some c
  | .mix s, r, some c => some (add c (mul r ((seg segs s).target (p.beta s))))
  | .round, r, some c =>
    if (P p.coins).coeffs.length ≤ 3 ∧ add ((P p.coins).eval zero) ((P p.coins).eval one) = c
    then some ((P p.coins).eval r) else none

def step (segs : List (Seg R)) (P : List R → UniPoly R) (st : Pub R × Option R) (g : Stage)
    (r : R) : Pub R × Option R :=
  (pubStep st.1 g r, claimStep segs P st.1 g r st.2)

def run (segs : List (Seg R)) (P : List R → UniPoly R) :
    List Stage → Pub R × Option R → List R → Pub R × Option R
  | g :: gs, st, r :: rs => run segs P gs (step segs P st g r) rs
  | _, st, _ => st

end Verifier

def pubRun : List Stage → Pub R → List R → Pub R
  | g :: gs, p, r :: rs => pubRun gs (pubStep p g r) rs
  | _, p, _ => p

section Final

variable [CommRingOps R]

/-- Segment `s`'s point: the round challenges drawn since it entered, `point[n - vars ..]`. -/
def segPoint (segs : List (Seg R)) (n : Nat) (p : Pub R) (s : Nat) : List R :=
  p.point.drop (n - (seg segs s).vars)

/-- `Σ_{s < E} f s`. -/
def sumBelow (f : Nat → R) : Nat → R
  | 0 => zero
  | E + 1 => add (sumBelow f E) (f E)

/-- The final check's right side, `Σ_s mix_s · v_s · W_s(β_s, point_s)`. -/
def finalSum (segs : List (Seg R)) (n : Nat) (p : Pub R) (v : Nat → R) : R :=
  sumBelow (fun s => mul (p.mix s) (mul (v s) ((seg segs s).weightAt (p.beta s) (segPoint segs n p s))))
    segs.length

variable [DecidableEq R]

/-- The verifier of `shared::verify` on the coins `rs`, against the sender's round polynomials
`P` and terminal values `e`: every round check passes and the last claim is `finalSum`. -/
def accepts (segs : List (Seg R)) (n : Nat) (P : List R → UniPoly R) (e : List R → Nat → R)
    (rs : List R) : Bool :=
  match run segs P (schedule segs n) (Pub.init, some zero) rs with
  | (p, some c) => decide (c = finalSum segs n p (e rs))
  | (_, none) => false

/-- The reduced claims the batch hands on are true: `v_s = m~_s(point_s)` for every segment. -/
def reducedTrue (segs : List (Seg R)) (n : Nat) (e : List R → Nat → R) (rs : List R) : Bool :=
  (List.range segs.length).all fun s =>
    decide (e rs s = mle (segPoint segs n (pubRun (schedule segs n) Pub.init rs) s) (seg segs s).table)

end Final

/-! ## Algebra -/

section Alg

variable [LawfulIntegralDomain R]

theorem boolSum_add_fn : ∀ (k : Nat) (f g : List Bool → R),
    boolSum k (fun x => add (f x) (g x)) = add (boolSum k f) (boolSum k g)
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show add (boolSum k fun x => add (f (false :: x)) (g (false :: x)))
        (boolSum k fun x => add (f (true :: x)) (g (true :: x))) =
      add (add (boolSum k fun x => f (false :: x)) (boolSum k fun x => f (true :: x)))
        (add (boolSum k fun x => g (false :: x)) (boolSum k fun x => g (true :: x)))
    rw [boolSum_add_fn k, boolSum_add_fn k]
    field_alg

theorem boolSum_mul_left (c : R) : ∀ (k : Nat) (f : List Bool → R),
    boolSum k (fun x => mul c (f x)) = mul c (boolSum k f)
  | 0, _ => rfl
  | k + 1, f => by
    show add (boolSum k fun x => mul c (f (false :: x))) (boolSum k fun x => mul c (f (true :: x))) =
      mul c (add (boolSum k fun x => f (false :: x)) (boolSum k fun x => f (true :: x)))
    rw [boolSum_mul_left c k, boolSum_mul_left c k]
    field_alg

theorem boolSum_congr (k : Nat) (f g : List Bool → R) (h : ∀ x, f x = g x) :
    boolSum k f = boolSum k g := by
  rw [funext h]

theorem sumBelow_congr (f g : Nat → R) : ∀ E, (∀ s, s < E → f s = g s) → sumBelow f E = sumBelow g E
  | 0, _ => rfl
  | E + 1, h => by
    show add (sumBelow f E) (f E) = add (sumBelow g E) (g E)
    rw [sumBelow_congr f g E (fun s hs => h s (by omega)), h E (by omega)]

theorem sumBelow_add (f g : Nat → R) : ∀ E,
    sumBelow (fun s => add (f s) (g s)) E = add (sumBelow f E) (sumBelow g E)
  | 0 => by show (zero : R) = add zero zero; rw [add_zero]
  | E + 1 => by
    show add (sumBelow (fun s => add (f s) (g s)) E) (add (f E) (g E)) =
      add (add (sumBelow f E) (f E)) (add (sumBelow g E) (g E))
    rw [sumBelow_add f g E]
    field_alg

theorem sumBelow_mul (c : R) (f : Nat → R) : ∀ E,
    sumBelow (fun s => mul c (f s)) E = mul c (sumBelow f E)
  | 0 => by show (zero : R) = mul c zero; rw [mul_zero]
  | E + 1 => by
    show add (sumBelow (fun s => mul c (f s)) E) (mul c (f E)) = mul c (add (sumBelow f E) (f E))
    rw [sumBelow_mul c f E]
    field_alg

/-- Changing one summand that was zero adds its new value. -/
theorem sumBelow_single (f f' : Nat → R) (s : Nat) : ∀ E, s < E →
    (∀ t, t < E → t ≠ s → f' t = f t) → f s = zero → sumBelow f' E = add (sumBelow f E) (f' s)
  | 0, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | E + 1, hs, h, hz => by
    show add (sumBelow f' E) (f' E) = add (add (sumBelow f E) (f E)) (f' s)
    by_cases he : s = E
    · subst he
      rw [sumBelow_congr f' f s (fun t ht => h t (by omega) (by omega)), hz, add_zero]
    · rw [sumBelow_single f f' s E (by omega) (fun t ht hts => h t (by omega) hts) hz,
        h E (by omega) (fun h' => he h'.symm)]
      field_alg

/-- **The extension is affine in its last coordinate.** -/
theorem mle_snoc : ∀ (ρ : List R) (t : List Bool → R) (x : List Bool) (r : R),
    mle (ρ ++ [r]) (fun bs => t (bs ++ x)) = add (lo t ρ x) (mul r (sub (hi t ρ x) (lo t ρ x)))
  | [], _, _, _ => rfl
  | a :: ρ, t, x, r => by
    have h0 := mle_snoc ρ (fun y => t (false :: y)) x r
    have h1 := mle_snoc ρ (fun y => t (true :: y)) x r
    simp only [lo, hi] at h0 h1
    show add (mle (ρ ++ [r]) fun bs => t (false :: (bs ++ x)))
        (mul a (sub (mle (ρ ++ [r]) fun bs => t (true :: (bs ++ x)))
          (mle (ρ ++ [r]) fun bs => t (false :: (bs ++ x))))) =
      add (add (mle ρ fun bs => t (false :: (bs ++ false :: x)))
          (mul a (sub (mle ρ fun bs => t (true :: (bs ++ false :: x)))
            (mle ρ fun bs => t (false :: (bs ++ false :: x))))))
        (mul r (sub (add (mle ρ fun bs => t (false :: (bs ++ true :: x)))
            (mul a (sub (mle ρ fun bs => t (true :: (bs ++ true :: x)))
              (mle ρ fun bs => t (false :: (bs ++ true :: x))))))
          (add (mle ρ fun bs => t (false :: (bs ++ false :: x)))
            (mul a (sub (mle ρ fun bs => t (true :: (bs ++ false :: x)))
              (mle ρ fun bs => t (false :: (bs ++ false :: x))))))))
    rw [h0, h1]
    field_alg

theorem Seg.psum_succ (g : Seg R) (k : Nat) (β : R) (ρ : List R) :
    g.psum (k + 1) β ρ = add (g.psum k β (ρ ++ [zero])) (g.psum k β (ρ ++ [one])) := by
  unfold Seg.psum
  rw [boolSum_congr k (fun x => mul (mle (ρ ++ [zero]) fun bs => g.wt β (bs ++ x))
      (mle (ρ ++ [zero]) fun bs => g.table (bs ++ x)))
      (fun x => mul (lo (g.wt β) ρ x) (lo g.table ρ x))
      (fun x => by rw [mle_snoc, mle_snoc]; field_alg),
    boolSum_congr k (fun x => mul (mle (ρ ++ [one]) fun bs => g.wt β (bs ++ x))
      (mle (ρ ++ [one]) fun bs => g.table (bs ++ x)))
      (fun x => mul (hi (g.wt β) ρ x) (hi g.table ρ x))
      (fun x => by rw [mle_snoc, mle_snoc]; field_alg)]
  rfl

theorem Seg.psum_snoc (g : Seg R) (k : Nat) (β : R) (ρ : List R) (r : R) :
    g.psum k β (ρ ++ [r]) =
      add (g.c0 k β ρ) (mul r (add (g.c1 k β ρ) (mul r (g.c2 k β ρ)))) := by
  unfold Seg.psum Seg.c0 Seg.c1 Seg.c2
  rw [boolSum_congr k _ (fun x => add (mul (lo (g.wt β) ρ x) (lo g.table ρ x))
      (mul r (add (add (mul (lo (g.wt β) ρ x) (sub (hi g.table ρ x) (lo g.table ρ x)))
        (mul (sub (hi (g.wt β) ρ x) (lo (g.wt β) ρ x)) (lo g.table ρ x)))
        (mul r (mul (sub (hi (g.wt β) ρ x) (lo (g.wt β) ρ x))
          (sub (hi g.table ρ x) (lo g.table ρ x)))))))
      (fun x => by rw [mle_snoc, mle_snoc]; field_alg),
    boolSum_add_fn, boolSum_mul_left, boolSum_add_fn, boolSum_mul_left]

theorem Seg.psum_vars (g : Seg R) (β : R) : g.psum g.vars β [] = g.truth β := rfl

theorem Seg.psum_zero (g : Seg R) (β : R) (ρ : List R) :
    g.psum 0 β ρ = mul (mle ρ (g.wt β)) (mle ρ g.table) := by
  simp only [Seg.psum, boolSum, List.append_nil]

theorem Seg.mle_wt (g : Seg R) (β : R) (ρ : List R) : mle ρ (g.wt β) = g.weightAt β ρ := by
  have h := mle_rlc β ρ (g.claims.map fun c => c.1)
  simp only [List.map_map] at h
  exact h

/-- `⟨Σ_i β^i L_i, m⟩ = Σ_i β^i ⟨L_i, m⟩`. -/
theorem boolSum_rlc (k : Nat) (β : R) (m : List Bool → R) :
    ∀ (cs : List ((List Bool → R) × R)),
      boolSum k (fun x => mul (rlc β (cs.map fun c => c.1 x)) (m x)) =
        rlc β (cs.map fun c => boolSum k fun x => mul (c.1 x) (m x))
  | [] => by
    show boolSum k (fun x => mul zero (m x)) = zero
    rw [boolSum_mul_left, zero_mul]
  | c :: cs => by
    show boolSum k (fun x => mul (add (c.1 x) (mul β (rlc β (cs.map fun c => c.1 x)))) (m x)) =
      add (boolSum k fun x => mul (c.1 x) (m x))
        (mul β (rlc β (cs.map fun c => boolSum k fun x => mul (c.1 x) (m x))))
    rw [boolSum_congr k _ (fun x => add (mul (c.1 x) (m x))
        (mul β (mul (rlc β (cs.map fun c => c.1 x)) (m x)))) (fun x => by field_alg),
      boolSum_add_fn, boolSum_mul_left, boolSum_rlc k β m cs]

theorem Seg.truth_eq (g : Seg R) (β : R) :
    g.truth β = rlc β (g.claims.map fun c => g.value c.1) :=
  boolSum_rlc g.vars β g.table g.claims

end Alg


/-! ## The state function

A coin prefix leaves `rest`, the stages still ahead. A segment has *entered* once its mix is no
longer ahead. The true running value is `Σ_{entered} mix_s · psum_s`, with as many variables
left as there are rounds ahead; a state is *live* when the verifier's claim is this value and
every segment not yet entered is true (its claims, or its target at its drawn coefficient). -/

section State

variable [CommRingOps R]

/-- `Σ_{s entered} mix_s · f s`. -/
def entSum (segs : List (Seg R)) (rest : List Stage) (p : Pub R) (f : Nat → R) : R :=
  sumBelow (fun s => if Stage.mix s ∈ rest then zero else mul (p.mix s) (f s)) segs.length

/-- The true value of the running claim. -/
def trueVal (segs : List (Seg R)) (n : Nat) (rest : List Stage) (p : Pub R) : R :=
  entSum segs rest p fun s => (seg segs s).psum (rounds rest) (p.beta s) (segPoint segs n p s)

/-- The true round polynomial before the round whose remaining stages are `L`. -/
def roundPoly (segs : List (Seg R)) (n : Nat) (L : List Stage) (p : Pub R) : UniPoly R :=
  ⟨[entSum segs L p fun s => (seg segs s).c0 (rounds L) (p.beta s) (segPoint segs n p s),
    entSum segs L p fun s => (seg segs s).c1 (rounds L) (p.beta s) (segPoint segs n p s),
    entSum segs L p fun s => (seg segs s).c2 (rounds L) (p.beta s) (segPoint segs n p s)]⟩

/-- A segment not yet entered is true: its claims before its coefficient is drawn, its target
after. -/
def SegOk (segs : List (Seg R)) (rest : List Stage) (p : Pub R) (s : Nat) : Prop :=
  Stage.mix s ∈ rest →
    (Stage.coef s ∈ rest → (seg segs s).Holds) ∧
    (Stage.coef s ∉ rest → (seg segs s).target (p.beta s) = (seg segs s).truth (p.beta s))

def Live (segs : List (Seg R)) (n : Nat) (rest : List Stage) (st : Pub R × Option R) : Prop :=
  st.2 = some (trueVal segs n rest st.1) ∧ ∀ s, s < segs.length → SegOk segs rest st.1 s

/-- The round challenges drawn and ahead make `n`, and an entered segment has at least as many
free variables as rounds ahead. -/
def Inv (segs : List (Seg R)) (n : Nat) (rest : List Stage) (p : Pub R) : Prop :=
  p.point.length + rounds rest = n ∧
    ∀ s, s < segs.length → Stage.mix s ∉ rest → rounds rest ≤ (seg segs s).vars

/-- What the schedule guarantees at each stage: a coefficient is drawn once and before its
segment's mix; a mix comes once, after its coefficient, with exactly `vars` rounds after it. -/
def HeadOk (segs : List (Seg R)) : Stage → List Stage → Prop
  | .coef s, L => s < segs.length ∧ Stage.coef s ∉ L ∧ Stage.mix s ∈ L
  | .mix s, L => s < segs.length ∧ Stage.coef s ∉ L ∧ Stage.mix s ∉ L ∧ rounds L = (seg segs s).vars
  | .round, _ => True

def WF (segs : List (Seg R)) : List Stage → Prop
  | [] => True
  | g :: L => HeadOk segs g L ∧ WF segs L

end State

noncomputable def liveB [CommRingOps R] (segs : List (Seg R)) (n : Nat) (rest : List Stage)
    (st : Pub R × Option R) : Bool := by
  classical exact decide (Live segs n rest st)

theorem liveB_iff [CommRingOps R] (segs : List (Seg R)) (n : Nat) (rest : List Stage)
    (st : Pub R × Option R) : liveB segs n rest st = true ↔ Live segs n rest st := by
  unfold liveB; simp

theorem liveB_false [CommRingOps R] (segs : List (Seg R)) (n : Nat) (rest : List Stage)
    (st : Pub R × Option R) (h : ¬ Live segs n rest st) : liveB segs n rest st = false :=
  Bool.eq_false_iff.mpr (fun h' => h ((liveB_iff segs n rest st).mp h'))

section Steps

variable [LawfulIntegralDomain R] [DecidableEq R] (segs : List (Seg R)) (n : Nat)

theorem entSum_congr (rest : List Stage) (p : Pub R) (f f' : Nat → R)
    (h : ∀ s, s < segs.length → Stage.mix s ∉ rest → f s = f' s) :
    entSum segs rest p f = entSum segs rest p f' := by
  unfold entSum
  refine sumBelow_congr _ _ _ (fun s hs => ?_)
  by_cases hm : Stage.mix s ∈ rest
  · simp only [hm, ite_true]
  · simp only [hm, ite_false, h s hs hm]

theorem entSum_rest (rest rest' : List Stage) (p : Pub R) (f : Nat → R)
    (h : ∀ s, Stage.mix s ∈ rest ↔ Stage.mix s ∈ rest') :
    entSum segs rest p f = entSum segs rest' p f := by
  unfold entSum
  refine sumBelow_congr _ _ _ (fun s _ => ?_)
  simp only [h s]

theorem entSum_add (rest : List Stage) (p : Pub R) (f g : Nat → R) :
    entSum segs rest p (fun s => add (f s) (g s)) = add (entSum segs rest p f) (entSum segs rest p g) := by
  unfold entSum
  rw [← sumBelow_add]
  refine sumBelow_congr _ _ _ (fun s _ => ?_)
  by_cases hm : Stage.mix s ∈ rest
  · simp only [hm, ite_true]; rw [add_zero]
  · simp only [hm, ite_false]; field_alg

theorem entSum_quad (rest : List Stage) (p : Pub R) (a b c : Nat → R) (r : R) :
    entSum segs rest p (fun s => add (a s) (mul r (add (b s) (mul r (c s))))) =
      add (entSum segs rest p a) (mul r (add (entSum segs rest p b) (mul r (entSum segs rest p c)))) := by
  unfold entSum
  rw [← sumBelow_mul, ← sumBelow_add, ← sumBelow_mul, ← sumBelow_add]
  refine sumBelow_congr _ _ _ (fun s _ => ?_)
  by_cases hm : Stage.mix s ∈ rest
  · simp only [hm, ite_true]; field_alg
  · simp only [hm, ite_false]; field_alg

theorem roundPoly_eval (L : List Stage) (p : Pub R) (x : R) :
    (roundPoly segs n L p).eval x =
      entSum segs L p (fun s => (seg segs s).psum (rounds L) (p.beta s) (segPoint segs n p s ++ [x])) := by
  have h : (roundPoly segs n L p).eval x =
      add (entSum segs L p fun s => (seg segs s).c0 (rounds L) (p.beta s) (segPoint segs n p s))
        (mul x (add (entSum segs L p fun s => (seg segs s).c1 (rounds L) (p.beta s) (segPoint segs n p s))
          (mul x (entSum segs L p fun s => (seg segs s).c2 (rounds L) (p.beta s) (segPoint segs n p s))))) := by
    show UniPoly.evalCoeffs [_, _, _] x = _
    simp only [UniPoly.evalCoeffs]
    field_alg
  rw [h, ← entSum_quad]
  refine entSum_congr segs L p _ _ (fun s _ _ => ?_)
  rw [Seg.psum_snoc]

theorem roundPoly_length (L : List Stage) (p : Pub R) : (roundPoly segs n L p).coeffs.length ≤ 2 + 1 :=
  Nat.le_refl _

/-! ### A coefficient challenge -/

theorem segOk_coef (s t : Nat) (L : List Stage) (p : Pub R) (r : R) (hts : t ≠ s) :
    SegOk segs L (pubStep p (.coef s) r) t ↔ SegOk segs (.coef s :: L) p t := by
  have hb : (pubStep p (.coef s) r).beta t = p.beta t := by
    show (if t = s then r else p.beta t) = p.beta t
    simp [hts]
  unfold SegOk
  rw [hb]
  simp [List.mem_cons, hts]

theorem trueVal_coef (s : Nat) (L : List Stage) (p : Pub R) (r : R) (hmL : Stage.mix s ∈ L) :
    trueVal segs n L (pubStep p (.coef s) r) = trueVal segs n (.coef s :: L) p := by
  unfold trueVal
  rw [entSum_rest segs (.coef s :: L) L p _ (fun t => by simp)]
  show entSum segs L p _ = entSum segs L p _
  refine entSum_congr segs L p _ _ (fun t _ ht => ?_)
  have hts : t ≠ s := fun h => ht (h ▸ hmL)
  show (seg segs t).psum (rounds L) (if t = s then r else p.beta t) (segPoint segs n p t) = _
  simp only [hts, ite_false]
  rfl

theorem flip_coef (S : List R) (hS : S.Nodup) (P : List R → UniPoly R) (s : Nat) (L : List Stage)
    (st : Pub R × Option R) (hh : HeadOk segs (.coef s) L)
    (hdead : ¬ Live segs n (.coef s :: L) st) :
    (S.filter fun r => liveB segs n L (step segs P st (.coef s) r)).length
      ≤ stageDeg segs (.coef s) := by
  obtain ⟨hsE, hcL, hmL⟩ := hh
  have hclaim : ∀ r, claimStep segs P st.1 (.coef s) r st.2 = st.2 := by
    intro r; cases st.2 <;> rfl
  have hlive : ∀ r, Live segs n L (step segs P st (.coef s) r) →
      ¬ (seg segs s).Holds ∧ (seg segs s).target r = (seg segs s).truth r := by
    intro r ⟨hc, hok⟩
    have hc' : st.2 = some (trueVal segs n (.coef s :: L) st.1) := by
      have := hc
      simp only [step, hclaim] at this
      rw [this, trueVal_coef segs n s L st.1 r hmL]
    have hself := (hok s hsE hmL).2 hcL
    refine ⟨fun hH => hdead ⟨hc', fun t ht => ?_⟩, ?_⟩
    · by_cases hts : t = s
      · subst hts
        intro _
        exact ⟨fun _ => hH, fun h => absurd List.mem_cons_self h⟩
      · exact (segOk_coef segs s t L st.1 r hts).mp (hok t ht)
    · simpa [step, pubStep, upd] using hself
  by_cases hH : (seg segs s).Holds
  · have : S.filter (fun r => liveB segs n L (step segs P st (.coef s) r)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r _ h => (hlive r ((liveB_iff segs n _ _).mp h)).1 hH)
    rw [this]; exact Nat.zero_le _
  · have hne : ((seg segs s).claims.map fun c => c.2) ≠
        ((seg segs s).claims.map fun c => (seg segs s).value c.1) := by
      intro heq
      exact hH (fun c hc => (List.map_inj_left.mp heq c hc).symm)
    have h1 := batch_bad_challenges_le _ _ (by simp) hne S hS
    rw [List.length_map] at h1
    refine Nat.le_trans (length_filter_mono S _ _ (fun r _ h => ?_)) h1
    have ht := (hlive r ((liveB_iff segs n _ _).mp h)).2
    apply decide_eq_true
    rw [← Seg.truth_eq]
    exact ht.symm

/-! ### A mix -/

theorem segOk_mix (s t : Nat) (L : List Stage) (p : Pub R) (r : R) (hts : t ≠ s) :
    SegOk segs L (pubStep p (.mix s) r) t ↔ SegOk segs (.mix s :: L) p t := by
  have hb : (pubStep p (.mix s) r).beta = p.beta := rfl
  unfold SegOk
  rw [hb]
  simp [List.mem_cons, hts]

theorem trueVal_mix (s : Nat) (L : List Stage) (p : Pub R) (r : R) (hh : HeadOk segs (.mix s) L)
    (hinv : Inv segs n (.mix s :: L) p) :
    trueVal segs n L (pubStep p (.mix s) r) =
      add (trueVal segs n (.mix s :: L) p) (mul r ((seg segs s).truth (p.beta s))) := by
  obtain ⟨hsE, _, hmL, hrv⟩ := hh
  have hpt : segPoint segs n p s = [] := by
    apply List.drop_eq_nil_of_le
    have := hinv.1
    have hr : rounds (Stage.mix s :: L) = rounds L := rfl
    omega
  unfold trueVal entSum
  refine (sumBelow_single
    (fun t => if Stage.mix t ∈ Stage.mix s :: L then zero else
      mul (p.mix t) ((seg segs t).psum (rounds (Stage.mix s :: L)) (p.beta t) (segPoint segs n p t)))
    (fun t => if Stage.mix t ∈ L then zero else
      mul ((pubStep p (.mix s) r).mix t) ((seg segs t).psum (rounds L) ((pubStep p (.mix s) r).beta t)
        (segPoint segs n (pubStep p (.mix s) r) t)))
    s segs.length hsE (fun t _ hts => ?_) (ite_eq_left List.mem_cons_self)).trans ?_
  · show (if Stage.mix t ∈ L then zero else
        mul (if t = s then r else p.mix t) ((seg segs t).psum (rounds L) (p.beta t) (segPoint segs n p t))) =
      (if Stage.mix t ∈ Stage.mix s :: L then zero else
        mul (p.mix t) ((seg segs t).psum (rounds L) (p.beta t) (segPoint segs n p t)))
    simp [List.mem_cons, hts]
  · show add _ (if Stage.mix s ∈ L then zero else
        mul (if s = s then r else p.mix s) ((seg segs s).psum (rounds L) (p.beta s) (segPoint segs n p s))) = _
    simp only [hmL, ite_false, ite_true, hpt, hrv, Seg.psum_vars]

theorem flip_mix (S : List R) (hS : S.Nodup) (P : List R → UniPoly R) (s : Nat) (L : List Stage)
    (st : Pub R × Option R) (hh : HeadOk segs (.mix s) L) (hinv : Inv segs n (.mix s :: L) st.1)
    (hdead : ¬ Live segs n (.mix s :: L) st) :
    (S.filter fun r => liveB segs n L (step segs P st (.mix s) r)).length ≤ stageDeg segs (.mix s) := by
  have hh' := hh
  obtain ⟨hsE, hcL, hmL, _⟩ := hh'
  have hnil : ∀ (q : R → Bool), (∀ r, q r = false) → (S.filter q).length ≤ stageDeg segs (.mix s) := by
    intro q hq
    rw [List.filter_eq_nil_iff.mpr (fun r _ h => by rw [hq r] at h; exact absurd h (by decide))]
    exact Nat.zero_le _
  cases hc : st.2 with
  | none =>
    apply hnil; intro r
    apply liveB_false
    intro hl
    have := hl.1
    simp [step, claimStep, hc] at this
  | some c =>
    by_cases hoth : ∀ t, t < segs.length → t ≠ s → SegOk segs (.mix s :: L) st.1 t
    · let T := trueVal segs n (.mix s :: L) st.1
      let tg := (seg segs s).target (st.1.beta s)
      let tr := (seg segs s).truth (st.1.beta s)
      have hne : c ≠ T ∨ tg ≠ tr := by
        by_cases h1 : c = T
        · by_cases h2 : tg = tr
          · exfalso
            refine hdead ⟨by rw [hc, h1], fun t ht => ?_⟩
            by_cases hts : t = s
            · subst hts
              intro _
              exact ⟨fun h => absurd (by simpa using h) hcL, fun _ => h2⟩
            · exact hoth t ht hts
          · exact Or.inr h2
        · exact Or.inl h1
      let q : UniPoly R := ⟨[sub c T, sub tg tr]⟩
      have hnz : ∃ x ∈ q.coeffs, x ≠ zero := by
        rcases hne with h | h
        · exact ⟨sub c T, by simp [q], fun h' => h ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h')⟩
        · exact ⟨sub tg tr, by simp [q], fun h' => h ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h')⟩
      refine Nat.le_trans (length_filter_mono S _ (fun r => decide (q.eval r = zero)) (fun r _ h => ?_))
        (schwartzZippel_roots_le_deg 1 q S hS (by simp [q]) hnz)
      have hl := ((liveB_iff segs n _ _).mp h).1
      simp only [step, hc, claimStep] at hl
      rw [trueVal_mix segs n s L st.1 r hh hinv] at hl
      have heq := Option.some.inj hl
      apply decide_eq_true
      have hq : q.eval r = sub (add c (mul r tg)) (add T (mul r tr)) := by
        show UniPoly.evalCoeffs [sub c T, sub tg tr] r = _
        simp only [UniPoly.evalCoeffs]
        field_alg
      rw [hq]
      exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr heq
    · apply hnil; intro r
      apply liveB_false
      intro hl
      apply hoth
      intro t ht hts
      exact (segOk_mix segs s t L st.1 r hts).mp (hl.2 t ht)

/-! ### A round -/

theorem segOk_round (t : Nat) (L : List Stage) (p : Pub R) (r : R) :
    SegOk segs L (pubStep p .round r) t ↔ SegOk segs (.round :: L) p t := by
  have hb : (pubStep p .round r).beta = p.beta := rfl
  unfold SegOk
  rw [hb]
  simp [List.mem_cons]

theorem trueVal_round_after (L : List Stage) (p : Pub R) (r : R) (hinv : Inv segs n (.round :: L) p) :
    trueVal segs n L (pubStep p .round r) = (roundPoly segs n L p).eval r := by
  rw [roundPoly_eval]
  unfold trueVal
  show entSum segs L p _ = _
  refine entSum_congr segs L p _ _ (fun s hs hm => ?_)
  have hm' : Stage.mix s ∉ Stage.round :: L := by simp [List.mem_cons, hm]
  have h1 := hinv.1
  have h2 := hinv.2 s hs hm'
  have hr : rounds (Stage.round :: L) = rounds L + 1 := rfl
  show (seg segs s).psum (rounds L) (p.beta s) ((p.point ++ [r]).drop (n - (seg segs s).vars)) = _
  rw [List.drop_append_of_le_length (by omega)]
  rfl

theorem trueVal_round_before (L : List Stage) (p : Pub R) :
    trueVal segs n (.round :: L) p =
      add ((roundPoly segs n L p).eval zero) ((roundPoly segs n L p).eval one) := by
  rw [roundPoly_eval, roundPoly_eval, ← entSum_add]
  unfold trueVal
  rw [entSum_rest segs (.round :: L) L p _ (fun t => by simp)]
  refine entSum_congr segs L p _ _ (fun s _ _ => ?_)
  exact Seg.psum_succ _ _ _ _

theorem flip_round (S : List R) (hS : S.Nodup) (P : List R → UniPoly R) (L : List Stage)
    (st : Pub R × Option R) (hinv : Inv segs n (.round :: L) st.1)
    (hdead : ¬ Live segs n (.round :: L) st) :
    (S.filter fun r => liveB segs n L (step segs P st .round r)).length ≤ stageDeg segs .round := by
  have hnil : ∀ (q : R → Bool), (∀ r, q r = false) → (S.filter q).length ≤ stageDeg segs .round := by
    intro q hq
    rw [List.filter_eq_nil_iff.mpr (fun r _ h => by rw [hq r] at h; exact absurd h (by decide))]
    exact Nat.zero_le _
  cases hc : st.2 with
  | none =>
    apply hnil; intro r
    apply liveB_false
    intro hl
    have := hl.1
    simp [step, claimStep, hc] at this
  | some c =>
    by_cases hall : ∀ t, t < segs.length → SegOk segs (.round :: L) st.1 t
    · have hcT : c ≠ trueVal segs n (.round :: L) st.1 := fun h => hdead ⟨by rw [hc, h], hall⟩
      by_cases hchk : (P st.1.coins).coeffs.length ≤ 3 ∧
          add ((P st.1.coins).eval zero) ((P st.1.coins).eval one) = c
      · have hround := sumcheck_round_agree_le 2 (P st.1.coins) (roundPoly segs n L st.1) c S hS
          hchk.1 (roundPoly_length segs n L st.1) hchk.2
          (by rw [← trueVal_round_before]; exact fun h => hcT h.symm)
        refine Nat.le_trans (length_filter_mono S _ _ (fun r _ h => ?_)) hround
        have hl := ((liveB_iff segs n _ _).mp h).1
        simp only [step, hc, claimStep, hchk, and_self, ite_true] at hl
        rw [trueVal_round_after segs n L st.1 r hinv] at hl
        exact decide_eq_true (Option.some.inj hl)
      · apply hnil; intro r
        apply liveB_false
        intro hl
        have := hl.1
        simp only [step, hc, claimStep, hchk, ite_false] at this
        exact absurd this (by simp)
    · apply hnil; intro r
      apply liveB_false
      intro hl
      exact hall (fun t ht => (segOk_round segs t L st.1 r).mp (hl.2 t ht))

/-! ### The invariant and runs -/

theorem inv_step (g : Stage) (L : List Stage) (p : Pub R) (r : R) (hh : HeadOk segs g L)
    (hinv : Inv segs n (g :: L) p) : Inv segs n L (pubStep p g r) := by
  obtain ⟨h1, h2⟩ := hinv
  cases g with
  | coef s =>
    refine ⟨h1, fun t ht hm => h2 t ht (by simp [List.mem_cons, hm])⟩
  | mix s =>
    obtain ⟨_, _, _, hrv⟩ := hh
    refine ⟨h1, fun t ht hm => ?_⟩
    by_cases hts : t = s
    · subst hts; exact Nat.le_of_eq hrv
    · exact h2 t ht (by simp [List.mem_cons, hm, hts])
  | round =>
    have hr : rounds (Stage.round :: L) = rounds L + 1 := rfl
    refine ⟨?_, fun t ht hm => ?_⟩
    · show (p.point ++ [r]).length + rounds L = n
      rw [List.length_append]; simp only [List.length_singleton]; omega
    · have := h2 t ht (by simp [List.mem_cons, hm]); omega

end Steps

section Runs

variable [CommRingOps R] [DecidableEq R] (segs : List (Seg R)) (n : Nat) (P : List R → UniPoly R)

theorem run_fst : ∀ (gs : List Stage) (st : Pub R × Option R) (rs : List R),
    (run segs P gs st rs).1 = pubRun gs st.1 rs
  | [], _, [] => rfl
  | [], _, _ :: _ => rfl
  | _ :: _, _, [] => rfl
  | g :: gs, st, r :: rs => run_fst gs (step segs P st g r) rs

theorem run_snoc : ∀ (gs : List Stage) (st : Pub R × Option R) (pref : List R) (r : R)
    (h : pref.length < gs.length),
    run segs P gs st (pref ++ [r]) = step segs P (run segs P gs st pref) (gs[pref.length]'h) r
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | g :: gs, st, [], r, _ => by cases gs <;> rfl
  | g :: gs, st, a :: pref, r, h =>
    run_snoc gs (step segs P st g a) pref r (by simp at h; omega)

theorem pubRun_coins : ∀ (gs : List Stage) (p : Pub R) (pref : List R), pref.length ≤ gs.length →
    (pubRun gs p pref).coins = p.coins ++ pref
  | _, p, [], _ => by simp [pubRun]
  | [], _, _ :: _, h => absurd h (by simp)
  | g :: gs, p, a :: pref, h => by
    show (pubRun gs (pubStep p g a) pref).coins = _
    rw [pubRun_coins gs _ pref (by simp at h; omega)]
    cases g <;> simp [pubStep]

theorem WF_drop : ∀ (k : Nat) (gs : List Stage), WF segs gs → WF segs (gs.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, _ :: gs, h => WF_drop k gs h.2

end Runs

theorem inv_run [LawfulIntegralDomain R] [DecidableEq R] (segs : List (Seg R)) (n : Nat) :
    ∀ (gs : List Stage) (p : Pub R) (pref : List R), WF segs gs → Inv segs n gs p →
      Inv segs n (gs.drop pref.length) (pubRun gs p pref)
  | gs, _, [], _, h => by cases gs <;> exact h
  | [], _, _ :: _, _, h => h
  | g :: gs, p, r :: pref, hw, h =>
    inv_run segs n gs (pubStep p g r) pref hw.2 (inv_step segs n g gs p r hw.1 h)



/-! ## The schedule of `shared::verify` -/

section ScheduleFacts

variable [CommRingOps R] (segs : List (Seg R))

theorem rounds_append : ∀ (A B : List Stage), rounds (A ++ B) = rounds A + rounds B
  | [], B => by simp [rounds]
  | .round :: A, B => by
    show rounds (A ++ B) + 1 = rounds A + 1 + rounds B
    rw [rounds_append A B]; omega
  | .coef _ :: A, B => rounds_append A B
  | .mix _ :: A, B => rounds_append A B

theorem rounds_map_mix : ∀ (M : List Nat), rounds (M.map Stage.mix) = 0
  | [] => rfl
  | _ :: M => rounds_map_mix M

theorem rounds_map_coef : ∀ (M : List Nat), rounds (M.map Stage.coef) = 0
  | [] => rfl
  | _ :: M => rounds_map_coef M

theorem rounds_body : ∀ j, rounds (body segs j) = j
  | 0 => rounds_map_mix _
  | j + 1 => by
    show rounds (mixesAt segs (j + 1) ++ Stage.round :: body segs j) = j + 1
    rw [rounds_append, mixesAt, rounds_map_mix]
    show 0 + (rounds (body segs j) + 1) = j + 1
    rw [rounds_body j]; omega

theorem mem_mixesAt (s j : Nat) :
    Stage.mix s ∈ mixesAt segs j ↔ s < segs.length ∧ (seg segs s).vars = j := by
  simp [mixesAt]

theorem coef_not_mem_mixesAt (s j : Nat) : Stage.coef s ∉ mixesAt segs j := by
  simp [mixesAt]

theorem mem_body_mix (s : Nat) : ∀ j,
    Stage.mix s ∈ body segs j ↔ s < segs.length ∧ (seg segs s).vars ≤ j
  | 0 => by
    show Stage.mix s ∈ mixesAt segs 0 ↔ _
    rw [mem_mixesAt]; omega
  | j + 1 => by
    show Stage.mix s ∈ mixesAt segs (j + 1) ++ Stage.round :: body segs j ↔ _
    rw [List.mem_append, List.mem_cons, mem_mixesAt, mem_body_mix s j]
    constructor
    · rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact absurd h (by simp)
      · exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h : (seg segs s).vars = j + 1
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inr ⟨h1, by omega⟩)

theorem coef_not_mem_body (s : Nat) : ∀ j, Stage.coef s ∉ body segs j
  | 0 => coef_not_mem_mixesAt segs s 0
  | j + 1 => by
    show Stage.coef s ∉ mixesAt segs (j + 1) ++ Stage.round :: body segs j
    rw [List.mem_append, List.mem_cons]
    rintro (h | h | h)
    · exact coef_not_mem_mixesAt segs s _ h
    · exact absurd h (by simp)
    · exact coef_not_mem_body s j h

theorem WF_mix_append (B : List Stage) (hB : WF segs B) : ∀ (M : List Nat), M.Nodup →
    (∀ s ∈ M, s < segs.length ∧ Stage.mix s ∉ B ∧ Stage.coef s ∉ B ∧ rounds B = (seg segs s).vars) →
    WF segs (M.map Stage.mix ++ B)
  | [], _, _ => hB
  | a :: M, hM, h => by
    have hM' := List.nodup_cons.mp hM
    have ha := h a List.mem_cons_self
    refine ⟨⟨ha.1, ?_, ?_, ?_⟩, WF_mix_append B hB M hM'.2 (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩
    · simp [List.mem_append, ha.2.2.1]
    · simp [List.mem_append, hM'.1, ha.2.1]
    · show rounds (M.map Stage.mix ++ B) = _
      rw [rounds_append, rounds_map_mix, Nat.zero_add]; exact ha.2.2.2

theorem WF_coef_append (B : List Stage) (hB : WF segs B) : ∀ (M : List Nat), M.Nodup →
    (∀ s ∈ M, s < segs.length ∧ Stage.coef s ∉ B ∧ Stage.mix s ∈ B) →
    WF segs (M.map Stage.coef ++ B)
  | [], _, _ => hB
  | a :: M, hM, h => by
    have hM' := List.nodup_cons.mp hM
    have ha := h a List.mem_cons_self
    refine ⟨⟨ha.1, ?_, ?_⟩, WF_coef_append B hB M hM'.2 (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩
    · simp [List.mem_append, hM'.1, ha.2.1]
    · exact List.mem_append_right _ ha.2.2

theorem WF_body : ∀ j, WF segs (body segs j)
  | 0 => by
    have h := WF_mix_append segs [] trivial
      ((List.range segs.length).filter fun s => (seg segs s).vars == 0) (List.nodup_range.filter _)
      (fun s hs => by
        simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hs
        exact ⟨hs.1, by simp, by simp, by rw [hs.2]; rfl⟩)
    rw [List.append_nil] at h
    exact h
  | j + 1 => WF_mix_append segs (Stage.round :: body segs j) ⟨trivial, WF_body j⟩
      ((List.range segs.length).filter fun s => (seg segs s).vars == j + 1) (List.nodup_range.filter _)
      (fun s hs => by
        simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hs
        refine ⟨hs.1, fun h => ?_, fun h => ?_, ?_⟩
        · rw [List.mem_cons] at h
          rcases h with h | h
          · exact absurd h (by simp)
          · have := ((mem_body_mix segs s j).mp h).2; omega
        · rw [List.mem_cons] at h
          rcases h with h | h
          · exact absurd h (by simp)
          · exact coef_not_mem_body segs s j h
        · show rounds (body segs j) + 1 = _
          rw [rounds_body, hs.2])

theorem seg_mem (s : Nat) (h : s < segs.length) : seg segs s ∈ segs := by
  unfold seg
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem WF_schedule (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n) : WF segs (schedule segs n) :=
  WF_coef_append segs (body segs n) (WF_body segs n) (List.range segs.length) List.nodup_range
    (fun s hs => by
      have hs' := List.mem_range.mp hs
      exact ⟨hs', coef_not_mem_body segs s n,
        (mem_body_mix segs s n).mpr ⟨hs', hvars _ (seg_mem segs s hs')⟩⟩)

theorem rounds_schedule (n : Nat) : rounds (schedule segs n) = n := by
  rw [schedule, rounds_append, rounds_map_coef, rounds_body, Nat.zero_add]

theorem filter_le_succ (f : Nat → Nat) (j : Nat) : ∀ (L : List Nat),
    (L.filter fun s => decide (f s ≤ j + 1)).length =
      (L.filter fun s => decide (f s ≤ j)).length + (L.filter fun s => f s == j + 1).length
  | [] => rfl
  | a :: L => by
    have ih := filter_le_succ f j L
    by_cases h1 : f a ≤ j
    · have h2 : f a ≤ j + 1 := by omega
      have h3 : ¬ f a = j + 1 := by omega
      simp [h1, h2, h3, ih]; omega
    · by_cases h3 : f a = j + 1
      · simp [h3, ih]; omega
      · have h2 : ¬ f a ≤ j + 1 := by omega
        simp [h1, h2, h3, ih]

theorem filter_le_zero (f : Nat → Nat) (L : List Nat) :
    (L.filter fun s => decide (f s ≤ 0)).length = (L.filter fun s => f s == 0).length := by
  rw [List.filter_congr (fun s _ => show decide (f s ≤ 0) = (f s == 0) by cases f s <;> rfl)]

theorem deg_map_mix (M : List Nat) : ((M.map Stage.mix).map (stageDeg segs)).sum = M.length := by
  induction M with
  | nil => rfl
  | cons a M ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, stageDeg]; omega

theorem body_count : ∀ j, (body segs j).length =
      ((List.range segs.length).filter fun s => decide ((seg segs s).vars ≤ j)).length + j ∧
    ((body segs j).map (stageDeg segs)).sum =
      ((List.range segs.length).filter fun s => decide ((seg segs s).vars ≤ j)).length + 2 * j
  | 0 => by
    refine ⟨?_, ?_⟩
    · show (mixesAt segs 0).length = _
      rw [mixesAt, List.length_map, filter_le_zero]; omega
    · show ((mixesAt segs 0).map (stageDeg segs)).sum = _
      rw [mixesAt, deg_map_mix, filter_le_zero]; omega
  | j + 1 => by
    obtain ⟨h1, h2⟩ := body_count j
    refine ⟨?_, ?_⟩
    · show (mixesAt segs (j + 1) ++ Stage.round :: body segs j).length = _
      rw [List.length_append, List.length_cons, h1, mixesAt, List.length_map,
        filter_le_succ (fun s => (seg segs s).vars)]
      omega
    · show ((mixesAt segs (j + 1) ++ Stage.round :: body segs j).map (stageDeg segs)).sum = _
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, h2, mixesAt, deg_map_mix,
        filter_le_succ (fun s => (seg segs s).vars)]
      simp only [stageDeg]
      omega

theorem filter_all (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n) :
    ((List.range segs.length).filter fun s => decide ((seg segs s).vars ≤ n)).length = segs.length := by
  rw [List.filter_eq_self.mpr (fun s hs => decide_eq_true
    (hvars _ (seg_mem segs s (List.mem_range.mp hs)))), List.length_range]

theorem range_map_seg {β : Type} (f : Seg R → β) :
    (List.range segs.length).map (fun s => f (seg segs s)) = segs.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, seg]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl

theorem schedule_length (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n) :
    (schedule segs n).length = 2 * segs.length + n := by
  rw [schedule, List.length_append, List.length_map, List.length_range, (body_count segs n).1,
    filter_all segs n hvars]
  omega

theorem schedule_deg (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n) :
    ((schedule segs n).map (stageDeg segs)).sum =
      (segs.map fun g => g.claims.length - 1).sum + segs.length + 2 * n := by
  rw [schedule, List.map_append, List.sum_append, (body_count segs n).2, filter_all segs n hvars,
    List.map_map]
  have : (List.map (stageDeg segs ∘ Stage.coef) (List.range segs.length)) =
      (List.range segs.length).map (fun s => (fun g : Seg R => g.claims.length - 1) (seg segs s)) := rfl
  rw [this, range_map_seg segs (fun g : Seg R => g.claims.length - 1)]
  omega

end ScheduleFacts

theorem getD_cons_drop (gs : List Stage) (k : Nat) (h : k < gs.length) :
    gs.drop k = gs.getD k .round :: gs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem run_nil [CommRingOps R] [DecidableEq R] (segs : List (Seg R)) (P : List R → UniPoly R)
    (gs : List Stage) (st : Pub R × Option R) : run segs P gs st [] = st := by
  cases gs <;> rfl

theorem run_snoc' [CommRingOps R] [DecidableEq R] (segs : List (Seg R)) (P : List R → UniPoly R)
    (gs : List Stage) (st : Pub R × Option R) (pref : List R) (r : R) (h : pref.length < gs.length) :
    run segs P gs st (pref ++ [r]) = step segs P (run segs P gs st pref) (gs.getD pref.length .round) r := by
  rw [run_snoc segs P gs st pref r h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ## Soundness and completeness -/

section Main

variable [LawfulIntegralDomain R] [DecidableEq R]

theorem sumBelow_zero : ∀ E, sumBelow (fun _ => (zero : R)) E = zero
  | 0 => rfl
  | E + 1 => by
    show add (sumBelow _ E) zero = zero
    rw [sumBelow_zero E, add_zero]

theorem inv_init (segs : List (Seg R)) (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n) :
    Inv segs n (schedule segs n) Pub.init := by
  refine ⟨?_, fun s hs hm => absurd ?_ hm⟩
  · show ([] : List R).length + rounds (schedule segs n) = n
    rw [rounds_schedule, List.length_nil, Nat.zero_add]
  · exact List.mem_append_right _ ((mem_body_mix segs s n).mpr ⟨hs, hvars _ (seg_mem segs s hs)⟩)

/-- At the start every segment is ahead, the claim is zero, and the state is live exactly when
every claim holds. -/
theorem live_init_iff (segs : List (Seg R)) (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n) :
    Live segs n (schedule segs n) (Pub.init, some zero) ↔ ∀ g ∈ segs, g.Holds := by
  have hmix : ∀ s, s < segs.length → Stage.mix s ∈ schedule segs n := fun s hs =>
    List.mem_append_right _ ((mem_body_mix segs s n).mpr ⟨hs, hvars _ (seg_mem segs s hs)⟩)
  have hcoef : ∀ s, s < segs.length → Stage.coef s ∈ schedule segs n := fun s hs =>
    List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
  have htv : trueVal segs n (schedule segs n) Pub.init = zero := by
    unfold trueVal entSum
    rw [sumBelow_congr _ (fun _ => zero) _ (fun s hs => ite_eq_left (hmix s hs)), sumBelow_zero]
  constructor
  · rintro ⟨_, hok⟩ g hg
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hg
    have := ((hok s hs) (hmix s hs)).1 (hcoef s hs)
    simpa [seg, List.getElem?_eq_getElem hs] using this
  · intro h
    refine ⟨?_, fun s hs _ => ⟨fun _ => h _ (seg_mem segs s hs), fun hc => absurd (hcoef s hs) hc⟩⟩
    show (some zero : Option R) = some (trueVal segs n (schedule segs n) Pub.init)
    rw [htv]

/-- After the last stage the true value is the final check's sum at the true terminal values. -/
theorem trueVal_nil (segs : List (Seg R)) (n : Nat) (p : Pub R) (v : Nat → R)
    (hv : ∀ s, s < segs.length → v s = mle (segPoint segs n p s) (seg segs s).table) :
    trueVal segs n [] p = finalSum segs n p v := by
  unfold trueVal entSum finalSum
  refine sumBelow_congr _ _ _ (fun s hs => ?_)
  simp only [List.not_mem_nil, ↓reduceIte]
  show mul (p.mix s) ((seg segs s).psum 0 (p.beta s) (segPoint segs n p s)) = _
  rw [Seg.psum_zero, Seg.mle_wt, hv s hs]
  field_alg

/-- The state function on coin prefixes. -/
noncomputable def liveAt (segs : List (Seg R)) (n : Nat) (P : List R → UniPoly R) (pref : List R) : Bool :=
  liveB segs n ((schedule segs n).drop pref.length) (run segs P (schedule segs n) (Pub.init, some zero) pref)

theorem flip_at (segs : List (Seg R)) (n : Nat) (P : List R → UniPoly R) (S : List R) (hS : S.Nodup)
    (hvars : ∀ g ∈ segs, g.vars ≤ n) (pref : List R) (hlen : pref.length < (schedule segs n).length)
    (hdead : liveAt segs n P pref = false) :
    (S.filter fun r => liveAt segs n P (pref ++ [r])).length
      ≤ ((schedule segs n).map (stageDeg segs)).getD pref.length 0 := by
  have hdrop := getD_cons_drop (schedule segs n) pref.length hlen
  have hdeg : ((schedule segs n).map (stageDeg segs)).getD pref.length 0 =
      stageDeg segs ((schedule segs n).getD pref.length .round) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen]
    rfl
  have hwf := WF_drop segs pref.length _ (WF_schedule segs n hvars)
  have hinv := inv_run segs n _ _ pref (WF_schedule segs n hvars) (inv_init segs n hvars)
  rw [← run_fst segs P _ (Pub.init, some zero)] at hinv
  have hdead' : ¬ Live segs n ((schedule segs n).drop pref.length)
      (run segs P (schedule segs n) (Pub.init, some zero) pref) := by
    intro h
    unfold liveAt at hdead
    rw [(liveB_iff segs n _ _).mpr h] at hdead
    exact absurd hdead (by decide)
  have hstep : ∀ r, liveAt segs n P (pref ++ [r]) =
      liveB segs n ((schedule segs n).drop (pref.length + 1))
        (step segs P (run segs P (schedule segs n) (Pub.init, some zero) pref)
          ((schedule segs n).getD pref.length .round) r) := by
    intro r
    unfold liveAt
    rw [List.length_append, List.length_singleton, run_snoc' segs P _ _ pref r hlen]
  simp only [hstep]
  rw [hdeg]
  rw [hdrop] at hwf hinv hdead'
  generalize (schedule segs n).getD pref.length .round = g at hwf hinv hdead' ⊢
  cases g with
  | coef s => exact flip_coef segs n S hS P s _ _ hwf.1 hdead'
  | mix s => exact flip_mix segs n S hS P s _ _ hwf.1 hinv hdead'
  | round => exact flip_round segs n S hS P _ _ hinv hdead'

theorem accept_live (segs : List (Seg R)) (n : Nat) (P : List R → UniPoly R) (e : List R → Nat → R)
    (rs : List R) (hlen : rs.length = (schedule segs n).length)
    (hacc : (accepts segs n P e rs && reducedTrue segs n e rs) = true) : liveAt segs n P rs = true := by
  rw [Bool.and_eq_true] at hacc
  obtain ⟨ha, hr⟩ := hacc
  have hv : ∀ s, s < segs.length → e rs s =
      mle (segPoint segs n (run segs P (schedule segs n) (Pub.init, some zero) rs).1 s) (seg segs s).table := by
    intro s hs
    rw [run_fst]
    exact of_decide_eq_true (List.all_eq_true.mp hr s (List.mem_range.mpr hs))
  unfold liveAt
  rw [hlen, List.drop_length, liveB_iff]
  unfold accepts at ha
  revert ha hv
  generalize run segs P (schedule segs n) (Pub.init, some zero) rs = st
  rcases st with ⟨p, _ | c⟩
  · intro ha; exact absurd ha (by simp)
  · intro ha hv
    refine ⟨?_, fun s _ h => absurd h List.not_mem_nil⟩
    show some c = some (trueVal segs n [] p)
    rw [trueVal_nil segs n p (e rs) hv]
    exact congrArg some (of_decide_eq_true ha)

/-- **Soundness of the shared pointer-link batch.** Segments `segs` (host, pointer, host,
pointer, …) of at most `n` free variables, at least one with a false claim. For any sender
whose round polynomials `P` and terminal values `e` depend on every coin drawn before them, the
coin tuples (one coefficient challenge and one mix per segment, `n` round challenges, in the
order of `shared::verify`) on which the verifier accepts *and* every reduced claim
`m~_s(point_s) = v_s` is true number at most
`(Σ_s (K_s - 1) + E + 2n) · |S|^(2E + n - 1)` of the `|S|^(2E + n)`, `K_s` the claims of
segment `s` and `E` the number of segments. -/
theorem shared_link_batch_sound (S : List R) (hS : S.Nodup) (segs : List (Seg R)) (n : Nat)
    (hvars : ∀ g ∈ segs, g.vars ≤ n) (hfalse : ∃ g ∈ segs, ¬ g.Holds)
    (P : List R → UniPoly R) (e : List R → Nat → R) :
    ((tuples S (2 * segs.length + n)).filter
        (fun rs => accepts segs n P e rs && reducedTrue segs n e rs)).length * S.length
      ≤ ((segs.map fun g => g.claims.length - 1).sum + segs.length + 2 * n)
          * S.length ^ (2 * segs.length + n) := by
  have hN := schedule_length segs n hvars
  have hdead : liveAt segs n P [] = false := by
    unfold liveAt
    apply liveB_false
    intro h
    rw [List.length_nil, List.drop_zero, run_nil] at h
    obtain ⟨g, hg, hbad⟩ := hfalse
    exact hbad ((live_init_iff segs n hvars).mp h g hg)
  have hb := rbr_count S (liveAt segs n P) (fun i => ((schedule segs n).map (stageDeg segs)).getD i 0)
    (schedule segs n).length (fun pref hlen hd => flip_at segs n P S hS hvars pref hlen hd)
    (schedule segs n).length [] (by simp) hdead
  have hsum : degSum (fun i => ((schedule segs n).map (stageDeg segs)).getD i 0) 0 (schedule segs n).length =
      (segs.map fun g => g.claims.length - 1).sum + segs.length + 2 * n := by
    have := degSum_getD ((schedule segs n).map (stageDeg segs))
      (fun i => ((schedule segs n).map (stageDeg segs)).getD i 0) 0 (fun i => by simp)
    rw [List.length_map, schedule_deg segs n hvars] at this
    exact this
  rw [countLive_eq_filter_length, List.length_nil, hsum, hN] at hb
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun rs hrs hacc => ?_))) hb
  rw [List.nil_append]
  exact accept_live segs n P e rs (by rw [mem_tuples_length S _ rs hrs, hN]) hacc

/-! ### Completeness -/

/-- The honest sender's round polynomial: the true one at the state its coins reach. -/
def honestP (segs : List (Seg R)) (n : Nat) (coins : List R) : UniPoly R :=
  roundPoly segs n ((schedule segs n).drop (coins.length + 1)) (pubRun (schedule segs n) Pub.init coins)

/-- The honest terminal values `m~_s(point_s)`. -/
def honestE (segs : List (Seg R)) (n : Nat) (rs : List R) (s : Nat) : R :=
  mle (segPoint segs n (pubRun (schedule segs n) Pub.init rs) s) (seg segs s).table

theorem live_step_honest (segs : List (Seg R)) (n : Nat) (P : List R → UniPoly R) (g : Stage)
    (L : List Stage) (st : Pub R × Option R) (r : R) (hh : HeadOk segs g L)
    (hinv : Inv segs n (g :: L) st.1) (hl : Live segs n (g :: L) st)
    (hP : g = .round → P st.1.coins = roundPoly segs n L st.1) :
    Live segs n L (step segs P st g r) := by
  cases g with
  | coef s =>
    obtain ⟨_, hcL, hmL⟩ := hh
    refine ⟨?_, fun t ht => ?_⟩
    · show claimStep segs P st.1 (.coef s) r st.2 = some (trueVal segs n L (pubStep st.1 (.coef s) r))
      rw [trueVal_coef segs n s L st.1 r hmL, hl.1]
      rfl
    · by_cases hts : t = s
      · subst hts
        intro _
        have hH := ((hl.2 t ht) (List.mem_cons_of_mem _ hmL)).1 List.mem_cons_self
        refine ⟨fun h => absurd h hcL, fun _ => ?_⟩
        show (seg segs t).target (if t = t then r else st.1.beta t) =
          (seg segs t).truth (if t = t then r else st.1.beta t)
        simp only [↓reduceIte]
        rw [Seg.truth_eq]
        show rlc r ((seg segs t).claims.map fun c => c.2) = _
        rw [List.map_congr_left (fun c hc => (hH c hc).symm)]
      · exact (segOk_coef segs s t L st.1 r hts).mpr (hl.2 t ht)
  | mix s =>
    have hh' := hh
    obtain ⟨hsE, hcL, hmL, _⟩ := hh'
    have htt := ((hl.2 s hsE) List.mem_cons_self).2 (by simpa using hcL)
    refine ⟨?_, fun t ht => ?_⟩
    · show claimStep segs P st.1 (.mix s) r st.2 = some (trueVal segs n L (pubStep st.1 (.mix s) r))
      rw [hl.1, trueVal_mix segs n s L st.1 r hh hinv]
      show some (add _ (mul r ((seg segs s).target (st.1.beta s)))) = _
      rw [htt]
    · by_cases hts : t = s
      · subst hts; exact fun h => absurd h hmL
      · exact (segOk_mix segs s t L st.1 r hts).mpr (hl.2 t ht)
  | round =>
    refine ⟨?_, fun t ht => (segOk_round segs t L st.1 r).mpr (hl.2 t ht)⟩
    have hchk : (P st.1.coins).coeffs.length ≤ 3 ∧
        add ((P st.1.coins).eval zero) ((P st.1.coins).eval one) = trueVal segs n (.round :: L) st.1 := by
      rw [hP rfl, trueVal_round_before]
      exact ⟨roundPoly_length segs n L st.1, rfl⟩
    show claimStep segs P st.1 .round r st.2 = some (trueVal segs n L (pubStep st.1 .round r))
    rw [hl.1]
    simp only [claimStep, hchk, and_self, ↓reduceIte]
    rw [hP rfl, trueVal_round_after segs n L st.1 r hinv]

theorem live_prefix_honest (segs : List (Seg R)) (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n)
    (htrue : ∀ g ∈ segs, g.Holds) (rs : List R) (hlen : rs.length = (schedule segs n).length) :
    ∀ k, k ≤ (schedule segs n).length →
      Live segs n ((schedule segs n).drop k)
        (run segs (honestP segs n) (schedule segs n) (Pub.init, some zero) (rs.take k))
  | 0, _ => by
    rw [List.take_zero, run_nil, List.drop_zero]
    exact (live_init_iff segs n hvars).mpr htrue
  | k + 1, hk => by
    have ih := live_prefix_honest segs n hvars htrue rs hlen k (by omega)
    have hlt : k < (schedule segs n).length := by omega
    have hlen' : (rs.take k).length = k := by rw [List.length_take]; omega
    have htake : rs.take (k + 1) = rs.take k ++ [rs[k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htake, run_snoc' segs _ _ _ _ _ (by rw [hlen']; exact hlt), hlen']
    rw [getD_cons_drop _ k hlt] at ih
    have hwf := WF_drop segs k _ (WF_schedule segs n hvars)
    rw [getD_cons_drop _ k hlt] at hwf
    have hinv := inv_run segs n _ _ (rs.take k) (WF_schedule segs n hvars) (inv_init segs n hvars)
    rw [← run_fst segs (honestP segs n) _ (Pub.init, some zero), hlen',
      getD_cons_drop _ k hlt] at hinv
    refine live_step_honest segs n _ _ _ _ _ hwf.1 hinv ih (fun _ => ?_)
    have hc : (run segs (honestP segs n) (schedule segs n) (Pub.init, some zero) (rs.take k)).1.coins =
        rs.take k := by
      rw [run_fst, pubRun_coins _ _ _ (by rw [hlen']; omega)]; rfl
    show honestP segs n _ = _
    rw [hc]
    unfold honestP
    rw [hlen', run_fst]

/-- **Completeness.** When every claim holds, the honest sender is accepted on every coin tuple
and the reduced claims it hands on are true. -/
theorem shared_link_batch_complete (segs : List (Seg R)) (n : Nat) (hvars : ∀ g ∈ segs, g.vars ≤ n)
    (htrue : ∀ g ∈ segs, g.Holds) (rs : List R) (hlen : rs.length = 2 * segs.length + n) :
    accepts segs n (honestP segs n) (honestE segs n) rs = true ∧
      reducedTrue segs n (honestE segs n) rs = true := by
  have hN := schedule_length segs n hvars
  have hl := live_prefix_honest segs n hvars htrue rs (by rw [hN]; exact hlen) _ (Nat.le_refl _)
  rw [List.take_of_length_le (by omega), List.drop_length] at hl
  refine ⟨?_, List.all_eq_true.mpr (fun s _ => decide_eq_true rfl)⟩
  have hv : ∀ s, s < segs.length → honestE segs n rs s =
      mle (segPoint segs n (run segs (honestP segs n) (schedule segs n) (Pub.init, some zero) rs).1 s)
        (seg segs s).table := by
    intro s _
    rw [run_fst]; rfl
  unfold accepts
  revert hl hv
  generalize run segs (honestP segs n) (schedule segs n) (Pub.init, some zero) rs = st
  rcases st with ⟨p, _ | c⟩
  · intro hl; exact absurd hl.1 (by simp)
  · intro hl hv
    have hc : c = trueVal segs n [] p := Option.some.inj hl.1
    exact decide_eq_true (by rw [hc]; exact trueVal_nil segs n p _ hv)

#assert_std_axioms shared_link_batch_sound shared_link_batch_complete

end Main

/-! ## A concrete instance

Over `Int`: segment `0` has one free variable, the table `m = (3, 5)` and the false claim
`m~(0) = 4`; segment `1` has no free variable, the table `7` and the true claim `m = 7`. With
`n = 1` the coins are `β_0, β_1, μ_0, r, μ_1`. -/

section Example

def exAt0 : List Bool → Int := fun x => if x = [false] then 1 else 0

def exTable : List Bool → Int := fun x => if x = [true] then 5 else 3

def exA : Seg Int := ⟨1, exTable, [(exAt0, 4)]⟩

def exB : Seg Int := ⟨0, fun _ => 7, [(fun _ => 1, 7)]⟩

def exSegs : List (Seg Int) := [exA, exB]

def exS : List Int := [0, 1, 2, 3, 4, 5, 6, 7]

theorem example_schedule :
    schedule exSegs 1 = [.coef 0, .coef 1, .mix 0, .round, .mix 1] := by decide

theorem example_false : ¬ exA.Holds ∧ exB.Holds := by
  refine ⟨fun h => absurd (h _ List.mem_cons_self) (by decide), fun c hc => ?_⟩
  simp only [exB, List.mem_singleton] at hc
  subst hc
  decide

/-- **The bound bites**: on the instance at most half of the `8^5` coin tuples accept with true
reduced claims, whatever the sender does. -/
theorem example_bound (P : List Int → UniPoly Int) (e : List Int → Nat → Int) :
    ((tuples exS 5).filter (fun rs => accepts exSegs 1 P e rs && reducedTrue exSegs 1 e rs)).length * 8
      ≤ 4 * 8 ^ 5 :=
  shared_link_batch_sound exS (by decide) exSegs 1 (by decide) ⟨exA, List.mem_cons_self, example_false.1⟩ P e

/-- **The mix coin is where the false claim hides, once.** The sender of the true round
polynomials and true terminal values is accepted, with true reduced claims, when segment `0`'s
mix is `0`, and refused when it is `1`. -/
theorem example_zero_mix :
    (accepts exSegs 1 (honestP exSegs 1) (honestE exSegs 1) [1, 1, 0, 2, 1] &&
        reducedTrue exSegs 1 (honestE exSegs 1) [1, 1, 0, 2, 1]) = true ∧
      accepts exSegs 1 (honestP exSegs 1) (honestE exSegs 1) [1, 1, 1, 2, 1] = false := by
  decide

end Example

#assert_std_axioms example_bound example_zero_mix

end Dsig.Spine.SharedLinkBatch
