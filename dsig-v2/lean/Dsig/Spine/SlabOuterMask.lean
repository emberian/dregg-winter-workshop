-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-! # The outer zero-check's mask, as the on-chain slab receiver checks it

The slab prover (`dsig-v2/crates/dsig-solana-wire/src/prover.rs`) adds `lambda * g` to its outer
zero-check, where

`g(x) = a0 prod_i x_i + sum_k (d_k + c_k x_k^2 + b_k x_k^3) prod_(i != k) x_i`

has uniformly random coefficients. It sends the hypercube sum `H` of `g`, then in each round three
values of the sum of the two round polynomials, and at the end `g(r)`; the receiver
(`crank_outer`, `slab.rs`) starts its claim at `lambda * H` and ends by comparing it with
`e * (va * vb + vc) + lambda * g(r)`.

| here | Rust |
|---|---|
| `deg3Next` | `field.rs` `deg3_next_claim_f` |
| `OuterMask`, `OuterMask.hypercubeSum` | `prover.rs` `OuterMask`, `hypercube_sum` |
| `Run`, `Run.new`, `message`, `bind`, `eval` | `prover.rs` `OuterMaskRun` and its methods |
| `monomials` | `slab.rs` `zk_outer_mask_monomials_with` |
| `foldClaim` | the round loop of `crank_outer` |
| `explain` | `prover.rs` `hvzk_tests::explain_outer` |

Everything is over a commutative ring `F` (a field where something is divided) with two
hypotheses: `(1 : F) + 1 = 0`, and `w * w = w + 1` for the element `w` that is `X_0` in the Rust.
Both are facts about the tower field: addition is XOR, and `X_0^2 = X_0 + 1` is what `mul_x0_u64`
computes and what the comment in `deg3_next_claim_f` uses. `GF4` below satisfies both.

## What is proved

* `deg3Next` reads a cubic's value at `r` off its sum over `{0, 1}` and its values at
  `0, w, w + 1` (`deg3Next_cubic`), and is linear in those four (`deg3Next_add_smul`).
* The mask's rounds are a sum-check of `H` that ends at `g(r)` (`round_first`, `round_next`,
  `round_last`), `H` is the sum of `g` over the hypercube (`cubeSum_evalAt`), and each round's
  polynomial is the sum of `g` over the variables still free (`roundAt_eq_cubeSum`).
* `g(r)` is the committed coefficients weighed by the receiver's monomials (`run_eval`).
* The receiver's folded claim with the mask is the one without it plus `lambda * g(r)`
  (`foldClaim_masked`, `outer_check_complete`).
* For fixed nonzero challenges, `lambda != 0` and any zero-check rounds whatever, each choice of a
  sum `H` and of the values sent in every round comes from exactly one mask
  (`sent_rounds_unique_mask`).

The last statement is the hiding of the rounds. The map from the mask's coefficients to the sum
and the sent round values is a bijection whatever the zero-check's own round values are, so for a
uniformly random mask the sum and the sent round values are uniformly distributed, and have the
same distribution for every witness. The mask's evaluation at the outer point adds nothing beyond
the zero-check's own final value: by `foldClaim_masked`, `lambda * g(r)` is the folded claim of
the sent values minus that final value.

## What is not proved here

* That the committed coefficients are those of the mask in the rounds, and that the evaluation
  sent is theirs: the opening checks it.
* That the values `va, vb, vc` sent after the rounds are hidden: the blind rows do that.
* Anything about the inner mask.
* That the Rust field operations are those of a field, that the prover's coefficients are uniform,
  and how the challenges are derived from the transcript.
-/

namespace Dsig.Spine.SlabOuterMask

open Lean.Grind

set_option autoImplicit false

/-! ## The field element `w` -/

section FieldFacts

variable {F : Type}

/-- `h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1` (`mul_x0_u64`). -/
theorem w_mul_w_add_one [CommRing F] (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) :
    w * (w + 1) = 1 := by grind

/-- `h2`, `hw`: as in `w_mul_w_add_one`. The four points `0, 1, w, w + 1` are distinct. -/
theorem w_points_distinct [Field F] (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) :
    w ≠ 0 ∧ w + 1 ≠ 0 ∧ w ≠ w + 1 := by
  have h01 : (0 : F) ≠ 1 := Field.zero_ne_one
  have h := w_mul_w_add_one h2 hw
  refine ⟨fun h0 => h01 ?_, fun h0 => h01 ?_, fun h0 => h01 ?_⟩
  · rw [h0, Semiring.zero_mul] at h; exact h
  · rw [h0, Semiring.mul_zero] at h; exact h
  · grind

end FieldFacts

section Ring

variable {F : Type} [CommRing F]

/-! ## The receiver's cubic update -/

/-- `deg3_next_claim_f(claim, g0, g2, g3, r)`. -/
def deg3Next (w claim g0 g2 g3 r : F) : F :=
  let p01 := r * r + r
  let a := g0 + claim * r
  let b := g2 + (g2 + g3) * (r + w)
  a + (a + b) * p01

/-- From a cubic's sum over `{0, 1}` and its values at `0, w, w + 1`, its value at `r`.
`h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1`. -/
theorem deg3Next_cubic (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1)
    (e0 e1 e2 e3 r : F) (P : F → F)
    (hP : ∀ X, P X = e0 + e1 * X + e2 * (X * X) + e3 * (X * X * X)) :
    deg3Next w (P 0 + P 1) (P 0) (P w) (P (w + 1)) r = P r := by
  simp only [deg3Next, hP]
  grind

/-- The update is linear in the claim and the three values together. -/
theorem deg3Next_add_smul (w lam c g0 g2 g3 c' g0' g2' g3' r : F) :
    deg3Next w (c + lam * c') (g0 + lam * g0') (g2 + lam * g2') (g3 + lam * g3') r =
      deg3Next w c g0 g2 g3 r + lam * deg3Next w c' g0' g2' g3' r := by
  simp only [deg3Next]
  grind

/-- A round's three values: at `0`, `w` and `w + 1`. -/
abbrev Triple (F : Type) := F × F × F

/-- The sum of two rounds' values, point by point. -/
def addT (s t : Triple F) : Triple F := (s.1 + t.1, s.2.1 + t.2.1, s.2.2 + t.2.2)

/-- The round loop of `crank_outer`: the claim through the rounds' values at the challenges. -/
def foldClaim (w : F) : F → List (Triple F) → List F → F
  | claim, t :: ts, r :: rs => foldClaim w (deg3Next w claim t.1 t.2.1 t.2.2 r) ts rs
  | claim, _, _ => claim

/-! ## The mask and its run through the rounds -/

/-- `OuterMask`: the coefficients `a0, d, c, b`. -/
structure OuterMask (F : Type) where
  a0 : F
  d : List F
  c : List F
  b : List F

/-- A mask of `n` variables (`OuterMask::new` slices the three lists to length `n`). -/
def OuterMask.Vars (m : OuterMask F) (n : Nat) : Prop :=
  m.d.length = n ∧ m.c.length = n ∧ m.b.length = n

/-- `OuterMask::hypercube_sum`. -/
def OuterMask.hypercubeSum (m : OuterMask F) : F :=
  (m.c.zip m.b).foldl (fun acc cb => acc + cb.1 + cb.2) m.a0

/-- The state of `OuterMaskRun`. -/
structure Run (F : Type) where
  k : Nat
  p : F
  acc : F
  later : F

/-- `OuterMaskRun::new`. -/
def Run.new (m : OuterMask F) : Run F :=
  ⟨0, 1, 0, ((m.c.zip m.b).drop 1).foldl (fun acc cb => acc + cb.1 + cb.2) 0⟩

/-- Round `k`'s polynomial of the mask, `M_k(X) = p (d_k + c_k X^2 + b_k X^3) + X L_k` with
`L_k = a0 p + acc + p later`. -/
def roundPoly (m : OuterMask F) (s : Run F) (X : F) : F :=
  s.p * (m.d.getD s.k 0 + m.c.getD s.k 0 * (X * X) + m.b.getD s.k 0 * (X * X * X)) +
    X * (m.a0 * s.p + s.acc + s.p * s.later)

/-- `OuterMaskRun::message`. -/
def message (m : OuterMask F) (lam w : F) (s : Run F) : Triple F :=
  let d := m.d.getD s.k 0
  let c := m.c.getD s.k 0
  let b := m.b.getD s.k 0
  let l := m.a0 * s.p + s.acc + s.p * s.later
  let cx := w * c
  let lx := w * l
  let u := d + b
  (lam * (s.p * d), lam * (s.p * (u + cx + c) + lx), lam * (s.p * (u + cx) + lx + l))

/-- `OuterMaskRun::bind`. -/
def bind (m : OuterMask F) (s : Run F) (r : F) : Run F :=
  let d := m.d.getD s.k 0
  let c := m.c.getD s.k 0
  let b := m.b.getD s.k 0
  let r2 := r * r
  { k := s.k + 1
    p := s.p * r
    acc := r * s.acc + s.p * (d + c * r2 + b * r2 * r)
    later := if s.k + 1 < m.d.length then s.later + (m.c.getD (s.k + 1) 0 + m.b.getD (s.k + 1) 0)
      else s.later }

/-- `OuterMaskRun::eval`. -/
def eval (m : OuterMask F) (s : Run F) : F := m.a0 * s.p + s.acc

/-- The state before round `k`, the challenges being `rs`. -/
def stateAt (m : OuterMask F) (rs : List F) (k : Nat) : Run F :=
  (rs.take k).foldl (bind m) (Run.new m)

/-- `M_k`, the challenges before it being the first `k` of `rs`. -/
def roundAt (m : OuterMask F) (rs : List F) (k : Nat) : F → F := roundPoly m (stateAt m rs k)

/-- The messages of the rounds from a state on, one for each challenge. -/
def messagesFrom (m : OuterMask F) (lam w : F) : Run F → List F → List (Triple F)
  | _, [] => []
  | s, r :: rs => message m lam w s :: messagesFrom m lam w (bind m s r) rs

/-- The mask's messages in all rounds. -/
def messages (m : OuterMask F) (lam w : F) (rs : List F) : List (Triple F) :=
  messagesFrom m lam w (Run.new m) rs

/-- What the prover sends in a round is `lambda M_k` at `0, w, w + 1`.
`h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1`. -/
theorem message_eq (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) (m : OuterMask F) (lam : F)
    (s : Run F) :
    message m lam w s =
      (lam * roundPoly m s 0, lam * roundPoly m s w, lam * roundPoly m s (w + 1)) := by
  simp only [message, roundPoly, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem messagesFrom_length (m : OuterMask F) (lam w : F) (rs : List F) :
    ∀ s, (messagesFrom m lam w s rs).length = rs.length := by
  induction rs with
  | nil => intro s; rfl
  | cons r rs ih => intro s; simp [messagesFrom, ih]

theorem messagesFrom_get (m : OuterMask F) (lam w : F) (rs : List F) :
    ∀ s k, k < rs.length →
      (messagesFrom m lam w s rs)[k]? = some (message m lam w ((rs.take k).foldl (bind m) s)) := by
  induction rs with
  | nil => intro s k h; simp at h
  | cons r rs ih =>
    intro s k h
    cases k with
    | zero => simp [messagesFrom]
    | succ k =>
      simp only [List.length_cons] at h
      simp [messagesFrom, ih (bind m s r) k (by omega)]

/-- The `k`-th message is `lambda M_k` at `0, w, w + 1`.
`h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1`; `hk`: round `k` exists. -/
theorem messages_get (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) (m : OuterMask F)
    (lam : F) (rs : List F) (k : Nat) (hk : k < rs.length) :
    (messages m lam w rs)[k]? = some
      (lam * roundAt m rs k 0, lam * roundAt m rs k w, lam * roundAt m rs k (w + 1)) := by
  rw [messages, messagesFrom_get m lam w rs _ k hk, message_eq h2 hw]
  rfl

/-! ## The run against the coefficients still ahead -/

/-- The coefficients `(d_k, c_k, b_k)` of one variable. -/
abbrev Col (F : Type) := F × F × F

/-- `sum_k (c_k + b_k)`. -/
def sumCB : List (Col F) → F
  | [] => 0
  | q :: t => q.2.1 + q.2.2 + sumCB t

/-- The mask with these columns. -/
def ofCols (a0 : F) (cs : List (Col F)) : OuterMask F :=
  ⟨a0, cs.map (·.1), cs.map (·.2.1), cs.map (·.2.2)⟩

omit [CommRing F] in
theorem ofCols_vars (a0 : F) (cs : List (Col F)) : (ofCols a0 cs).Vars cs.length := by
  simp [ofCols, OuterMask.Vars]

omit [CommRing F] in
theorem exists_cols (d c b : List F) (hc : c.length = d.length) (hb : b.length = d.length) :
    ∃ cs : List (Col F), cs.length = d.length ∧ d = cs.map (·.1) ∧ c = cs.map (·.2.1) ∧
      b = cs.map (·.2.2) := by
  induction d generalizing c b with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hc hb
    subst hc hb
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons x d ih =>
    cases c with
    | nil => simp at hc
    | cons y c =>
      cases b with
      | nil => simp at hb
      | cons z b =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hc hb
        obtain ⟨cs, h0, h1, h3, h4⟩ := ih c b hc hb
        exact ⟨(x, y, z) :: cs, by simp [h0], by simp [← h1], by simp [← h3], by simp [← h4]⟩

omit [CommRing F] in
theorem eq_ofCols (m : OuterMask F) (n : Nat) (h : m.Vars n) :
    ∃ cs : List (Col F), cs.length = n ∧ m = ofCols m.a0 cs := by
  obtain ⟨hd, hc, hb⟩ := h
  obtain ⟨cs, h0, h1, h3, h4⟩ := exists_cols m.d m.c m.b (by omega) (by omega)
  refine ⟨cs, by omega, ?_⟩
  cases m
  simp only [ofCols, OuterMask.mk.injEq, true_and]
  exact ⟨h1, h3, h4⟩

theorem foldl_sumCB (cs : List (Col F)) : ∀ x : F,
    ((cs.map (·.2.1)).zip (cs.map (·.2.2))).foldl (fun acc cb => acc + cb.1 + cb.2) x =
      x + sumCB cs := by
  induction cs with
  | nil => intro x; simp only [sumCB, List.map_nil, List.zip_nil_left, List.foldl_nil]; grind
  | cons q t ih =>
    intro x
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, ih, sumCB]
    grind

theorem hypercubeSum_ofCols (a0 : F) (cs : List (Col F)) :
    (ofCols a0 cs).hypercubeSum = a0 + sumCB cs := foldl_sumCB cs a0

/-- `cs` are the columns not yet bound in state `s`. -/
structure Ahead (m : OuterMask F) (s : Run F) (cs : List (Col F)) : Prop where
  d : m.d.drop s.k = cs.map (·.1)
  c : m.c.drop s.k = cs.map (·.2.1)
  b : m.b.drop s.k = cs.map (·.2.2)
  later : cs ≠ [] → s.later = sumCB cs.tail

theorem ahead_new (a0 : F) (cs : List (Col F)) : Ahead (ofCols a0 cs) (Run.new (ofCols a0 cs)) cs := by
  refine ⟨rfl, rfl, rfl, fun _ => ?_⟩
  cases cs with
  | nil => contradiction
  | cons q t =>
    have h := foldl_sumCB t 0
    simp only [Run.new, ofCols, List.map_cons, List.zip_cons_cons, List.drop_succ_cons,
      List.drop_zero, List.tail_cons]
    rw [h]; grind

theorem getD_of_drop {l t : List F} {k : Nat} {x : F} (h : l.drop k = x :: t) :
    l.getD k 0 = x ∧ l.drop (k + 1) = t ∧ l.length = k + 1 + t.length := by
  have hl := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at hl
  refine ⟨?_, ?_, by omega⟩
  · have h0 : (l.drop k)[0]? = some x := by rw [h]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at h0
    rw [List.getD_eq_getElem?_getD, h0]; rfl
  · rw [← List.drop_drop, h]; rfl

theorem Ahead.head {m : OuterMask F} {s : Run F} {q : Col F} {t : List (Col F)}
    (h : Ahead m s (q :: t)) :
    m.d.getD s.k 0 = q.1 ∧ m.c.getD s.k 0 = q.2.1 ∧ m.b.getD s.k 0 = q.2.2 ∧
      s.later = sumCB t :=
  ⟨(getD_of_drop h.d).1, (getD_of_drop h.c).1, (getD_of_drop h.b).1,
    h.later (List.cons_ne_nil _ _)⟩

theorem Ahead.bind (h2 : (1 : F) + 1 = 0) {m : OuterMask F} {s : Run F} {q : Col F}
    {t : List (Col F)} (h : Ahead m s (q :: t)) (r : F) : Ahead m (bind m s r) t := by
  refine ⟨(getD_of_drop h.d).2.1, (getD_of_drop h.c).2.1, (getD_of_drop h.b).2.1, fun ht => ?_⟩
  cases t with
  | nil => contradiction
  | cons q' t =>
    have hl := (getD_of_drop h.d).2.2
    have hc := (getD_of_drop (getD_of_drop h.c).2.1).1
    have hb := (getD_of_drop (getD_of_drop h.b).2.1).1
    have hlt : s.k + 1 < m.d.length := by simp only [List.length_map, List.length_cons] at hl; omega
    have hs := h.head.2.2.2
    simp only [SlabOuterMask.bind, hlt, ite_true, hc, hb, hs, sumCB, List.tail_cons]
    grind

theorem Ahead.foldl (h2 : (1 : F) + 1 = 0) {m : OuterMask F} (rs : List F) :
    ∀ {s : Run F} {cs : List (Col F)}, Ahead m s cs → rs.length ≤ cs.length →
      Ahead m (rs.foldl (SlabOuterMask.bind m) s) (cs.drop rs.length) := by
  induction rs with
  | nil => intro s cs h _; exact h
  | cons r rs ih =>
    intro s cs h hl
    cases cs with
    | nil => simp at hl
    | cons q t =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
      exact ih (h.bind h2 r) hl

/-- The sum still to be checked in state `s`, the columns `cs` being ahead. -/
def claimOf (m : OuterMask F) (s : Run F) (cs : List (Col F)) : F :=
  m.a0 * s.p + s.acc + s.p * sumCB cs

theorem roundPoly_sum (h2 : (1 : F) + 1 = 0) {m : OuterMask F} {s : Run F} {q : Col F}
    {t : List (Col F)} (h : Ahead m s (q :: t)) :
    roundPoly m s 0 + roundPoly m s 1 = claimOf m s (q :: t) := by
  obtain ⟨hd, hc, hb, hl⟩ := h.head
  simp only [roundPoly, claimOf, hd, hc, hb, hl, sumCB]
  grind

theorem roundPoly_bind {m : OuterMask F} {s : Run F} {q : Col F} {t : List (Col F)}
    (h : Ahead m s (q :: t)) (r : F) : roundPoly m s r = claimOf m (bind m s r) t := by
  obtain ⟨hd, hc, hb, hl⟩ := h.head
  simp only [roundPoly, claimOf, bind, hd, hc, hb, hl]
  grind

theorem claimOf_new (a0 : F) (cs : List (Col F)) :
    claimOf (ofCols a0 cs) (Run.new (ofCols a0 cs)) cs = (ofCols a0 cs).hypercubeSum := by
  rw [hypercubeSum_ofCols]
  simp only [claimOf, Run.new, ofCols]
  grind

theorem claimOf_nil (m : OuterMask F) (s : Run F) : claimOf m s [] = eval m s := by
  simp only [claimOf, eval, sumCB]
  grind

/-! ## The rounds are a sum-check of the hypercube sum -/

theorem stateAt_succ (m : OuterMask F) (rs : List F) (k : Nat) (hk : k < rs.length) :
    stateAt m rs (k + 1) = bind m (stateAt m rs k) rs[k] := by
  rw [stateAt, stateAt, List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

theorem ahead_stateAt (h2 : (1 : F) + 1 = 0) (a0 : F) (cs : List (Col F)) (rs : List F)
    (hrs : rs.length = cs.length) (k : Nat) (hk : k ≤ cs.length) :
    Ahead (ofCols a0 cs) (stateAt (ofCols a0 cs) rs k) (cs.drop k) := by
  have hl : (rs.take k).length = k := by rw [List.length_take]; omega
  have h := (ahead_new a0 cs).foldl h2 (rs.take k) (by omega)
  rw [hl] at h
  exact h

/-- `M_0(0) + M_0(1) = H`. `h2`: the tower's `1 ^ 1 = 0`; `hm`: `OuterMask::new`'s slices;
`hn`: a slab circuit has at least seven outer variables. -/
theorem round_first (h2 : (1 : F) + 1 = 0) (m : OuterMask F) (rs : List F)
    (hm : m.Vars rs.length) (hn : 0 < rs.length) :
    roundAt m rs 0 0 + roundAt m rs 0 1 = m.hypercubeSum := by
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  cases cs with
  | nil => simp only [List.length_nil] at hcs; omega
  | cons q t =>
    rw [← claimOf_new]
    exact roundPoly_sum h2 (ahead_new a0 (q :: t))

/-- `M_(k+1)(0) + M_(k+1)(1) = M_k(r_k)`. `h2`: the tower's `1 ^ 1 = 0`; `hm`:
`OuterMask::new`'s slices; `hk`: round `k + 1` exists. -/
theorem round_next (h2 : (1 : F) + 1 = 0) (m : OuterMask F) (rs : List F)
    (hm : m.Vars rs.length) (k : Nat) (hk : k + 1 < rs.length) :
    roundAt m rs (k + 1) 0 + roundAt m rs (k + 1) 1 = roundAt m rs k rs[k] := by
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  have h0 := ahead_stateAt h2 a0 cs rs hcs.symm k (by omega)
  have h1 := ahead_stateAt h2 a0 cs rs hcs.symm (k + 1) (by omega)
  rw [List.drop_eq_getElem_cons (by omega)] at h0
  rw [roundAt, roundAt, roundPoly_bind h0, ← stateAt_succ _ _ _ (by omega)]
  rw [List.drop_eq_getElem_cons (by omega)] at h1 ⊢
  exact roundPoly_sum h2 h1

/-- `M_(n-1)(r_(n-1)) = g(r)`, `g(r)` being the run's `a0 p_n + acc_n`. `h2`: the tower's
`1 ^ 1 = 0`; `hm`: `OuterMask::new`'s slices; `hk`: round `k` is the last. -/
theorem round_last (h2 : (1 : F) + 1 = 0) (m : OuterMask F) (rs : List F)
    (hm : m.Vars rs.length) (k : Nat) (hk : k + 1 = rs.length) :
    roundAt m rs k rs[k] = eval m (rs.foldl (bind m) (Run.new m)) := by
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  have h0 := ahead_stateAt h2 a0 cs rs hcs.symm k (by omega)
  rw [List.drop_eq_getElem_cons (by omega)] at h0
  rw [roundAt, roundPoly_bind h0, ← stateAt_succ _ _ _ (by omega),
    List.drop_eq_nil_of_le (by omega), claimOf_nil, stateAt, List.take_of_length_le (by omega)]

/-! ## The mask as a polynomial, and the receiver's weights -/

/-- `prod_i x_i`, multiplied up from the last as `zk_outer_mask_monomials_with` does. -/
def prod : List F → F
  | [] => 1
  | x :: xs => prod xs * x

/-- `sum_k (d_k + c_k x_k^2 + b_k x_k^3) prod_(i != k) x_i`, times `pre` for the variables before
the first: `prod_(i != k)` is the product before `k` times the product after it. -/
def terms : F → List F → List F → List F → List F → F
  | pre, d :: ds, c :: cs, b :: bs, x :: xs =>
    (d + c * (x * x) + b * (x * x * x)) * (pre * prod xs) + terms (pre * x) ds cs bs xs
  | _, _, _, _, _ => 0

/-- `g(x) = a0 prod_i x_i + sum_k (d_k + c_k x_k^2 + b_k x_k^3) prod_(i != k) x_i`. -/
def OuterMask.evalAt (m : OuterMask F) (x : List F) : F :=
  m.a0 * prod x + terms 1 m.d m.c m.b x

/-- `prefix_k * suffix_k` for each variable. -/
def prefixSuffix : F → List F → List F
  | _, [] => []
  | pre, x :: xs => pre * prod xs :: prefixSuffix (pre * x) xs

/-- `zk_outer_mask_monomials_with`: with `total = prod_i r_i`, the weights `total`, then
`prefix_k * suffix_k`, then `r_k * total`, then `r_k * (r_k * total)`. -/
def monomials (r : List F) : List F :=
  prod r :: (prefixSuffix 1 r ++ r.map (· * prod r) ++ r.map (fun x => x * (x * prod r)))

/-- The coefficients in the committed order `a0, d, c, b`. -/
def OuterMask.coeffs (m : OuterMask F) : List F := m.a0 :: (m.d ++ m.c ++ m.b)

/-- `sum_v coeff_v * mono_v`. -/
def dot : List F → List F → F
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

theorem dot_append (a a' b b' : List F) (h : a.length = b.length) :
    dot (a ++ a') (b ++ b') = dot a b + dot a' b' := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp only [List.nil_append, dot]; grind
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, dot, ih b h]
      grind

theorem prefixSuffix_length (r : List F) : ∀ pre, (prefixSuffix pre r).length = r.length := by
  induction r with
  | nil => intro pre; rfl
  | cons x r ih => intro pre; simp [prefixSuffix, ih]

theorem terms_eq_dot (T : F) (cs : List (Col F)) : ∀ (pre : F) (r : List F),
    r.length = cs.length → T = pre * prod r →
      terms pre (cs.map (·.1)) (cs.map (·.2.1)) (cs.map (·.2.2)) r =
        dot (cs.map (·.1)) (prefixSuffix pre r) + dot (cs.map (·.2.1)) (r.map (· * T)) +
          dot (cs.map (·.2.2)) (r.map (fun x => x * (x * T))) := by
  induction cs with
  | nil => intro pre r _ _; simp only [List.map_nil, terms, dot]; grind
  | cons q t ih =>
    intro pre r hl hT
    cases r with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [prod] at hT
      have h := ih (pre * x) xs hl (by rw [hT]; grind)
      simp only [List.map_cons, terms, prefixSuffix, dot, h]
      grind

/-- `g(r)` is the committed coefficients weighed by the receiver's monomials.
`hm`: `OuterMask::new`'s slices. -/
theorem evalAt_eq_dot (m : OuterMask F) (r : List F) (hm : m.Vars r.length) :
    m.evalAt r = dot m.coeffs (monomials r) := by
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  have h := terms_eq_dot (prod r) cs 1 r hcs.symm (by grind)
  simp only [OuterMask.evalAt, OuterMask.coeffs, monomials, ofCols, dot]
  rw [dot_append _ _ _ _ (by simp [prefixSuffix_length, hcs]),
    dot_append _ _ _ _ (by simp [prefixSuffix_length, hcs]), h]

theorem foldl_bind (h2 : (1 : F) + 1 = 0) {m : OuterMask F} (rs : List F) :
    ∀ {s : Run F} {cs : List (Col F)}, Ahead m s cs → rs.length = cs.length →
      (rs.foldl (bind m) s).p = s.p * prod rs ∧
      (rs.foldl (bind m) s).acc = s.acc * prod rs +
        terms s.p (cs.map (·.1)) (cs.map (·.2.1)) (cs.map (·.2.2)) rs := by
  induction rs with
  | nil =>
    intro s cs _ hl
    cases cs with
    | nil => simp only [List.foldl_nil, prod, List.map_nil, terms]; constructor <;> grind
    | cons => simp at hl
  | cons r rs ih =>
    intro s cs h hl
    cases cs with
    | nil => simp at hl
    | cons q t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨hp, ha⟩ := ih (h.bind h2 r) hl
      obtain ⟨hd, hc, hb, _⟩ := h.head
      have hp' : (bind m s r).p = s.p * r := rfl
      have ha' : (bind m s r).acc =
          r * s.acc + s.p * (q.1 + q.2.1 * (r * r) + q.2.2 * (r * r) * r) := by
        simp only [bind, hd, hc, hb]
      rw [List.foldl_cons, hp, ha, hp', ha']
      simp only [prod, List.map_cons, terms]
      constructor <;> grind

/-- The run ends at `g(r)`: its `a0 p_n + acc_n` is the polynomial's value and the receiver's
weighted sum of the committed coefficients. `h2`: the tower's `1 ^ 1 = 0`; `hm`:
`OuterMask::new`'s slices. -/
theorem run_eval (h2 : (1 : F) + 1 = 0) (m : OuterMask F) (rs : List F) (hm : m.Vars rs.length) :
    eval m (rs.foldl (bind m) (Run.new m)) = m.evalAt rs ∧
      m.evalAt rs = dot m.coeffs (monomials rs) := by
  refine ⟨?_, evalAt_eq_dot m rs hm⟩
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  obtain ⟨hp, ha⟩ := foldl_bind h2 rs (ahead_new a0 cs) hcs.symm
  rw [eval, hp, ha]
  simp only [OuterMask.evalAt, Run.new, ofCols]
  grind

/-! ## The rounds as sums of the mask over the hypercube -/

/-- `sum_(x in {0,1}^n) f(x)`. -/
def cubeSum : Nat → (List F → F) → F
  | 0, f => f []
  | n + 1, f => cubeSum n (fun x => f (0 :: x)) + cubeSum n (fun x => f (1 :: x))

theorem cubeSum_congr (n : Nat) : ∀ (f g : List F → F), (∀ x, x.length = n → f x = g x) →
    cubeSum n f = cubeSum n g := by
  induction n with
  | zero => intro f g h; exact h [] rfl
  | succ n ih =>
    intro f g h
    rw [cubeSum, cubeSum, ih _ _ (fun x hx => h (0 :: x) (by simp [hx])),
      ih _ _ (fun x hx => h (1 :: x) (by simp [hx]))]

theorem cubeSum_run (h2 : (1 : F) + 1 = 0) {m : OuterMask F} (cs : List (Col F)) :
    ∀ {s : Run F}, Ahead m s cs →
      cubeSum cs.length (fun x => eval m (x.foldl (bind m) s)) = claimOf m s cs := by
  induction cs with
  | nil => intro s _; exact (claimOf_nil m s).symm
  | cons q t ih =>
    intro s h
    simp only [List.length_cons, cubeSum, List.foldl_cons]
    rw [ih (h.bind h2 0), ih (h.bind h2 1), ← roundPoly_bind h, ← roundPoly_bind h,
      roundPoly_sum h2 h]

/-- `OuterMask::hypercube_sum` is the sum of `g` over the hypercube. `h2`: the tower's
`1 ^ 1 = 0`; `hm`: `OuterMask::new`'s slices. -/
theorem cubeSum_evalAt (h2 : (1 : F) + 1 = 0) (m : OuterMask F) (n : Nat) (hm : m.Vars n) :
    cubeSum n m.evalAt = m.hypercubeSum := by
  rw [cubeSum_congr n m.evalAt (fun x => eval m (x.foldl (bind m) (Run.new m)))
    (fun x hx => ((run_eval h2 m x (hx ▸ hm)).1).symm)]
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  rw [← hcs, cubeSum_run h2 cs (ahead_new a0 cs), claimOf_new]

/-- `M_k(X)` is the sum of `g(r_0, .., r_(k-1), X, x)` over the hypercube of the remaining `x`.
`h2`: the tower's `1 ^ 1 = 0`; `hm`: `OuterMask::new`'s slices; `hk`: round `k` exists. -/
theorem roundAt_eq_cubeSum (h2 : (1 : F) + 1 = 0) (m : OuterMask F) (rs : List F)
    (hm : m.Vars rs.length) (k : Nat) (hk : k < rs.length) (X : F) :
    roundAt m rs k X = cubeSum (rs.length - (k + 1)) (fun x => m.evalAt (rs.take k ++ X :: x)) := by
  rw [cubeSum_congr _ _
    (fun x => eval m (x.foldl (bind m) (bind m (stateAt m rs k) X))) (fun x hx => by
      have hl : (rs.take k ++ X :: x).length = rs.length := by
        simp only [List.length_append, List.length_take, List.length_cons, hx]; omega
      rw [← (run_eval h2 m _ (hl ▸ hm)).1, List.foldl_append]
      rfl)]
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  have h0 := ahead_stateAt h2 a0 cs rs hcs.symm k (by omega)
  rw [List.drop_eq_getElem_cons (by omega)] at h0
  rw [roundAt, roundPoly_bind h0, ← cubeSum_run h2 _ (h0.bind h2 X), List.length_drop, hcs]

/-! ## The receiver's check with the mask -/

/-- One round of the mask: the update takes the sum still to be checked to the next one. -/
theorem deg3Next_message (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {m : OuterMask F}
    {s : Run F} {q : Col F} {t : List (Col F)} (h : Ahead m s (q :: t)) (r : F) :
    deg3Next w (claimOf m s (q :: t)) (roundPoly m s 0) (roundPoly m s w) (roundPoly m s (w + 1)) r
      = claimOf m (bind m s r) t := by
  rw [← roundPoly_sum h2 h, ← roundPoly_bind h]
  refine deg3Next_cubic h2 hw (s.p * m.d.getD s.k 0) (m.a0 * s.p + s.acc + s.p * s.later)
    (s.p * m.c.getD s.k 0) (s.p * m.b.getD s.k 0) r (roundPoly m s) (fun X => ?_)
  simp only [roundPoly]
  grind

theorem foldClaim_from (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {m : OuterMask F}
    (lam : F) (rs : List F) :
    ∀ {s : Run F} {cs : List (Col F)} (fs : List (Triple F)) (claim : F), Ahead m s cs →
      rs.length = cs.length → fs.length = rs.length →
      foldClaim w (claim + lam * claimOf m s cs) (List.zipWith addT fs (messagesFrom m lam w s rs)) rs
        = foldClaim w claim fs rs + lam * eval m (rs.foldl (bind m) s) := by
  induction rs with
  | nil =>
    intro s cs fs claim _ hl hf
    cases cs with
    | nil =>
      cases fs with
      | nil => simp only [messagesFrom, List.zipWith_nil_left, foldClaim, claimOf_nil, List.foldl_nil]
      | cons => simp at hf
    | cons => simp at hl
  | cons r rs ih =>
    intro s cs fs claim h hl hf
    cases cs with
    | nil => simp at hl
    | cons q t =>
      cases fs with
      | nil => simp at hf
      | cons f fs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hf
        simp only [messagesFrom, List.zipWith_cons_cons, foldClaim, List.foldl_cons,
          message_eq h2 hw, addT]
        rw [deg3Next_add_smul, deg3Next_message h2 hw h, ih fs _ (h.bind h2 r) hl hf]

/-- The claim folded through the masked rounds is the claim folded through the zero-check's own
plus `lambda g(r)`. `h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1`; `hm`:
`OuterMask::new`'s slices; `hf`: one message for each challenge. -/
theorem foldClaim_masked (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) (m : OuterMask F)
    (lam claim : F) (fs : List (Triple F)) (rs : List F) (hm : m.Vars rs.length)
    (hf : fs.length = rs.length) :
    foldClaim w (claim + lam * m.hypercubeSum) (List.zipWith addT fs (messages m lam w rs)) rs =
      foldClaim w claim fs rs + lam * m.evalAt rs := by
  rw [← (run_eval h2 m rs hm).1]
  obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
  generalize m.a0 = a0 at he
  subst he
  rw [← claimOf_new]
  exact foldClaim_from h2 hw lam rs fs claim (ahead_new a0 cs) hcs.symm hf

/-- The last line of `crank_outer` holds: if the zero-check's rounds fold from `0` to
`e (va vb + vc)`, the masked ones fold from `lambda H` to that plus `lambda` times the committed
coefficients weighed by the receiver's monomials. `h2`, `hw`: the tower's `1 ^ 1 = 0` and
`X_0^2 = X_0 + 1`; `hm`: `OuterMask::new`'s slices; `hf`: one message for each challenge;
`hz`: the zero-check of a satisfied circuit (`run_outer_zerocheck`). -/
theorem outer_check_complete (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) (m : OuterMask F)
    (lam e va vb vc : F) (fs : List (Triple F)) (rs : List F) (hm : m.Vars rs.length)
    (hf : fs.length = rs.length) (hz : foldClaim w 0 fs rs = e * (va * vb + vc)) :
    foldClaim w (lam * m.hypercubeSum) (List.zipWith addT fs (messages m lam w rs)) rs =
      e * (va * vb + vc) + lam * dot m.coeffs (monomials rs) := by
  have h := foldClaim_masked h2 hw m lam 0 fs rs hm hf
  have h0 : (0 : F) + lam * m.hypercubeSum = lam * m.hypercubeSum := by grind
  rw [h0, hz, (run_eval h2 m rs hm).2] at h
  exact h

/-- Round `k`'s values in terms of the sum `K` still to be checked: `(c_k, b_k)` enters at `w` and
`w + 1` as `c_k + (w + 1) b_k` and `c_k + w b_k`, a system of determinant `w + (w + 1) = 1`.
`h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1`; `h`: the run's invariant
(`ahead_new`, `Ahead.bind`). -/
theorem round_values (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {m : OuterMask F}
    {s : Run F} {q : Col F} {t : List (Col F)} (h : Ahead m s (q :: t)) :
    roundPoly m s 0 = s.p * q.1 ∧
    roundPoly m s w = roundPoly m s 0 + w * claimOf m s (q :: t) +
      s.p * (q.2.1 + (w + 1) * q.2.2) ∧
    roundPoly m s (w + 1) = roundPoly m s 0 + (w + 1) * claimOf m s (q :: t) +
      s.p * (q.2.1 + w * q.2.2) ∧
    w + (w + 1) = 1 := by
  obtain ⟨hd, hc, hb, hl⟩ := h.head
  simp only [roundPoly, claimOf, hd, hc, hb, hl, sumCB]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end Ring

/-! ## The rounds hide -/

section Hiding

variable {F : Type} [Field F]

/-- One round of `explain_outer`: the column `(d_k, c_k, b_k)` whose message is `t`, where `rest`
is the sum still to be checked. -/
def solveCol (w lam p rest : F) (t : Triple F) : Col F :=
  let m0 := t.1 * lam⁻¹
  let m1 := t.2.1 * lam⁻¹
  let m2 := t.2.2 * lam⁻¹
  let atW := (m1 + m0 + w * rest) * p⁻¹
  let atW2 := (m2 + m0 + (w + 1) * rest) * p⁻¹
  let b := atW + atW2
  (m0 * p⁻¹, atW + (w + 1) * b, b)

/-- The loop of `explain_outer`: `a0` and the columns, from the state `p, acc, before`. -/
def explainFrom (w lam sum : F) : F → F → F → List (Triple F) → List F → F × List (Col F)
  | p, acc, before, t :: ts, r :: rs =>
    let q := solveCol w lam p (p * (sum + before) + acc) t
    let next := explainFrom w lam sum (p * r)
      (r * acc + p * (q.1 + q.2.1 * (r * r) + q.2.2 * (r * r) * r)) (before + (q.2.1 + q.2.2)) ts rs
    (next.1, q :: next.2)
  | _, _, before, _, _ => (sum + before, [])

/-- `explain_outer`: the mask with hypercube sum `sum` whose messages at the challenges `rs` are
`ts`. -/
def explain (w lam sum : F) (ts : List (Triple F)) (rs : List F) : OuterMask F :=
  let e := explainFrom w lam sum 1 0 0 ts rs
  ofCols e.1 e.2

/-- The 2 x 2 system of a round, solved: `c + (w + 1) b = y` and `c + w b = z` from
`explain_outer`'s `b` and `c`. `h2`: the tower's `1 ^ 1 = 0`. -/
theorem two_points (h2 : (1 : F) + 1 = 0) {w c b y z : F} (hb : b = y + z)
    (hc : c = y + (w + 1) * (y + z)) : c + (w + 1) * b = y ∧ c + w * b = z := by
  subst hb hc
  constructor <;> grind

/-- A round's message is `t` exactly when its column is `solveCol`'s. `h2`, `hw`: the tower's
`1 ^ 1 = 0` and `X_0^2 = X_0 + 1`; `hlam`: `challenge_nonzero`; `hp`: a product of challenges,
none zero (the prover restarts otherwise); `h`: the run's invariant (`ahead_new`, `Ahead.bind`). -/
theorem message_iff_solveCol (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {m : OuterMask F}
    {s : Run F} {q : Col F} {t : List (Col F)} (h : Ahead m s (q :: t)) {lam : F} (hlam : lam ≠ 0)
    (hp : s.p ≠ 0) (v : Triple F) :
    message m lam w s = v ↔ q = solveCol w lam s.p (claimOf m s (q :: t)) v := by
  obtain ⟨h0, h1, h3, _⟩ := round_values h2 hw h
  have il := Field.mul_inv_cancel hlam
  have ip := Field.mul_inv_cancel hp
  rw [message_eq h2 hw, h1, h3, h0]
  generalize claimOf m s (q :: t) = K
  generalize s.p = p at *
  generalize hpi : p⁻¹ = pi at *
  generalize hli : lam⁻¹ = li at *
  obtain ⟨d, c, b⟩ := q
  obtain ⟨v0, v1, v2⟩ := v
  simp only [solveCol, hli, hpi, Prod.mk.injEq]
  clear h0 h1 h3 h hlam hp hli hpi
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · have cancel : ∀ x, p * (x * pi) = x := fun x => by grind
    rintro ⟨hd, hc, hb⟩
    have hdp : p * d = v0 * li := by rw [hd, cancel]
    obtain ⟨s1, s2⟩ := two_points h2 hb hc
    have e1 : p * (c + (w + 1) * b) = v1 * li + v0 * li + w * K := by rw [s1, cancel]
    have e2 : p * (c + w * b) = v2 * li + v0 * li + (w + 1) * K := by rw [s2, cancel]
    rw [hdp, e1, e2]
    clear hd hc hb hdp s1 s2 e1 e2 cancel ip hw
    refine ⟨?_, ?_, ?_⟩ <;> grind

theorem explainFrom_length (w lam sum : F) (ts : List (Triple F)) :
    ∀ (rs : List F) (p acc before : F), ts.length = rs.length →
      (explainFrom w lam sum p acc before ts rs).2.length = rs.length := by
  induction ts with
  | nil =>
    intro rs p acc before h
    cases rs with
    | nil => rfl
    | cons => simp at h
  | cons t ts ih =>
    intro rs p acc before h
    cases rs with
    | nil => simp at h
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [explainFrom, List.length_cons, ih rs _ _ _ h]

/-- From any state of the run: the messages are `ts` exactly when `a0` and the columns ahead are
`explainFrom`'s. The hypothesis on `before` fixes the total sum. -/
theorem messagesFrom_iff (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {m : OuterMask F}
    {lam : F} (hlam : lam ≠ 0) (sum : F) (rs : List F) :
    ∀ (s : Run F) (cs : List (Col F)) (ts : List (Triple F)) (before : F), Ahead m s cs →
      (∀ r ∈ rs, r ≠ 0) → s.p ≠ 0 → cs.length = rs.length → ts.length = rs.length →
      m.a0 + sumCB cs = sum + before →
      (messagesFrom m lam w s rs = ts ↔
        (m.a0, cs) = explainFrom w lam sum s.p s.acc before ts rs) := by
  induction rs with
  | nil =>
    intro s cs ts before _ _ _ hc ht hS
    cases cs with
    | cons => simp at hc
    | nil =>
      cases ts with
      | cons => simp at ht
      | nil =>
        have : m.a0 = sum + before := by rw [← hS]; simp only [sumCB]; grind
        simp [messagesFrom, explainFrom, this]
  | cons r rs ih =>
    intro s cs ts before h hr hp hc ht hS
    cases cs with
    | nil => simp at hc
    | cons q t =>
      cases ts with
      | nil => simp at ht
      | cons v ts =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hc ht
        have hK : claimOf m s (q :: t) = s.p * (sum + before) + s.acc := by
          rw [← hS]; simp only [claimOf]; grind
        have hr0 : r ≠ 0 := hr r (by simp)
        have hp' : (bind m s r).p ≠ 0 := by
          intro h0
          have ir := Field.mul_inv_cancel hr0
          have h0' : s.p * r = 0 := h0
          apply hp
          calc s.p = s.p * r * r⁻¹ := by grind
            _ = 0 := by rw [h0', Semiring.zero_mul]
        have hS' : m.a0 + sumCB t = sum + (before + (q.2.1 + q.2.2)) := by
          simp only [sumCB] at hS; grind
        have hi := ih (bind m s r) t ts _ (h.bind h2 r) (fun x hx => hr x (by simp [hx])) hp' hc ht
          hS'
        have hq := message_iff_solveCol h2 hw h hlam hp v
        obtain ⟨hd, hcc, hb, _⟩ := h.head
        rw [hK] at hq
        simp only [messagesFrom, explainFrom, List.cons.injEq, Prod.mk.injEq]
        rw [hq, hi]
        simp only [bind, hd, hcc, hb]
        constructor
        · rintro ⟨hq', he⟩
          rw [← hq', ← he]
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨ha, hq', ht'⟩
          rw [← hq'] at ha ht'
          exact ⟨hq', Prod.ext ha ht'⟩

/-- `explainFrom`'s own mask has the sum it was asked for. -/
theorem explainFrom_sum (h2 : (1 : F) + 1 = 0) (w lam sum : F) (ts : List (Triple F)) :
    ∀ (rs : List F) (p acc before : F),
      (explainFrom w lam sum p acc before ts rs).1 +
        sumCB (explainFrom w lam sum p acc before ts rs).2 = sum + before := by
  induction ts with
  | nil => intro rs p acc before; simp only [explainFrom, sumCB]; grind
  | cons t ts ih =>
    intro rs p acc before
    cases rs with
    | nil => simp only [explainFrom, sumCB]; grind
    | cons r rs =>
      simp only [explainFrom, sumCB]
      have h := ih rs (p * r)
        (r * acc + p * ((solveCol w lam p (p * (sum + before) + acc) t).1 +
          (solveCol w lam p (p * (sum + before) + acc) t).2.1 * (r * r) +
          (solveCol w lam p (p * (sum + before) + acc) t).2.2 * (r * r) * r))
        (before + ((solveCol w lam p (p * (sum + before) + acc) t).2.1 +
          (solveCol w lam p (p * (sum + before) + acc) t).2.2))
      grind

/-- A mask has hypercube sum `sum` and messages `ts` exactly when it is `explain`'s.
`h2`, `hw`: the tower's `1 ^ 1 = 0` and `X_0^2 = X_0 + 1`; `hlam`: `crank_outer` and the prover
draw `lambda` with `challenge_nonzero`; `hr`: the prover restarts when an outer challenge is zero
(`prover.rs`, `if r_outer.iter().any(|r| r.is_zero()) { continue; }`); `ht`: one message for each
challenge. -/
theorem messages_iff_explain (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {lam : F}
    (hlam : lam ≠ 0) (sum : F) (rs : List F) (hr : ∀ r ∈ rs, r ≠ 0) (ts : List (Triple F))
    (ht : ts.length = rs.length) (m : OuterMask F) :
    (m.Vars rs.length ∧ m.hypercubeSum = sum ∧ messages m lam w rs = ts) ↔
      m = explain w lam sum ts rs := by
  have h1 : (1 : F) ≠ 0 := fun h => Field.zero_ne_one h.symm
  constructor
  · rintro ⟨hm, hs, hv⟩
    obtain ⟨cs, hcs, he⟩ := eq_ofCols m _ hm
    generalize m.a0 = a0 at he
    subst he
    rw [hypercubeSum_ofCols] at hs
    have h := (messagesFrom_iff h2 hw hlam sum rs _ cs ts 0 (ahead_new a0 cs) hr h1 hcs ht
      (by simp only [ofCols]; rw [hs]; grind)).1 hv
    have h' : (a0, cs) = explainFrom w lam sum 1 0 0 ts rs := h
    simp only [explain, ← h']
  · intro he
    subst he
    have hl := explainFrom_length w lam sum ts rs 1 0 0 ht
    have hs := explainFrom_sum h2 w lam sum ts rs 1 0 0
    refine ⟨?_, ?_, ?_⟩
    · have := ofCols_vars (explainFrom w lam sum 1 0 0 ts rs).1 (explainFrom w lam sum 1 0 0 ts rs).2
      rw [hl] at this
      exact this
    · rw [explain, hypercubeSum_ofCols, hs]; grind
    · exact (messagesFrom_iff h2 hw hlam sum rs _ _ ts 0 (ahead_new _ _) hr h1 hl ht hs).2 rfl

/-- For every sum and every list of round values there is exactly one mask with that sum whose
rounds have those values at `0, w, w + 1`. Hypotheses as in `messages_iff_explain`,
`lambda` being `1`. -/
theorem round_values_unique_mask (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1)
    (sum : F) (rs : List F) (hr : ∀ r ∈ rs, r ≠ 0) (ts : List (Triple F))
    (ht : ts.length = rs.length) :
    ∃ m : OuterMask F,
      (m.Vars rs.length ∧ m.hypercubeSum = sum ∧ ∀ k, k < rs.length →
        ts[k]? = some (roundAt m rs k 0, roundAt m rs k w, roundAt m rs k (w + 1))) ∧
      ∀ m' : OuterMask F,
        (m'.Vars rs.length ∧ m'.hypercubeSum = sum ∧ ∀ k, k < rs.length →
          ts[k]? = some (roundAt m' rs k 0, roundAt m' rs k w, roundAt m' rs k (w + 1))) →
        m' = m := by
  have h1 : (1 : F) ≠ 0 := fun h => Field.zero_ne_one h.symm
  have key : ∀ m : OuterMask F, messages m 1 w rs = ts ↔ ∀ k, k < rs.length →
      ts[k]? = some (roundAt m rs k 0, roundAt m rs k w, roundAt m rs k (w + 1)) := by
    intro m
    have hg := fun k hk => messages_get h2 hw m 1 rs k hk
    simp only [Semiring.one_mul] at hg
    constructor
    · intro he k hk; rw [← he]; exact hg k hk
    · intro ha
      apply List.ext_getElem?
      intro k
      by_cases hk : k < rs.length
      · rw [hg k hk, ha k hk]
      · rw [List.getElem?_eq_none (by rw [messages, messagesFrom_length]; omega),
          List.getElem?_eq_none (by omega)]
  have hiff := messages_iff_explain h2 hw h1 sum rs hr ts ht
  refine ⟨explain w 1 sum ts rs, ?_, fun m' h' => ?_⟩
  · have h := (hiff _).2 rfl
    exact ⟨h.1, h.2.1, (key _).1 h.2.2⟩
  · exact (hiff m').1 ⟨h'.1, h'.2.1, (key m').2 h'.2.2⟩

theorem zipWith_addT_iff (h2 : (1 : F) + 1 = 0) (fs : List (Triple F)) :
    ∀ ms sent : List (Triple F), ms.length = fs.length → sent.length = fs.length →
      (List.zipWith addT fs ms = sent ↔ ms = List.zipWith addT fs sent) := by
  induction fs with
  | nil =>
    intro ms sent hm hs
    simp only [List.length_nil, List.length_eq_zero_iff] at hm hs
    subst hm hs
    simp
  | cons f fs ih =>
    intro ms sent hm hs
    cases ms with
    | nil => simp at hm
    | cons a ms =>
      cases sent with
      | nil => simp at hs
      | cons v sent =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hm hs
        simp only [List.zipWith_cons_cons, List.cons.injEq, ih ms sent hm hs]
        have : addT f a = v ↔ a = addT f v := by
          obtain ⟨f0, f1, f2⟩ := f
          obtain ⟨a0, a1, a2⟩ := a
          obtain ⟨v0, v1, v2⟩ := v
          simp only [addT, Prod.mk.injEq]
          constructor <;> rintro ⟨h, h', h''⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> grind
        rw [this]

/-- Whatever the zero-check's own rounds `fs` are, each hypercube sum and each list of sent round
values comes from exactly one mask. `hf`, `hs`: one message for each challenge; the other
hypotheses as in `messages_iff_explain`. -/
theorem sent_rounds_unique_mask (h2 : (1 : F) + 1 = 0) {w : F} (hw : w * w = w + 1) {lam : F}
    (hlam : lam ≠ 0) (rs : List F) (hr : ∀ r ∈ rs, r ≠ 0) (fs : List (Triple F))
    (hf : fs.length = rs.length) (sum : F) (sent : List (Triple F))
    (hs : sent.length = rs.length) :
    ∃ m : OuterMask F,
      (m.Vars rs.length ∧ m.hypercubeSum = sum ∧
        List.zipWith addT fs (messages m lam w rs) = sent) ∧
      ∀ m' : OuterMask F,
        (m'.Vars rs.length ∧ m'.hypercubeSum = sum ∧
          List.zipWith addT fs (messages m' lam w rs) = sent) → m' = m := by
  have hz := fun m : OuterMask F => zipWith_addT_iff h2 fs (messages m lam w rs) sent
    (by rw [messages, messagesFrom_length, hf]) (by omega)
  have hiff := messages_iff_explain h2 hw hlam sum rs hr (List.zipWith addT fs sent)
    (by rw [List.length_zipWith]; omega)
  refine ⟨explain w lam sum (List.zipWith addT fs sent) rs, ?_, fun m' h' => ?_⟩
  · have h := (hiff _).2 rfl
    exact ⟨h.1, h.2.1, (hz _).2 h.2.2⟩
  · exact (hiff m').1 ⟨h'.1, h'.2.1, (hz m').1 h'.2.2⟩

end Hiding

/-! ## The hypotheses hold in the field of four elements -/

/-- `x + y w` with `w^2 = w + 1`: the subfield `{0, 1, X_0, X_0 + 1}` of the tower. -/
structure GF4 where
  x : Bool
  y : Bool
deriving DecidableEq

namespace GF4

def bit (b : Bool) : GF4 := ⟨b, false⟩
def add (a b : GF4) : GF4 := ⟨a.x ^^ b.x, a.y ^^ b.y⟩
def mul (a b : GF4) : GF4 :=
  ⟨(a.x && b.x) ^^ (a.y && b.y), (a.x && b.y) ^^ (a.y && b.x) ^^ (a.y && b.y)⟩
/-- `a^2`, the inverse of a nonzero `a`. -/
def inv (a : GF4) : GF4 := ⟨a.x ^^ a.y, a.y⟩
def pow (a : GF4) : Nat → GF4
  | 0 => bit true
  | n + 1 => mul (pow a n) a
def zpow (a : GF4) : Int → GF4
  | .ofNat n => pow a n
  | .negSucc n => inv (pow a (n + 1))
def ofNat (n : Nat) : GF4 := bit (n % 2 == 1)
def ofInt (i : Int) : GF4 := bit (i % 2 == 1)

instance : Add GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Inv GF4 := ⟨inv⟩
instance : Div GF4 := ⟨fun a b => mul a (inv b)⟩
instance : NatCast GF4 := ⟨ofNat⟩
instance : IntCast GF4 := ⟨ofInt⟩
instance (n : Nat) : OfNat GF4 n := ⟨ofNat n⟩
instance : SMul Nat GF4 := ⟨fun n a => mul (ofNat n) a⟩
instance : SMul Int GF4 := ⟨fun i a => mul (ofInt i) a⟩
instance : HPow GF4 Nat GF4 := ⟨pow⟩
instance : HPow GF4 Int GF4 := ⟨zpow⟩

private theorem all1 {P : GF4 → Prop} (h : ∀ x y, P ⟨x, y⟩) (a : GF4) : P a := h a.x a.y

private theorem ofInt_neg (i : Int) : ofInt (-i) = ofInt i := by
  have h : (-i) % 2 = i % 2 := by omega
  rw [ofInt, ofInt, h]

private theorem ofInt_ofNat (n : Nat) : ofInt (n : Int) = ofNat n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : (n : Int) % 2 = 0 := by omega
    rw [ofInt, ofNat, h, h']; rfl
  · have h' : (n : Int) % 2 = 1 := by omega
    rw [ofInt, ofNat, h, h']; rfl

instance : Semiring GF4 where
  add_zero := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  add_comm := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  add_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  mul_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  mul_one := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  one_mul := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  left_distrib := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  right_distrib := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  zero_mul := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  mul_zero := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show ofNat (n + 1) = add (ofNat n) (bit true)
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      rw [ofNat, ofNat, h, h']; rfl
    · have h' : (n + 1) % 2 = 0 := by omega
      rw [ofNat, ofNat, h, h']; rfl

instance : Ring GF4 where
  neg_add_cancel := by intro ⟨a, b⟩; cases a <;> cases b <;> rfl
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by show mul (ofInt (-i)) a = mul (ofInt i) a; rw [ofInt_neg]
  zsmul_natCast_eq_nsmul n a := by
    show mul (ofInt (n : Int)) a = mul (ofNat n) a; rw [ofInt_ofNat]
  intCast_ofNat n := ofInt_ofNat n
  intCast_neg i := ofInt_neg i

instance : CommRing GF4 where
  mul_comm := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem inv_inv (a : GF4) : inv (inv a) = a := by
  obtain ⟨a, b⟩ := a; cases a <;> cases b <;> rfl

instance : Field GF4 where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by
    intro ⟨a, b⟩ h
    cases a <;> cases b
    · exact absurd rfl h
    all_goals rfl
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a i := by
    show zpow a (-i) = inv (zpow a i)
    cases i with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => rfl
    | negSucc n => exact (inv_inv _).symm

/-- `X_0`. -/
def w : GF4 := ⟨false, true⟩

example : (1 : GF4) + 1 = 0 ∧ w * w = w + 1 := by decide

/-- Two rounds at the challenges `w, w + 1`: any sum and any sent values, from one mask. -/
example (fs sent : List (Triple GF4)) (hf : fs.length = 2) (hs : sent.length = 2) (sum : GF4) :
    ∃ m : OuterMask GF4, m.Vars 2 ∧ m.hypercubeSum = sum ∧
      List.zipWith addT fs (messages m w w [w, w + 1]) = sent := by
  obtain ⟨m, h, _⟩ := sent_rounds_unique_mask (w := w) (lam := w) (by decide) (by decide)
    (by decide) [w, w + 1] (by decide) fs hf sum sent hs
  exact ⟨m, h⟩

/-- `explain` inverts the run, evaluated. -/
example :
    let ts : List (Triple GF4) := [(1, w, 0), (w + 1, w, 1), (0, 1, w)]
    let m := explain w w 1 ts [w, w + 1, w]
    m.hypercubeSum = 1 ∧ messages m w w [w, w + 1, w] = ts := by decide

end GF4

#assert_std_axioms w_mul_w_add_one w_points_distinct deg3Next_cubic deg3Next_add_smul message_eq
  messagesFrom_length messagesFrom_get messages_get ofCols_vars exists_cols eq_ofCols foldl_sumCB
  hypercubeSum_ofCols ahead_new getD_of_drop Ahead.head Ahead.bind Ahead.foldl roundPoly_sum
  roundPoly_bind claimOf_new claimOf_nil stateAt_succ ahead_stateAt round_first round_next
  round_last dot_append prefixSuffix_length terms_eq_dot evalAt_eq_dot foldl_bind run_eval
  cubeSum_congr cubeSum_run cubeSum_evalAt roundAt_eq_cubeSum deg3Next_message foldClaim_from
  foldClaim_masked outer_check_complete round_values two_points message_iff_solveCol explainFrom_length
  messagesFrom_iff explainFrom_sum messages_iff_explain round_values_unique_mask zipWith_addT_iff
  sent_rounds_unique_mask

end Dsig.Spine.SlabOuterMask
