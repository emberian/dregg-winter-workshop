-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenRounds
import Dsig.Piop.TwistZeroCheck
import Dsig.Piop.TwistOneBit
import Dsig.Spine.Batch
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.HiddenBatch` — a segment's claim batch as a verifier program, and its bound

Every link coprocessor of `dsig_slab` ends in claim batches: `PointerLinkCo::verify_batch_in`
takes the claims `(L_i, v_i)` on one segment that share the values of a block of its variables
(`SegClaims`), draws `β`, runs a degree-2 sum-check over the other ("free") variables from
`Σ_i β^i v_i`, receives the reduced value `e`, states `reduced + e · K~_β(x) = 0` with
`K_β = Σ_i β^i L_i` (`SegClaims::weight_eval`), and returns the claim `e` at the segment point of
`x` (`layout.lift(g.seg, &g.point(&x))`). Each claim says `Σ_x L_i(x) f(x) = v_i`, `f` the
segment's table with the shared block bound; for a point claim `L_i = eq(z_i, ·)`.

* `BClaim`, `bTarget`, `bWeight`, `segBatch`: the batch as a `VProg` with a continuation.
* `Bound.coin`: one coin of which at most `X` values are good for the prover, then a program
  bounded from the others.
* `Bound.segBatch`: **if some claim is false** (of the table `f` that the returned claim is judged
  against, `hQ`), the batch, whatever follows it, is accepted on at most `(K - 1 + 2 · free) / |S|`
  of its coins: `K - 1` values of `β` hide the false claim (`Spine.batch_bad_challenges_le`), and
  for any other `β` the sum-check (`Bound.rounds`) reaches a false reduced claim except on
  `2 · free / |S|` of its points, where the final check and the returned claim cannot both hold.
-/

namespace Dsig.Crypto.HiddenRun

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. The batch -/

section Batch

variable {R P : Type} [LawfulField R]

/-- A claim of a segment batch: its weight over the free variables, as a table of the free cube
(`L_i`, `Weight::add_to`), and the form of its claimed value. -/
structure BClaim (R : Type) where
  w : Nat → R
  v : Lin R

/-- `Σ_i β^i v_i` (`SegClaims::target`). -/
def bTarget (β : R) : List (BClaim R) → Lin R
  | [] => Lin.const zero
  | c :: cs => c.v.plus ((bTarget β cs).smul β)

/-- `K_β = Σ_i β^i L_i` on the free cube (`SegClaims::weights`). -/
def bWeight (β : R) : List (BClaim R) → Nat → R
  | [], _ => zero
  | c :: cs, x => add (c.w x) (mul β (bWeight β cs x))

/-- **The claim batch of one segment** (`PointerLinkCo::verify_batch_in`) on `n` wires: `β`;
`free` degree-2 rounds from `Σ β^i v_i` (`verify_rounds(.., 2)`); the reduced value `e`; the check
`reduced + e · K~_β(x) = 0`; the claim `e` at `pt x`, the segment point of `x` lifted to the
table. `k` continues with the number of wires after the batch. -/
def segBatch (node : Nat → R) (free n : Nat) (pt : List R → P) (cl : List (BClaim R))
    (k : Nat → VProg R P) : VProg R P :=
  .coin fun β => rounds node 2 free n (bTarget β cl) [] fun n' x red =>
    .recv (.check (red.plus ((Lin.at' n').smul (mle (bWeight β cl) x)))
      (.claim (pt x) (Lin.at' n') (k (n' + 1))))

/-- The claims' values on the wires `env`: claim `i`'s form has the value `vals[i]`. -/
inductive ClaimVals (env : List R) : List (BClaim R) → List R → Prop
  | nil : ClaimVals env [] []
  | cons {c : BClaim R} {cs : List (BClaim R)} {a : R} {as : List R} :
      Val env c.v a → ClaimVals env cs as → ClaimVals env (c :: cs) (a :: as)

theorem ClaimVals.length_eq {env : List R} : ∀ {cl : List (BClaim R)} {vals : List R},
    ClaimVals env cl vals → vals.length = cl.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hs => by rw [List.length_cons, List.length_cons, hs.length_eq]

/-- Claims whose value forms are wires already on `env` have their values there. -/
theorem ClaimVals.map {α : Type} {env : List R} (g : α → BClaim R) (f : α → R) :
    ∀ l : List α, (∀ a ∈ l, Val env (g a).v (f a)) → ClaimVals env (l.map g) (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self) (ClaimVals.map g f l fun b hb => h b (List.mem_cons_of_mem a hb))

/-- The claims `(W c, wire base + c)` for `c < K`, all of whose wires are on `env`. -/
theorem ClaimVals.wires {env : List R} (W : Nat → Nat → R) (base K : Nat) (h : base + K ≤ env.length) :
    ClaimVals env ((List.range K).map fun c => ⟨W c, Lin.at' (base + c)⟩)
      ((List.range K).map fun c => env.getD (base + c) zero) :=
  ClaimVals.map _ _ _ fun c hc => Val.at (by rw [List.mem_range] at hc; omega)

/-- The batch's target has the value `Σ β^i v_i` of the claims' values. -/
theorem bTarget_val (β : R) {env : List R} :
    ∀ {cl : List (BClaim R)} {vals : List R}, ClaimVals env cl vals →
      Val env (bTarget β cl) (Dsig.Spine.rlc β vals)
  | [], [], .nil => Val.const env zero
  | _ :: _, _ :: _, .cons hc hs => hc.plus ((bTarget_val β hs).smul β)

/-- The batched sum over the cube is `Σ β^i` of the claims' true values. -/
theorem bWeight_sum (β : R) (f : Nat → R) (N : Nat) : ∀ cl : List (BClaim R),
    sumTo (fun x => mul (bWeight β cl x) (f x)) N
      = Dsig.Spine.rlc β (cl.map fun c => sumTo (fun x => mul (c.w x) (f x)) N)
  | [] => by
    show sumTo (fun x => mul zero (f x)) N = zero
    rw [sumTo_mul_left, LawfulCommRing.zero_mul]
  | c :: cs => by
    show sumTo (fun x => mul (add (c.w x) (mul β (bWeight β cs x))) (f x)) N
      = add (sumTo (fun x => mul (c.w x) (f x)) N)
          (mul β (Dsig.Spine.rlc β (cs.map fun c => sumTo (fun x => mul (c.w x) (f x)) N)))
    rw [← bWeight_sum β f N cs, ← sumTo_mul_left, ← sumTo_add]
    exact sumTo_congr N fun x _ => by rw [right_distrib, mul_assoc]

/-- The sum-check's summand: one term, the weight times the table. -/
def batchTerms (K f : Nat → R) : List (Term R) := [(one, [Factor.full K, Factor.full f])]

theorem batchTerms_valid (K f : Nat → R) : TermsValid (batchTerms K f) := by
  intro t ht g hg
  simp only [batchTerms, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> exact Factor.full_valid _

theorem batchTerms_deg (K f : Nat → R) : ∀ t ∈ batchTerms K f, ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [batchTerms, List.mem_singleton] at ht
  subst ht
  simp [termDeg, Factor.full]

theorem batchTerms_cube (K f : Nat → R) (N : Nat) :
    cubeSum (batchTerms K f) N = sumTo (fun x => mul (K x) (f x)) (2 ^ N) := by
  unfold cubeSum
  exact sumTo_congr _ fun x _ => by
    show add (mul one (mul (K x) (mul (f x) one))) zero = mul (K x) (f x)
    rw [add_zero, one_mul, mul_one]

theorem batchTerms_mle (K f : Nat → R) (ρ : List R) :
    evalMle (batchTerms K f) ρ = mul (mle K ρ) (mle f ρ) := by
  show add (mul one (mul (mle K ρ) (mul (mle f ρ) one))) zero = _
  rw [add_zero, one_mul, mul_one]

end Batch

/-! ## 2. Bounds -/

section Bounds

variable {R P : Type} [LawfulField R] [DecidableEq R] {Q : P → R → Bool} {msg : Nat → List R → R} {S : List R}

omit [LawfulField R] [DecidableEq R] in
theorem mem_tuples_one {α : Type} {S : List α} {z : List α} (hz : z ∈ tuples S 1) : ∃ r ∈ S, z = [r] := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton] at hz
  obtain ⟨r, hr, _, rfl, rfl⟩ := hz
  exact ⟨r, hr, rfl⟩

/-- **One coin** of which at most `X` values are good for the prover, then a program bounded from
the others. -/
theorem Bound.coin {k : R → VProg R P} {i : Nat} {dr env : List R} {n X Y : Nat} (A : R → Bool)
    (hA : (S.filter A).length ≤ X)
    (h : ∀ r ∈ S, A r = false → Bound Q msg S (k r) i (dr ++ [r]) env n Y) :
    Bound Q msg S (.coin k) i dr env (1 + n) (X + Y) := by
  have hb := Bound.coins (Q := Q) (msg := msg) (S := S) (a := 1) (i := i) (dr := dr) (env := env) (n := n)
    (X := X) (Y := Y) (k := fun z => k (z.headD zero)) (fun z => A (z.headD zero))
    (by
      rw [tuples_one, Nat.pow_one]
      exact Nat.mul_le_mul_right _ hA)
    (fun z hz hAz => by
      obtain ⟨r, hr, rfl⟩ := mem_tuples_one hz
      exact h r hr hAz)
  exact hb

/-- **A batch with a false claim** is accepted, whatever follows it, on at most
`(K - 1 + 2 · free) / |S|` of its coins. `f` is the segment's table over the free variables (the
shared block bound), `hQ` says a returned claim at `pt x` is judged against `f~(x)`, `hv` gives the
claims' values on the wires, and `hfalse` that some value is not its claim's true value
`Σ_x L_i(x) f(x)`. -/
theorem Bound.segBatch (h2 : Char2 R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node 3) {free : Nat} {pt : List R → P}
    {cl : List (BClaim R)} {k : Nat → VProg R P} {i : Nat} {dr env : List R} (f : Nat → R)
    (hQ : ∀ x : List R, x.length = free → ∀ e, Q (pt x) e = true → mle f x = e)
    {vals : List R} (hv : ClaimVals env cl vals)
    (hfalse : vals ≠ cl.map fun c => sumTo (fun x => CommRingOps.mul (c.w x) (f x)) (2 ^ free)) (N : Nat) :
    Bound Q msg S (segBatch node free env.length pt cl k) i dr env (1 + (free + N))
      ((cl.length - 1) + free * 2) := by
  have hlen : vals.length = cl.length := hv.length_eq
  have hA := Dsig.Spine.batch_bad_challenges_le vals
    (cl.map fun c => sumTo (fun x => CommRingOps.mul (c.w x) (f x)) (2 ^ free)) (by rw [List.length_map, hlen]) hfalse S hS
  rw [hlen] at hA
  refine Bound.coin _ hA fun β _ hβ => ?_
  have hne : Dsig.Spine.rlc β vals ≠ cubeSum (batchTerms (bWeight β cl) f) free := by
    rw [batchTerms_cube, bWeight_sum]
    intro h
    rw [h] at hβ
    exact absurd hβ (by simp)
  have hb := Bound.rounds (Q := Q) (msg := msg) h2 hS node h0 h1 (deg := 2) (v := free) (by decide) hnd
    (i := i) (dr := dr ++ [β]) (bTarget_val β hv) (batchTerms (bWeight β cl) f)
    (batchTerms_valid _ _) (batchTerms_deg _ _) hne (n := N) (X := 0)
    (k := fun n' x red => .recv (.check (red.plus ((Lin.at' n').smul (mle (bWeight β cl) x)))
      (.claim (pt x) (Lin.at' n') (k (n' + 1)))))
    (fun ρ hρ ext f' c' _ hf' hc' => Bound.refused fun us => by
      have hρl : ρ.length = free := tuples_length S free ρ hρ
      let e := msg (i + 2 * free) (dr ++ [β] ++ ρ)
      have hat : Val (env ++ ext ++ [e]) (Lin.at' (env ++ ext).length) e := by
        have := Val.at (env := env ++ ext ++ [e]) (i := (env ++ ext).length) (by simp)
        simpa [List.getD_eq_getElem?_getD] using this
      have hck := (hf'.ext [e]).plus (hat.smul (mle (bWeight β cl) ρ))
      show (decide _ && (Q (pt ρ) _ && _)) = false
      rw [hck.here, hat.here]
      by_cases hz : add c' (CommRingOps.mul (mle (bWeight β cl) ρ) e) = zero
      · by_cases hq : Q (pt ρ) e = true
        · exfalso
          apply hc'
          rw [batchTerms_mle, hQ ρ hρl e hq]
          calc c' = add (add c' (CommRingOps.mul (mle (bWeight β cl) ρ) e)) (CommRingOps.mul (mle (bWeight β cl) ρ) e) := by
                rw [add_assoc, add_self_char2 h2, add_zero]
            _ = _ := by rw [hz, zero_add]
        · rw [Bool.eq_false_iff.mpr hq]; simp
      · simp [hz])
  simpa only [Nat.add_zero] using hb

/-- **A batch passes its continuation's bound on**: whatever its claims, the batch and its
continuation `k` are accepted on at most the share of the coins that `k` is accepted on from every
state after the batch. -/
theorem Bound.segBatch_any (h2 : Char2 R) (node : Nat → R) {free : Nat} {pt : List R → P}
    {cl : List (BClaim R)} {k : Nat → VProg R P} {i : Nat} {dr env : List R} {vals : List R}
    (hv : ClaimVals env cl vals) {N Y : Nat}
    (h : ∀ i' dr' ext, Bound Q msg S (k (env ++ ext).length) i' dr' (env ++ ext) N Y) :
    Bound Q msg S (HiddenRun.segBatch node free env.length pt cl k) i dr env (1 + (free + N)) Y := by
  have hb := Bound.coin (Q := Q) (msg := msg) (S := S) (i := i) (dr := dr) (env := env) (n := free + N)
    (X := 0) (Y := Y) (fun _ => false) (by simp) (fun β _ _ =>
      Bound.rounds_any (Q := Q) (msg := msg) h2 node (deg := 2) (v := free) (by decide) (bTarget_val β hv)
        (k := fun n' x red => .recv (.check (red.plus ((Lin.at' n').smul (mle (bWeight β cl) x)))
          (.claim (pt x) (Lin.at' n') (k (n' + 1)))))
        (fun ρ _ ext f' c' _ _ => Bound.recvs (s := 1) (Bound.check fun _ => Bound.claim fun _ => by
          have := h (i + 2 * free + 1) (dr ++ [β] ++ ρ) (ext ++ [msg (i + 2 * free + 0) (dr ++ [β] ++ ρ)])
          simpa [List.append_assoc, Nat.add_assoc] using this)))
  rw [Nat.zero_add] at hb
  exact hb

end Bounds

#assert_std_axioms ClaimVals.map ClaimVals.wires Bound.segBatch_any ClaimVals.length_eq bTarget_val bWeight_sum batchTerms_cube batchTerms_mle Bound.coin Bound.segBatch

end Dsig.Crypto.HiddenRun
