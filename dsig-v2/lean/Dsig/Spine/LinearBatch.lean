/-
# `Dsig.Spine.LinearBatch` — linear claims with any weight, reduced to one point

The slab's one table-wide linear reduction (design: `~/.dww-xbus/fuse/design.md`). A coprocessor
ends in *linear claims* `⟨m, w⟩ = Σ_x m(x) w(x) = v` on the committed table `m`, `w` a weight on
the cube whose extension its receiver can evaluate at a point. The claim batch
(`crates/dsig-slab/src/claim_batch.rs`) combines them with coefficients drawn after every claim is
bound, runs one degree-2 sum-check of `Σ_x m(x) K(x)` and ends at a point `ρ` where the prover sends
`e` (its claim `m~(ρ) = e`, which goes to the opening) and the verifier checks the last round
against `K~(ρ) · e`.

`ClaimBatch.claim_batch_sound` is the case of product-form weights batched by powers of one `η`.
Here the weight is any function and the batching coefficients are any coefficient map of the
coins; the receiver takes the batched weight's value `wv g ρ` as an INPUT (what a compiled
receiver is handed by the families' evaluators, and what a verified leaf records), and the one
hypothesis tying it to the claims is `hwv`: at every coin, `wv` is the batch of the weights'
extensions.

* `comb c xs = Σ_i c(i) xs_i`, the batch of a list by coefficients `c`.
* `linear_batch_sound`: if some claim is false, the coin pairs `(g, ρ)` on which the receiver
  accepts and the reduced claim is true are at most `(B |S| + |C| · 2n) · |S|^n / |S|` of the
  `|C| · |S|^n`, where at most `B` of the batching coins `C` hide a nonzero difference (`hbat`).
* `hbat` for powers of one `η` (`B = K - 1`): `powers_bat` (from `batch_bad_challenges_le`); for
  `eq(g, i)` over `b` coins, `K ≤ 2^b` (`B = b |S|^(b-1)` of `|S|^b`, degree one in each coin):
  `eq_bat` (from `mle_zero_count`).
* `linear_batch_sound_evals`: the same with per-claim evaluators `ev` and `hev : mle ρ w = ev ρ`;
  `claim_batch_sound_of_linear` recovers `ClaimBatch.claim_batch_sound` (product weights,
  `hev` from `mle_weightCube`).
* `LinCoprocessor`, `linear_spine_sound`: `spine_sound` over linear claims: a failed relation whose
  contract holds leaves a false linear claim, and the batch carries it.
-/
import Dsig.Spine.ClaimBatch

namespace Dsig.Spine.LinearBatch

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Crypto.RingSwitchSubfield
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## Linear claims with any weight -/

/-- A linear claim: the weight on the cube and the claimed value of `⟨m, w⟩`. -/
structure WClaim (R : Type) where
  w : List Bool → R
  v : R

/-- `⟨m, w⟩ = Σ_{y < 2^n} m(y) w(y)`, `y` read as `n` little-endian bits. -/
def ip [LawfulIntegralDomain R] (n : Nat) (m w : List Bool → R) : R :=
  rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) (w (lsbBits n y)))

/-- A linear claim is true of `m`. -/
def WClaim.Holds [LawfulIntegralDomain R] (n : Nat) (m : List Bool → R) (c : WClaim R) : Prop := ip n m c.w = c.v

/-- `Σ_i c(i) xs_i`. -/
def comb [CommRingOps R] (c : Nat → R) : List R → R
  | [] => zero
  | x :: xs => add (mul (c 0) x) (comb (fun i => c (i + 1)) xs)

/-- `η^i`. -/
def pw [CommRingOps R] (η : R) : Nat → R
  | 0 => one
  | i + 1 => mul η (pw η i)

section Lawful

variable [LawfulIntegralDomain R]

theorem comb_mul_left (a : R) : ∀ (c : Nat → R) (xs : List R),
    comb (fun i => mul a (c i)) xs = mul a (comb c xs)
  | _, [] => (LawfulCommRing.mul_zero a).symm
  | c, x :: xs => by
    show add (mul (mul a (c 0)) x) (comb (fun i => mul a (c (i + 1))) xs) = _
    rw [comb_mul_left a (fun i => c (i + 1)) xs]
    show _ = mul a (add (mul (c 0) x) (comb (fun i => c (i + 1)) xs))
    field_alg

/-- Batching by `pw η` is `rlc η`. -/
theorem comb_pw (η : R) : ∀ xs : List R, comb (pw η) xs = rlc η xs
  | [] => rfl
  | x :: xs => by
    have h := comb_mul_left η (pw η) xs
    show add (mul one x) (comb (fun i => mul η (pw η i)) xs) = UniPoly.evalCoeffs (x :: xs) η
    rw [h, comb_pw η xs]
    show _ = add x (mul η (UniPoly.evalCoeffs xs η))
    unfold rlc
    field_alg

/-- A sum of batches is the batch of the sums. -/
theorem rsum_comb (c : Nat → R) (N : Nat) :
    ∀ (fs : List (Nat → R)), rsum N (fun y => comb c (fs.map fun f => f y)) = comb c (fs.map fun f => rsum N f)
  | [] => rsum_zero_fn N
  | f :: fs => by
    simp only [List.map_cons, comb]
    rw [rsum_add_fn, rsum_mul_left, rsum_comb (fun i => c (i + 1)) N fs]

/-- The extension of a batch is the batch of the extensions. -/
theorem mle_comb (c : Nat → R) (ρ : List R) :
    ∀ (fs : List (List Bool → R)), mle ρ (fun bs => comb c (fs.map fun f => f bs)) = comb c (fs.map fun f => mle ρ f)
  | [] => mle_zero_fn ρ
  | f :: fs => by
    simp only [List.map_cons, comb]
    rw [mle_add_fn, mle_mul_left_fn, mle_comb (fun i => c (i + 1)) ρ fs]

/-- The batched weight on the cube. -/
def bWeight (c : Nat → R) (claims : List (WClaim R)) (bs : List Bool) : R :=
  comb c (claims.map fun cl => cl.w bs)

/-- **The batched sum is the batch of the true values.** -/
theorem bsum_eq_comb (n : Nat) (m : List Bool → R) (c : Nat → R) (claims : List (WClaim R)) :
    rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) (bWeight c claims (lsbBits n y)))
      = comb c (claims.map fun cl => ip n m cl.w) := by
  have hpt : ∀ y, mul (m (lsbBits n y)) (bWeight c claims (lsbBits n y))
      = comb c ((claims.map fun cl => fun y => mul (m (lsbBits n y)) (cl.w (lsbBits n y))).map fun f => f y) := by
    intro y
    unfold bWeight
    rw [← comb_mul_left, List.map_map]
    show comb (fun i => mul (m (lsbBits n y)) (c i)) (claims.map fun cl => cl.w (lsbBits n y)) = _
    have key : ∀ (c : Nat → R) (L : List (WClaim R)),
        comb (fun i => mul (m (lsbBits n y)) (c i)) (L.map fun cl => cl.w (lsbBits n y))
          = comb c (L.map ((fun f => f y) ∘ fun cl y => mul (m (lsbBits n y)) (cl.w (lsbBits n y)))) := by
      intro c L
      induction L generalizing c with
      | nil => rfl
      | cons cl L ih =>
        simp only [List.map_cons, comb, Function.comp]
        rw [ih (fun i => c (i + 1))]
        field_alg
    exact key c claims
  rw [rsum_congr (2 ^ n) _ _ (fun y _ => hpt y), rsum_comb, List.map_map]
  congr 1

/-- The batched weight's extension is the batch of the weights' extensions. -/
theorem mle_bWeight (c : Nat → R) (claims : List (WClaim R)) (ρ : List R) :
    mle ρ (bWeight c claims) = comb c (claims.map fun cl => mle ρ cl.w) := by
  have h := mle_comb c ρ (claims.map fun cl => cl.w)
  simp only [List.map_map] at h
  exact h

end Lawful

/-! ## Soundness -/

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The batch receiver at coins `(g, ρ)`, handed the batched weight's value `wv g ρ`: the
sum-check run from the batch of the claimed values (prover strategy `P g`) passes every round and
ends at `wv g ρ · e g ρ`, `e g ρ` the reduced value the prover sends (the opening's claim). -/
def accepts {C : Type} (coef : C → Nat → R) (claims : List (WClaim R)) (P : C → List R → UniPoly R)
    (e : C → List R → R) (wv : C → List R → R) (g : C) (ρ : List R) : Bool :=
  match scRun (P g) (fun _ => 2) [] (comb (coef g) (claims.map fun c => c.v)) ρ with
  | some x => decide (x = mul (wv g ρ) (e g ρ))
  | none => false

/-- **Soundness of the linear batch.** `C` the batching coins, `S` the sum-check's challenges.
If some linear claim is false, the coin pairs `(g, ρ)` on which the receiver accepts and the
reduced claim `m~(ρ) = e g ρ` is true are at most `(B |S| + |C| · 2n) · |S|^n / |S|`.
Hypotheses: `hS` (no repeated challenge), `hbat` (for any two different value lists of the claims'
length, at most `B` coins batch them to the same value; `powers_bat` gives `B = K - 1` for powers of
one coin), `hwv` (the value the receiver is handed is the batch of the weights' extensions at
every coin and point it runs on; each family's evaluator lemma gives it), and `hfalse`. The prover
strategy `P` and the reduced values `e` are arbitrary. -/
theorem linear_batch_sound {C : Type} (Cs : List C) (S : List R) (hS : S.Nodup) (n : Nat)
    (m : List Bool → R) (claims : List (WClaim R)) (coef : C → Nat → R) (B : Nat)
    (hbat : ∀ (a b : List R), a.length = claims.length → b.length = claims.length → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (wv : C → List R → R)
    (hwv : ∀ g ∈ Cs, ∀ ρ ∈ tuples S n, wv g ρ = comb (coef g) (claims.map fun cl => mle ρ cl.w))
    (hfalse : ∃ c ∈ claims, ¬ c.Holds n m)
    (P : C → List R → UniPoly R) (e : C → List R → R) :
    ((coinPairs Cs (tuples S n)).filter
        (fun p => accepts coef claims P e wv p.1 p.2 && decide (mle p.2 m = e p.1 p.2))).length * S.length
      ≤ (B * S.length + Cs.length * (n * 2)) * S.length ^ n := by
  have hne : (claims.map fun c => ip n m c.w) ≠ (claims.map fun c => c.v) := by
    intro heq
    obtain ⟨c, hc, hbad⟩ := hfalse
    exact hbad (List.map_inj_left.mp heq c hc)
  have h1 := hbat (claims.map fun c => ip n m c.w) (claims.map fun c => c.v) (by simp) (by simp) hne
  have h := two_stage_weighted_le Cs (tuples S n)
    (fun g => decide (comb (coef g) (claims.map fun c => ip n m c.w) = comb (coef g) (claims.map fun c => c.v)))
    (fun p => accepts coef claims P e wv p.1 p.2 && decide (mle p.2 m = e p.1 p.2))
    B (n * 2) S.length h1 (fun g hg hgood => by
      have hclaim : comb (coef g) (claims.map fun c => c.v)
          ≠ sumTo (fun y => mul (bWeight (coef g) claims (lsbBits n y)) (m (lsbBits n y))) (2 ^ n) := by
        rw [← rsum_eq_sumTo]
        rw [rsum_congr (2 ^ n) _ (fun y => mul (m (lsbBits n y)) (bWeight (coef g) claims (lsbBits n y)))
          (fun y _ => mul_comm _ _), bsum_eq_comb]
        intro h
        rw [h] at hgood
        exact absurd hgood (by simp)
      have hsc := HonestRounds.honest_sumcheck_sound S hS n
        (fun y => bWeight (coef g) claims (lsbBits n y)) (fun y => m (lsbBits n y)) (P g)
        (comb (coef g) (claims.map fun c => c.v)) hclaim
      rw [Nat.mul_comm 2 n] at hsc
      refine Nat.le_trans (Nat.mul_le_mul_right S.length (length_filter_mono (tuples S n) _ _
        (fun ρ hρ hacc => ?_))) (by rw [length_tuples_eq]; exact hsc)
      have hρl := mem_tuples_length S n ρ hρ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨hacc, htrue⟩ := hacc
      unfold accepts at hacc
      split at hacc
      · rename_i x hrun
        have hx := of_decide_eq_true hacc
        apply decide_eq_true
        rw [hrun, hx, hwv g hg ρ hρ, ← hρl, ← mle_eq_twist, ← mle_eq_twist, mle_bWeight, htrue]
      · exact absurd hacc (by decide))
  rw [length_tuples_eq] at h
  exact h

/-- **Powers of one coin batch with at most `K - 1` bad coins** (`batch_bad_challenges_le`). -/
theorem powers_bat (S : List R) (hS : S.Nodup) (K : Nat) :
    ∀ (a b : List R), a.length = K → b.length = K → a ≠ b →
      (S.filter fun η => decide (comb (pw η) a = comb (pw η) b)).length ≤ K - 1 := by
  intro a b ha hb hne
  have h := batch_bad_challenges_le b a (by rw [ha, hb]) (fun h => hne h.symm) S hS
  rw [hb] at h
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 1
  exact List.filter_congr fun η _ => by rw [comb_pw, comb_pw]

/-- **The batch with per-claim evaluators.** Each claim carries the receiver's evaluator `ev` of
its weight; `hev` (the evaluator is the weight's extension at every point of `n` coordinates) is
what each family's lemma discharges; the handed value is `comb (coef g) (evs at ρ)`. -/
theorem linear_batch_sound_evals {C : Type} (Cs : List C) (S : List R) (hS : S.Nodup) (n : Nat)
    (m : List Bool → R) (claims : List (WClaim R × (List R → R))) (coef : C → Nat → R) (B : Nat)
    (hbat : ∀ (a b : List R), a.length = claims.length → b.length = claims.length → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (hev : ∀ c ∈ claims, ∀ ρ : List R, ρ.length = n → mle ρ c.1.w = c.2 ρ)
    (hfalse : ∃ c ∈ claims, ¬ c.1.Holds n m)
    (P : C → List R → UniPoly R) (e : C → List R → R) :
    ((coinPairs Cs (tuples S n)).filter
        (fun p => accepts coef (claims.map Prod.fst) P e
          (fun g ρ => comb (coef g) (claims.map fun c => c.2 ρ)) p.1 p.2
          && decide (mle p.2 m = e p.1 p.2))).length * S.length
      ≤ (B * S.length + Cs.length * (n * 2)) * S.length ^ n := by
  refine linear_batch_sound Cs S hS n m (claims.map Prod.fst) coef B
    (fun a b ha hb => hbat a b (by simpa using ha) (by simpa using hb)) _ (fun g _ ρ hρ => ?_)
    (by
      obtain ⟨c, hc, hb⟩ := hfalse
      exact ⟨c.1, List.mem_map.mpr ⟨c, hc, rfl⟩, hb⟩) P e
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun c hc => (hev c hc ρ (mem_tuples_length S n ρ hρ)).symm

/-! ## Today's claim batch is the instance at product weights and powers of one coin -/

/-- A product-form linear claim as a linear claim with its evaluator. -/
def ofLin (c : LinClaim R) : WClaim R × (List R → R) := (⟨termsCube c.1, c.2⟩, fun ρ => termsPt c.1 ρ)

omit [DecidableEq R] in
theorem ofLin_holds (n : Nat) (m : List Bool → R) (c : LinClaim R) (hlen : ∀ t ∈ c.1, t.2.length = n) :
    (ofLin c).1.Holds n m ↔ c.Holds m := by
  unfold WClaim.Holds LinClaim.Holds ofLin ip
  rw [termsVal_eq_rsum n m c.1 hlen]

/-- **`ClaimBatch.claim_batch_sound` from `linear_batch_sound`**: product weights (`hev` from
`mle_termsCube`), powers of one coin (`powers_bat`), and the receiver's weight `weightAt`. -/
theorem claim_batch_sound_of_linear (S : List R) (hS : S.Nodup) (n : Nat) (m : List Bool → R)
    (claims : List (LinClaim R)) (hlen : ∀ c ∈ claims, ∀ t ∈ c.1, t.2.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds m)
    (P : R → List R → UniPoly R) (e : R → List R → R) :
    ((coinPairs S (tuples S n)).filter
        (fun p => batchAccepts claims P e p.1 p.2 && decide (mle p.2 m = e p.1 p.2))).length * S.length
      ≤ ((claims.length - 1) * S.length + S.length * (n * 2)) * S.length ^ n := by
  have h := linear_batch_sound_evals S S hS n m (claims.map ofLin) pw (claims.length - 1)
    (fun a b ha hb => by
      rw [List.length_map] at ha hb
      exact powers_bat S hS claims.length a b ha hb)
    (fun c hc ρ hρ => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact mle_termsCube ρ c'.1 (fun t ht => by rw [hlen c' hc' t ht, hρ]))
    (by
      obtain ⟨c, hc, hb⟩ := hfalse
      refine ⟨ofLin c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
      rwa [ofLin_holds n m c (hlen c hc)])
    P e
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 2
  refine List.filter_congr fun p _ => ?_
  congr 1
  unfold accepts batchAccepts
  have hv : comb (pw p.1) ((claims.map ofLin).map Prod.fst |>.map fun c => c.v) = rlc p.1 (claims.map fun c => c.2) := by
    rw [comb_pw]; simp [List.map_map]; rfl
  have hw : comb (pw p.1) ((claims.map ofLin).map fun c => c.2 p.2) = weightAt p.1 claims p.2 := by
    rw [comb_pw]; simp [List.map_map, weightAt]; rfl
  simp only [hv, hw]
  rfl

/-! ## The spine over linear claims -/

/-- A coprocessor, as the spine sees it: the linear claims its receiver returned and the relation
it is for. A point claim `m~(z) = v` is the linear claim `(eqCube z, v)` (`wval_eqPairs`). -/
structure LinCoprocessor (R : Type) where
  claims : List (WClaim R × (List R → R))
  relation : Prop

def allLin (cops : List (LinCoprocessor R)) : List (WClaim R × (List R → R)) := cops.flatMap (·.claims)

/-- **The spine over linear claims.** Each coprocessor's relation follows from its own linear
claims being true of `m` (`contract`); every evaluator is its weight's extension (`hev`). If some
relation fails, the batch of all the coprocessors' claims accepts with a true reduced claim on at
most `(B |S| + |C| · 2n) · |S|^n / |S|` of its coin pairs. -/
theorem linear_spine_sound {C : Type} (Cs : List C) (S : List R) (hS : S.Nodup) (n : Nat)
    (m : List Bool → R) (cops : List (LinCoprocessor R))
    (contract : ∀ c ∈ cops, (∀ cl ∈ c.claims, cl.1.Holds n m) → c.relation)
    (failed : ∃ c ∈ cops, ¬ c.relation)
    (coef : C → Nat → R) (B : Nat)
    (hbat : ∀ (a b : List R), a.length = (allLin cops).length → b.length = (allLin cops).length → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (hev : ∀ c ∈ allLin cops, ∀ ρ : List R, ρ.length = n → mle ρ c.1.w = c.2 ρ)
    (P : C → List R → UniPoly R) (e : C → List R → R) :
    ((coinPairs Cs (tuples S n)).filter
        (fun p => accepts coef ((allLin cops).map Prod.fst) P e
          (fun g ρ => comb (coef g) ((allLin cops).map fun c => c.2 ρ)) p.1 p.2
          && decide (mle p.2 m = e p.1 p.2))).length * S.length
      ≤ (B * S.length + Cs.length * (n * 2)) * S.length ^ n := by
  refine linear_batch_sound_evals Cs S hS n m (allLin cops) coef B hbat hev ?_ P e
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨c, hc, hrel⟩ := failed
  apply hrel
  apply contract c hc
  intro cl hcl
  exact Classical.byContradiction fun hn => hno ⟨cl, List.mem_flatMap.mpr ⟨c, hc, hcl⟩, hn⟩

/-! ## Batching by `eq(g, i)`: degree one in each coin

Batching `K ≤ 2^b` claims by the coefficients `eq(g, i)` of `b` coins (instead of `η^i`) keeps the
batched weight multilinear in the coins (a verified leaf bounds every coin's degree), and a
nonzero difference survives on at most `b · |S|^(b-1)` of the `|S|^b` coin tuples
(`mle_zero_count`): `(log2 K) / |S|` instead of `(K - 1) / |S|`. -/

/-- The table of a list, zero past its end. -/
def tab (a : List R) [CommRingOps R] : Nat → R := fun j => a.getD j zero

/-- `eq(g, i)`: the extension at `g` of the table that is one at `i`. -/
def coefEq [LawfulCommRing R] (g : List R) (i : Nat) : R := Twist.mle (fun j => if j = i then one else zero) g

omit [DecidableEq R] in
theorem foldAll_comb (c : Nat → R) : ∀ (rs : List R) (fs : List (Nat → R)) (j : Nat),
    foldAll (fun x => comb c (fs.map fun f => f x)) rs j = comb c (fs.map fun f => foldAll f rs j)
  | [], _, _ => rfl
  | r :: rs, fs, j => by
    have hlow : foldLow (fun x => comb c (fs.map fun f => f x)) r
        = fun x => comb c ((fs.map fun f => foldLow f r) |>.map fun f => f x) := by
      funext x
      simp only [List.map_map]
      show add _ (mul r (sub _ _)) = _
      have key : ∀ (c : Nat → R) (L : List (Nat → R)),
          add (comb c (L.map fun f => f (2 * x)))
            (mul r (sub (comb c (L.map fun f => f (2 * x + 1))) (comb c (L.map fun f => f (2 * x)))))
          = comb c (L.map ((fun f => f x) ∘ fun f => foldLow f r)) := by
        intro c L
        induction L generalizing c with
        | nil => show add zero (mul r (sub zero zero)) = zero; field_alg
        | cons f L ih =>
          simp only [List.map_cons, comb, Function.comp]
          rw [← ih (fun i => c (i + 1))]
          show _ = add (mul (c 0) (add (f (2 * x)) (mul r (sub (f (2 * x + 1)) (f (2 * x)))))) _
          field_alg
      exact key c fs
    show foldAll (foldLow (fun x => comb c (fs.map fun f => f x)) r) rs j = _
    rw [hlow, foldAll_comb c rs (fs.map fun f => foldLow f r) j, List.map_map]
    rfl

omit [DecidableEq R] in
/-- The batch by `eq(g, ·)` of a list is the extension of its table at `g`. -/
theorem comb_coefEq (g : List R) (a : List R) : comb (coefEq g) a = Twist.mle (tab a) g := by
  have hgen : ∀ (a : List R) (k j : Nat),
      comb (fun i => if j = i + k then one else zero) a = if k ≤ j then tab a (j - k) else zero := by
    intro a
    induction a with
    | nil => intro k j; show zero = _; split <;> rfl
    | cons x xs ih =>
      intro k j
      show add (mul (if j = 0 + k then one else zero) x) (comb (fun i => if j = i + 1 + k then one else zero) xs) = _
      have hsh : (fun i => if j = i + 1 + k then one else (zero : R)) = fun i => if j = i + (k + 1) then one else zero := by
        funext i
        rw [show i + 1 + k = i + (k + 1) by omega]
      rw [hsh, ih (k + 1)]
      by_cases hjk : j = k
      · subst hjk
        simp only [Nat.zero_add, ↓reduceIte, show ¬ (j + 1 ≤ j) from by omega,
          Nat.le_refl, Nat.sub_self]
        show add (mul one x) zero = x
        field_alg
      · by_cases hlt : k < j
        · simp only [show ¬ (j = 0 + k) from by omega, ↓reduceIte, show k + 1 ≤ j from hlt,
            show k ≤ j from Nat.le_of_lt hlt]
          have : j - k = (j - (k + 1)) + 1 := by omega
          rw [this]
          show add (mul zero x) (tab xs (j - (k + 1))) = (x :: xs).getD (j - (k + 1) + 1) zero
          rw [List.getD_cons_succ]
          field_alg
        · simp only [show ¬ (j = 0 + k) from by omega, ↓reduceIte, show ¬ (k + 1 ≤ j) from by omega,
            show ¬ (k ≤ j) from by omega]
          show add (mul zero x) zero = zero
          field_alg
  have hind : ∀ (a : List R) (j : Nat), comb (fun i => if j = i then one else zero) a = tab a j := by
    intro a j
    have h := hgen a 0 j
    simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
    exact h
  unfold coefEq Twist.mle
  -- `comb (fun i => mle e_i g) a = mle (fun j => comb (fun i => e_i j) a) g`, by linearity in `a`.
  have lin : ∀ (a : List R) (c₀ : Nat → Nat → R),
      comb (fun i => foldAll (c₀ i) g 0) a = foldAll (fun j => comb (fun i => c₀ i j) a) g 0 := by
    intro a
    induction a with
    | nil =>
      intro c₀
      show zero = foldAll (fun _ => zero) g 0
      have := foldAll_comb (fun _ => zero) g [] 0
      simpa [comb] using this.symm
    | cons x xs ih =>
      intro c₀
      show add (mul (foldAll (c₀ 0) g 0) x) (comb (fun i => foldAll (c₀ (i + 1)) g 0) xs) = _
      rw [ih (fun i => c₀ (i + 1))]
      have h2 := foldAll_comb (fun i => if i = 0 then x else one) g
        [c₀ 0, fun j => comb (fun i => c₀ (i + 1) j) xs] 0
      simp only [List.map_cons, List.map_nil, comb, ↓reduceIte, show (1 : Nat) ≠ 0 from by omega] at h2
      have h3 : (fun j => comb (fun i => c₀ i j) (x :: xs))
          = fun j => add (mul x (c₀ 0 j)) (add (mul one (comb (fun i => c₀ (i + 1) j) xs)) zero) := by
        funext j
        show add (mul (c₀ 0 j) x) (comb (fun i => c₀ (i + 1) j) xs) = _
        field_alg
      rw [h3, h2]
      field_alg
  rw [lin a (fun i j => if j = i then one else zero)]
  congr 1
  funext j
  exact hind a j

/-- **`eq` batching**: `K ≤ 2^b` claims, coins in `S^b`, at most `b |S|^(b-1)` bad coin tuples. -/
theorem eq_bat (S : List R) (hS : S.Nodup) (b K : Nat) (hK : K ≤ 2 ^ b) (hpos : 0 < S.length) :
    ∀ (a a' : List R), a.length = K → a'.length = K → a ≠ a' →
      ((tuples S b).filter fun g => decide (comb (coefEq g) a = comb (coefEq g) a')).length
        ≤ b * S.length ^ (b - 1) := by
  intro a a' ha ha' hne
  have hdiff : ∃ x, x < 2 ^ b ∧ sub (tab a x) (tab a' x) ≠ zero := by
    have : ∃ x, x < K ∧ tab a x ≠ tab a' x := by
      refine Classical.byContradiction fun hno => hne ?_
      apply List.ext_getElem (by rw [ha, ha'])
      intro x hx hx'
      have hxK : x < K := ha ▸ hx
      have := Classical.not_not.mp (fun h => hno ⟨x, hxK, h⟩)
      unfold tab at this
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some] at this
    obtain ⟨x, hx, hne'⟩ := this
    exact ⟨x, Nat.lt_of_lt_of_le hx hK, fun h => hne' (eq_of_sub_eq_zero h)⟩
  have hz := mle_zero_count S hS (fun x => sub (tab a x) (tab a' x)) b hdiff
  have hsub : ∀ g : List R, Twist.mle (fun x => sub (tab a x) (tab a' x)) g
      = sub (Twist.mle (tab a) g) (Twist.mle (tab a') g) := by
    intro g
    have h := foldAll_comb (fun i => if i = 0 then one else neg one) g [tab a, tab a'] 0
    simp only [List.map_cons, List.map_nil, comb, ↓reduceIte, show (1 : Nat) ≠ 0 from by omega] at h
    unfold Twist.mle
    have hf : (fun x => sub (tab a x) (tab a' x))
        = fun x => add (mul one (tab a x)) (add (mul (neg one) (tab a' x)) zero) := by
      funext x
      rw [sub_eq_add_neg]
      field_alg
    rw [hf, h, sub_eq_add_neg]
    field_alg
  have hfilt : ((tuples S b).filter fun g => decide (comb (coefEq g) a = comb (coefEq g) a'))
      = (tuples S b).filter fun g => decide (Twist.mle (fun x => sub (tab a x) (tab a' x)) g = zero) := by
    refine List.filter_congr fun g _ => decide_eq_decide.mpr ?_
    rw [comb_coefEq, comb_coefEq, hsub, LawfulIntegralDomain.sub_eq_zero_iff]
  rw [hfilt]
  cases b with
  | zero =>
    have h0 : ((tuples S 0).filter fun g => decide (Twist.mle (fun x => sub (tab a x) (tab a' x)) g = zero)).length
        * S.length ≤ 0 * S.length := by
      rw [Nat.zero_mul]; simpa using hz
    exact Nat.le_trans (Nat.le_of_mul_le_mul_right h0 hpos) (Nat.le_of_eq (Nat.zero_mul _).symm)
  | succ b' =>
    rw [Nat.add_sub_cancel]
    have : (S.length ^ (b' + 1)) = S.length ^ b' * S.length := Nat.pow_succ _ _
    rw [this, ← Nat.mul_assoc] at hz
    exact Nat.le_of_mul_le_mul_right hz hpos

end Sound

end Dsig.Spine.LinearBatch
