import Dsig.Spine.Batch
import Dsig.Piop.Ext5Field
import Dsig.BinField.BinExt

/-!
# `Dsig.Crypto.OuterWrap` — the parity bridge and the composition of the outer wrap

`crates/dsig-compress` commits a bit table as a lattice commitment over `Fp61` and has to answer
claims about its multilinear extension over `GF(2^320)`. This file is about the two algebraic
stages between the inner protocol and the lattice opening.

1. **Counts and parities** (§1–§2). Coordinate `t` of a `GF(2)`-linear combination
   `⊕_u b_u · α_u` of bit vectors is the parity of the integer
   `#{u : b_u = 1 ∧ α_u[t] = 1}` (`xorComb_coord`, `parity_of_count`). An equation between that
   integer and a claimed count that holds modulo `q` holds over the integers when the table is
   shorter than `q` and the count is below `q` (`count_eq_of_mod_eq`). Together:
   `bridge_parities`.
2. **The linear form** (§3–§4). Over any commutative ring, the weight vector
   `W = Σ_i η^i · row_i` (`wvec`) satisfies `⟨W, b⟩ = Σ_i η^i ⟨row_i, b⟩` (`rdot_wvec`), and for
   bit rows and a bit table the inner products are the casts of the integer counts
   (`rdot_bits`). So the one linear form the lattice opening proves is the combination by powers
   of `η` of all the integer equations (`form_eq_rlc`).
3. **Bridge soundness** (§5). `bridge_bad_challenges_le`: in an integral domain into which the
   naturals below `q` embed injectively, if the claimed counts are not the true counts, the
   linear form holds for at most `K - 1` of any distinct challenges, `K` the number of
   equations. `bridge_sound`: for every other challenge the claimed parities are the coordinates
   of the true linear combinations.
4. **Composition** (§6–§7). `two_stage_bad_le` adds the errors of two stages whose second bad
   set may depend on the first challenge. `wrap_sound` is the bridge composed with a contract for
   the inner protocol; `wrap_two_stage_sound` adds the batching of several claims by powers of
   `γ` (`Dsig.Spine.batch_bad_challenges_le`) in front of it, with the bridge's rows and counts
   depending on `γ` and on the history `ρ` between the two challenges: if the relation fails, the
   fraction of triples `(γ, ρ, η)` that let both stages pass is at most
   `(K_b - 1) / |S₁| + (K - 1) / |S₂|`.

## What is assumed and not proved here

* **The outer extractor.** That an accepted `OuterLab71` / `LaBRADOR` opening yields a bit table,
  fixed before the challenges, of which the linear form is true (knowledge soundness and
  binding of the lattice layer) is not proved in Lean. `wrap_end_to_end_sound` (§10) takes it as
  the explicit hypothesis `extractor`, with its error `eOpen` added to the bound, and states the
  conclusion about the extracted table.
* **The inner contract.** `inner` in `wrap_sound`, and `inner` and `link` in
  `wrap_two_stage_sound`, are hypotheses: that true claims on the table imply the relation
  (`Keccak-GKR` and wiring), and that the verifier's `GF(2^320)` check on the true parities
  implies the batched identity (the degree-2 sumcheck of `batch.rs`, taken without its own error
  term `2n / 2^320`).
* **The fields.** The bounds are for any `LawfulIntegralDomain` with the injectivity hypothesis
  `hchar`. The implementation draws `γ` from `GF(2^320)` and `η` from `Ext5`; both instances are
  constructed (`Dsig.BinField.BinExt`, `Dsig.Piop.Ext5Field`, which proves `X^5 - X - 5`
  irreducible over `Fp61`). `hchar` is needed only for the bridge's field `R` and holds for `Ext5`
  at `q = p61` (`castNat_ext5_inj`, §9); it is false for `GF(2^320)`, which has characteristic 2
  and needs only the domain property.
  `wrap_end_to_end_sound_shipped` (§10) is the composition at those two fields.

`theorem`s: `falsifier_parity_only_verifier_accepts_a_false_claim`,
`falsifier_count_equation_wraps_below_the_table_length`, `falsifier_non_boolean_column_breaks_the_count`,
and `falsifier_without_the_extractor_every_triple_can_be_accepted`, which instantiates
`wrap_end_to_end_sound` to show its `extractor` hypothesis is load-bearing.
-/

namespace Dsig.Crypto.OuterWrap

open Dsig.Piop Dsig.Category Dsig.Spine CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Counts and parities -/

def b2n : Bool → Nat
  | false => 0
  | true => 1

/-- Boolean inner product over `Nat`. -/
def natBitDot : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | e :: es, b :: bs => b2n (e && b) + natBitDot es bs

/-- Boolean inner product over `GF(2)`. -/
def gf2BitDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | e :: es, b :: bs => xor (e && b) (gf2BitDot es bs)

theorem natBitDot_le_length : ∀ (es bs : List Bool), natBitDot es bs ≤ es.length
  | [], _ => Nat.zero_le 0
  | _ :: es, [] => Nat.zero_le (es.length + 1)
  | e :: es, b :: bs => by
    simp only [natBitDot, List.length_cons]
    have ih := natBitDot_le_length es bs
    cases e <;> cases b <;> simp [b2n] <;> omega

private theorem add_b2n_mod2 (u v : Bool) (k : Nat) (hk : k % 2 = b2n v) :
    (b2n u + k) % 2 = b2n (xor u v) := by
  cases u <;> cases v <;> simp [b2n] at hk ⊢ <;> omega

theorem natBitDot_mod2_eq_gf2 : ∀ (es bs : List Bool),
    natBitDot es bs % 2 = b2n (gf2BitDot es bs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | e :: es, b :: bs => by
    simp only [natBitDot, gf2BitDot]
    exact add_b2n_mod2 (e && b) (gf2BitDot es bs) (natBitDot es bs) (natBitDot_mod2_eq_gf2 es bs)

/-- The parity of the integer inner product of two bit lists is their `GF(2)` inner product. -/
theorem parity_of_count (es bs : List Bool) (c : Nat) (h : natBitDot es bs = c) :
    gf2BitDot es bs = decide (c % 2 = 1) := by
  have h2 := natBitDot_mod2_eq_gf2 es bs
  rw [h] at h2
  cases hg : gf2BitDot es bs with
  | false =>
    rw [hg] at h2
    have h0 : c % 2 = 0 := h2
    simp [h0]
  | true =>
    rw [hg] at h2
    have h1 : c % 2 = 1 := h2
    simp [h1]

/-- **No wrap.** A count equation that holds modulo `q` holds over the integers, when the row is
shorter than `q` and the claimed count is below `q`. -/
theorem count_eq_of_mod_eq (q : Nat) (es bs : List Bool) (c : Nat)
    (hlen : es.length < q) (hc : c < q) (h : natBitDot es bs % q = c % q) :
    natBitDot es bs = c := by
  have hlt : natBitDot es bs < q := Nat.lt_of_le_of_lt (natBitDot_le_length es bs) hlen
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hc] at h
  exact h

/-! ## 2. `GF(2)`-linear combinations of bit vectors -/

/-- A vector over `GF(2)` with coordinates indexed by `Nat`; an element of `GF(2^320)` in a fixed
basis is one whose coordinates from 320 on are `false`. -/
abbrev BitVecF := Nat → Bool

/-- `⊕_u b_u · α_u`: the combination of the vectors `as` selected by the bits `bs`. -/
def xorComb : List BitVecF → List Bool → BitVecF
  | [], _ => fun _ => false
  | _ :: _, [] => fun _ => false
  | a :: as, b :: bs => fun t => xor (a t && b) (xorComb as bs t)

/-- Coordinate `t` of the combination is the `GF(2)` inner product of the `t`-th coordinates
with the selector bits. -/
theorem xorComb_coord : ∀ (as : List BitVecF) (bs : List Bool) (t : Nat),
    xorComb as bs t = gf2BitDot (as.map (fun a => a t)) bs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, t => by
    show xor (a t && b) (xorComb as bs t) = xor (a t && b) (gf2BitDot (as.map (fun a => a t)) bs)
    rw [xorComb_coord as bs t]

/-- The integer the bridge's prover sends for coordinate `t`. -/
def countAt (as : List BitVecF) (bs : List Bool) (t : Nat) : Nat :=
  natBitDot (as.map (fun a => a t)) bs

/-- **Parities of honest-modulo-`q` counts are the coordinates of the combination.** If, for
every coordinate, the claimed count agrees modulo `q` with the true one, is below `q`, and there
are fewer than `q` vectors, then the claimed parities are the coordinates of `⊕_u b_u · α_u`. -/
theorem bridge_parities (q : Nat) (as : List BitVecF) (bs : List Bool) (c : Nat → Nat)
    (hlen : as.length < q) (hc : ∀ t, c t < q)
    (heq : ∀ t, countAt as bs t % q = c t % q) (t : Nat) :
    xorComb as bs t = decide (c t % 2 = 1) := by
  rw [xorComb_coord]
  apply parity_of_count
  apply count_eq_of_mod_eq q _ _ _ _ (hc t) (heq t)
  rw [List.length_map]
  exact hlen

/-! ## 3. The linear form over a ring -/

section Ring
variable {R : Type}

/-- The natural number `n` in the ring: `1 + ⋯ + 1`. -/
def castNat [CommRingOps R] : Nat → R
  | 0 => zero
  | n + 1 => add (castNat n) one

/-- Inner product of two lists; positions past the end of either count as zero. -/
def rdot [CommRingOps R] : List R → List R → R
  | [], _ => zero
  | _ :: _, [] => zero
  | a :: as, b :: bs => add (mul a b) (rdot as bs)

/-- Entrywise sum; the shorter list is extended by zeros. -/
def vadd [CommRingOps R] : List R → List R → List R
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => add p q :: vadd ps qs

/-- The weight vector `Σ_i η^i · row_i`, in Horner form. -/
def wvec [CommRingOps R] (η : R) : List (List R) → List R
  | [] => []
  | row :: rows => vadd row ((wvec η rows).map (mul η))

variable [LawfulCommRing R]

theorem castNat_add (a : Nat) : ∀ b : Nat, (castNat (a + b) : R) = add (castNat a) (castNat b)
  | 0 => by
    show (castNat a : R) = add (castNat a) zero
    rw [add_zero]
  | b + 1 => by
    show add (castNat (a + b)) one = add (castNat a) (add (castNat b) one)
    rw [castNat_add a b, add_assoc]

theorem castNat_one : (castNat 1 : R) = one := by
  show add zero one = one
  rw [zero_add]

/-- The product of two embedded bits is the embedded count of their conjunction. -/
theorem bit_mul_bit (e b : Bool) : mul (bit e : R) (bit b) = castNat (b2n (e && b)) := by
  cases e <;> cases b
  · show mul (zero : R) zero = zero
    rw [zero_mul]
  · show mul (zero : R) one = zero
    rw [zero_mul]
  · show mul (one : R) zero = zero
    rw [mul_zero]
  · show mul (one : R) one = castNat 1
    rw [one_mul, castNat_one]

/-- **The ring inner product of embedded bit lists is the cast of the integer count.** -/
theorem rdot_bits : ∀ (es bs : List Bool),
    rdot (es.map (bit : Bool → R)) (bs.map bit) = castNat (natBitDot es bs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | e :: es, b :: bs => by
    show add (mul (bit e) (bit b)) (rdot (es.map bit) (bs.map bit))
      = castNat (b2n (e && b) + natBitDot es bs)
    rw [rdot_bits es bs, bit_mul_bit, castNat_add]

theorem rdot_nil_right : ∀ (as : List R), rdot as [] = zero
  | [] => rfl
  | _ :: _ => rfl

theorem rdot_vadd : ∀ (ps qs bs : List R), rdot (vadd ps qs) bs = add (rdot ps bs) (rdot qs bs)
  | [], qs, bs => by
    show rdot qs bs = add zero (rdot qs bs)
    rw [zero_add]
  | p :: ps, [], bs => by
    show rdot (p :: ps) bs = add (rdot (p :: ps) bs) zero
    rw [add_zero]
  | p :: ps, q :: qs, [] => by
    show (zero : R) = add zero zero
    rw [add_zero]
  | p :: ps, q :: qs, b :: bs => by
    show add (mul (add p q) b) (rdot (vadd ps qs) bs)
      = add (add (mul p b) (rdot ps bs)) (add (mul q b) (rdot qs bs))
    rw [rdot_vadd ps qs bs, right_distrib, add_add_add_comm]

theorem rdot_scale (η : R) : ∀ (ps bs : List R), rdot (ps.map (mul η)) bs = mul η (rdot ps bs)
  | [], _ => by
    show (zero : R) = mul η zero
    rw [mul_zero]
  | _ :: _, [] => by
    show (zero : R) = mul η zero
    rw [mul_zero]
  | p :: ps, b :: bs => by
    show add (mul (mul η p) b) (rdot (ps.map (mul η)) bs) = mul η (add (mul p b) (rdot ps bs))
    rw [rdot_scale η ps bs, left_distrib, mul_assoc]

/-- **Exchange of sums.** The inner product with the weight vector is the combination by powers
of `η` of the inner products with the rows. -/
theorem rdot_wvec (η : R) (bs : List R) : ∀ (rows : List (List R)),
    rdot (wvec η rows) bs = rlc η (rows.map fun row => rdot row bs)
  | [] => rfl
  | row :: rows => by
    show rdot (vadd row ((wvec η rows).map (mul η))) bs
      = add (rdot row bs) (mul η (rlc η (rows.map fun row => rdot row bs)))
    rw [rdot_vadd, rdot_scale, rdot_wvec η bs rows]

/-- The true integer counts of a family of bit rows against a bit table. -/
def trueCounts (rows : List (List Bool)) (bs : List Bool) : List Nat :=
  rows.map fun es => natBitDot es bs

/-- The linear form the lattice opening proves about the committed bits `bs`: the inner product
of the embedded table with `W = Σ_i η^i · row_i`. -/
def form (η : R) (rows : List (List Bool)) (bs : List Bool) : R :=
  rdot (wvec η (rows.map fun es => es.map bit)) (bs.map bit)

/-- **The form is the combination of the true counts.** -/
theorem form_eq_rlc (η : R) (rows : List (List Bool)) (bs : List Bool) :
    form η rows bs = rlc η ((trueCounts rows bs).map castNat) := by
  unfold form trueCounts
  rw [rdot_wvec, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro es _
  exact rdot_bits es bs

end Ring

/-! ## 4. Casting lists of small naturals is injective -/

section Inj
variable {R : Type} [CommRingOps R]

theorem map_castNat_inj (q : Nat)
    (hchar : ∀ a b : Nat, a < q → b < q → (castNat a : R) = castNat b → a = b) :
    ∀ (xs ys : List Nat), (∀ x ∈ xs, x < q) → (∀ y ∈ ys, y < q) →
      xs.map (castNat : Nat → R) = ys.map castNat → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, h => by
    have hcons : (castNat x : R) = castNat y ∧ xs.map (castNat : Nat → R) = ys.map castNat := by
      simpa using h
    have hxy : x = y :=
      hchar x y (hx x List.mem_cons_self) (hy y List.mem_cons_self) hcons.1
    have hrest : xs = ys :=
      map_castNat_inj q hchar xs ys (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha)) hcons.2
    rw [hxy, hrest]

end Inj

/-! ## 5. Soundness of the bridge -/

section Bridge
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- What the lattice opening certifies for the challenge `η`: the linear form of the committed
bits equals the combination of the claimed counts. -/
def FormHolds (η : R) (rows : List (List Bool)) (bs : List Bool) (counts : List Nat) : Prop :=
  form η rows bs = rlc η (counts.map (castNat : Nat → R))

instance (η : R) (rows : List (List Bool)) (bs : List Bool) (counts : List Nat) :
    Decidable (FormHolds η rows bs counts) := by
  unfold FormHolds; infer_instance

/-- **Bridge soundness, counting form.** Let the naturals below `q` embed injectively in `R`,
every row be shorter than `q` and every claimed count be below `q`. If the claimed counts are
not the true counts of the committed bits, the linear form holds for at most `K - 1` of any
distinct challenges, `K` the number of equations. -/
theorem bridge_bad_challenges_le (q : Nat)
    (hchar : ∀ a b : Nat, a < q → b < q → (castNat a : R) = castNat b → a = b)
    (rows : List (List Bool)) (bs : List Bool) (counts : List Nat)
    (hlen : counts.length = rows.length)
    (hrow : ∀ es ∈ rows, es.length < q) (hc : ∀ c ∈ counts, c < q)
    (hne : counts ≠ trueCounts rows bs) (S : List R) (hS : S.Nodup) :
    (S.filter fun η => decide (FormHolds η rows bs counts)).length ≤ rows.length - 1 := by
  have htrue : ∀ c ∈ trueCounts rows bs, c < q := by
    intro c hmem
    obtain ⟨es, hes, rfl⟩ := List.mem_map.mp hmem
    exact Nat.lt_of_le_of_lt (natBitDot_le_length es bs) (hrow es hes)
  have hne' : counts.map (castNat : Nat → R) ≠ (trueCounts rows bs).map castNat := fun h =>
    hne (map_castNat_inj q hchar counts (trueCounts rows bs) hc htrue h)
  have hlen' : (counts.map (castNat : Nat → R)).length
      = ((trueCounts rows bs).map (castNat : Nat → R)).length := by
    simp [trueCounts, hlen]
  have h := batch_bad_challenges_le (counts.map (castNat : Nat → R))
    ((trueCounts rows bs).map castNat) hlen' hne' S hS
  have hfilter : (S.filter fun η => decide (FormHolds η rows bs counts)) =
      S.filter fun η => decide (rlc η ((trueCounts rows bs).map castNat)
        = rlc η (counts.map (castNat : Nat → R))) :=
    List.filter_congr fun η _ => decide_eq_decide.mpr (by
      unfold FormHolds
      rw [form_eq_rlc])
  rw [hfilter]
  simpa [hlen] using h

/-- The parities of the true counts are the `GF(2)` inner products of the rows with the table. -/
theorem parities_of_trueCounts (rows : List (List Bool)) (bs : List Bool) :
    (trueCounts rows bs).map (fun c => decide (c % 2 = 1)) = rows.map fun es => gf2BitDot es bs := by
  unfold trueCounts
  rw [List.map_map]
  apply List.map_congr_left
  intro es _
  exact (parity_of_count es bs _ rfl).symm

/-- **Bridge soundness.** For all but at most `K - 1` of any distinct challenges: if the linear
form holds, the claimed parities are the `GF(2)` inner products of the rows with the committed
bits, which are the coordinates of the true `GF(2)`-linear combinations (`xorComb_coord`). -/
theorem bridge_sound (q : Nat)
    (hchar : ∀ a b : Nat, a < q → b < q → (castNat a : R) = castNat b → a = b)
    (rows : List (List Bool)) (bs : List Bool) (counts : List Nat)
    (hlen : counts.length = rows.length)
    (hrow : ∀ es ∈ rows, es.length < q) (hc : ∀ c ∈ counts, c < q)
    (S : List R) (hS : S.Nodup) :
    (S.filter fun η => decide (FormHolds η rows bs counts)).length ≤ rows.length - 1 ∨
      counts.map (fun c => decide (c % 2 = 1)) = rows.map fun es => gf2BitDot es bs := by
  by_cases h : counts = trueCounts rows bs
  · right
    rw [h]
    exact parities_of_trueCounts rows bs
  · left
    exact bridge_bad_challenges_le q hchar rows bs counts hlen hrow hc h S hS

end Bridge

/-! ## 6. Two stages: the errors add -/

/-- Every pair of a first-stage and a second-stage challenge. -/
def pairs {A B : Type} (S₁ : List A) (S₂ : List B) : List (A × B) :=
  S₁.flatMap fun a => S₂.map fun b => (a, b)

theorem pairs_cons {A B : Type} (a : A) (S₁ : List A) (S₂ : List B) :
    pairs (a :: S₁) S₂ = (S₂.map fun b => (a, b)) ++ pairs S₁ S₂ := rfl

theorem filter_map_pair_length {A B : Type} (a : A) (p : A × B → Bool) (S₂ : List B) :
    ((S₂.map fun b => (a, b)).filter p).length = (S₂.filter fun b => p (a, b)).length := by
  induction S₂ with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (a, b) <;> simp [ih]

/-- **Two-stage union bound.** `bad₁` is the first stage's bad event; for a first challenge that
is not bad, the second stage's bad event `bad₂ a` (which may depend on `a`) holds for at most
`e₂` second challenges. Then the pairs at which either is bad number at most
`|bad₁| · |S₂| + |S₁| · e₂`: as fractions of `|S₁| · |S₂|`, the two errors add. -/
theorem two_stage_bad_le {A B : Type} (S₂ : List B) (bad₁ : A → Bool) (bad₂ : A → B → Bool)
    (e₂ : Nat) : ∀ (S₁ : List A),
    (∀ a ∈ S₁, bad₁ a = false → (S₂.filter (bad₂ a)).length ≤ e₂) →
    ((pairs S₁ S₂).filter fun ab => bad₁ ab.1 || bad₂ ab.1 ab.2).length
      ≤ (S₁.filter bad₁).length * S₂.length + S₁.length * e₂
  | [], _ => by simp [pairs]
  | a :: S₁, h => by
    have ih := two_stage_bad_le S₂ bad₁ bad₂ e₂ S₁ (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    rw [pairs_cons, List.filter_append, List.length_append, filter_map_pair_length]
    cases hb : bad₁ a with
    | true =>
      have hall : (S₂.filter fun b => bad₁ a || bad₂ a b) = S₂ := by
        apply List.filter_eq_self.mpr
        intro b _
        simp [hb]
      have hf : ((a :: S₁).filter bad₁).length = (S₁.filter bad₁).length + 1 := by
        simp [hb]
      have hl : (a :: S₁).length = S₁.length + 1 := rfl
      show (S₂.filter fun b => bad₁ a || bad₂ a b).length + _ ≤ _
      rw [hall, hf, hl, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
      omega
    | false =>
      have hsame : (S₂.filter fun b => bad₁ a || bad₂ a b) = S₂.filter (bad₂ a) := by
        apply List.filter_congr
        intro b _
        simp [hb]
      have hle := h a List.mem_cons_self hb
      have hf : ((a :: S₁).filter bad₁).length = (S₁.filter bad₁).length := by
        simp [hb]
      have hl : (a :: S₁).length = S₁.length + 1 := rfl
      show (S₂.filter fun b => bad₁ a || bad₂ a b).length + _ ≤ _
      rw [hsame, hf, hl, Nat.add_mul, Nat.one_mul]
      omega

/-! ## 7. The composition -/

section Compose
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **The bridge composed with the inner protocol.** `bs` is the committed bit table, fixed
before `η`. `Check` is the verifier's check in `GF(2^320)` on the parities it reads off the
counts; `inner` is the inner protocol's contract: that check, on the parities the table really
has, implies the relation. If the relation fails and the verifier's check passed on the claimed
counts, the linear form the lattice opening certifies holds for at most `K - 1` of any distinct
challenges. -/
theorem wrap_sound (q : Nat)
    (hchar : ∀ a b : Nat, a < q → b < q → (castNat a : R) = castNat b → a = b)
    (rows : List (List Bool)) (bs : List Bool) (counts : List Nat)
    (hlen : counts.length = rows.length)
    (hrow : ∀ es ∈ rows, es.length < q) (hc : ∀ c ∈ counts, c < q)
    (Check : List Bool → Prop) (Rel : Prop)
    (hcheck : Check (counts.map fun c => decide (c % 2 = 1)))
    (inner : Check (rows.map fun es => gf2BitDot es bs) → Rel)
    (failed : ¬ Rel) (S : List R) (hS : S.Nodup) :
    (S.filter fun η => decide (FormHolds η rows bs counts)).length ≤ rows.length - 1 := by
  rcases bridge_sound q hchar rows bs counts hlen hrow hc S hS with h | h
  · exact h
  · exact absurd (inner (h ▸ hcheck)) failed

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- A predicate on the first component holds on `|filter| · |S₂|` of the pairs. -/
theorem filter_pairs_fst_length {A B : Type} (p : A → Bool) (S₂ : List B) : ∀ (S₁ : List A),
    ((pairs S₁ S₂).filter fun ab => p ab.1).length = (S₁.filter p).length * S₂.length
  | [] => by simp [pairs]
  | a :: S₁ => by
    rw [pairs_cons, List.filter_append, List.length_append, filter_map_pair_length,
      filter_pairs_fst_length p S₂ S₁]
    cases hp : p a with
    | true =>
      have hall : (S₂.filter fun _ => p a) = S₂ := List.filter_eq_self.mpr fun _ _ => hp
      have hf : ((a :: S₁).filter p).length = (S₁.filter p).length + 1 := by simp [hp]
      rw [hall, hf, Nat.add_mul, Nat.one_mul]
      omega
    | false =>
      have hnone : (S₂.filter fun _ => p a) = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp [hp]
      have hf : ((a :: S₁).filter p).length = (S₁.filter p).length := by simp [hp]
      rw [hnone, hf]
      simp

/-- **Batching and bridge composed.** Stage 1 batches the inner protocol's claims on the table
by powers of `γ ∈ F`: `claimed` are the claimed values and `truth` the table's. Everything after
`γ` and before the bridge's challenge is the history `ρ : P` (in the implementation: the batch
sumcheck's challenges, which fix the point `r` and with it the bridge's rows). Stage 2 is the
bridge: its rows `rows γ ρ` and the prover's counts `counts γ ρ` both depend on the history, and
there are `K` equations in every history. `Check γ ρ` is the verifier's `GF(2^320)` check (the
sumcheck's final check together with `Σ_v β_v S_v = value`), and `link` is its contract: on the
table's true parities it implies the batched identity. `inner` is the inner protocol's contract.

If the relation fails, then among the triples `((γ, ρ), η) ∈ (S₁ × Sρ) × S₂` at most
`(K_b - 1) · |Sρ| · |S₂| + |S₁| · |Sρ| · (K - 1)` let the verifier's check pass on the claimed
counts and the linear form hold: as a fraction of all triples, `(K_b - 1) / |S₁| + (K - 1) / |S₂|`. -/
theorem wrap_two_stage_sound {P : Type} (q K : Nat)
    (hchar : ∀ a b : Nat, a < q → b < q → (castNat a : R) = castNat b → a = b)
    (bs : List Bool) (rows : F → P → List (List Bool)) (counts : F → P → List Nat)
    (hK : ∀ γ ρ, (rows γ ρ).length = K)
    (hlen : ∀ γ ρ, (counts γ ρ).length = K)
    (hrow : ∀ γ ρ, ∀ es ∈ rows γ ρ, es.length < q) (hc : ∀ γ ρ, ∀ c ∈ counts γ ρ, c < q)
    (claimed truth : List F) (hclen : claimed.length = truth.length)
    (Check : F → P → List Bool → Prop) [∀ γ ρ ps, Decidable (Check γ ρ ps)] (Rel : Prop)
    (link : ∀ γ ρ, Check γ ρ ((rows γ ρ).map fun es => gf2BitDot es bs) →
      rlc γ truth = rlc γ claimed)
    (inner : claimed = truth → Rel)
    (failed : ¬ Rel) (S₁ : List F) (hS₁ : S₁.Nodup) (Sρ : List P) (S₂ : List R) (hS₂ : S₂.Nodup) :
    ((pairs (pairs S₁ Sρ) S₂).filter fun x =>
        decide (rlc x.1.1 truth = rlc x.1.1 claimed) ||
          (decide (Check x.1.1 x.1.2 ((counts x.1.1 x.1.2).map fun c => decide (c % 2 = 1))) &&
            decide (FormHolds x.2 (rows x.1.1 x.1.2) bs (counts x.1.1 x.1.2)))).length
      ≤ (claimed.length - 1) * Sρ.length * S₂.length + S₁.length * Sρ.length * (K - 1) := by
  have hne : claimed ≠ truth := fun h => failed (inner h)
  have h1 := batch_bad_challenges_le claimed truth hclen hne S₁ hS₁
  have h2 := two_stage_bad_le S₂ (fun gp : F × P => decide (rlc gp.1 truth = rlc gp.1 claimed))
    (fun gp η => decide (Check gp.1 gp.2 ((counts gp.1 gp.2).map fun c => decide (c % 2 = 1))) &&
      decide (FormHolds η (rows gp.1 gp.2) bs (counts gp.1 gp.2)))
    (K - 1) (pairs S₁ Sρ) (by
      intro gp _ hγ
      obtain ⟨γ, ρ⟩ := gp
      have hfalse : ¬ rlc γ truth = rlc γ claimed := of_decide_eq_false hγ
      by_cases hchk : Check γ ρ ((counts γ ρ).map fun c => decide (c % 2 = 1))
      · have hfilter : (S₂.filter fun η =>
            decide (Check γ ρ ((counts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (FormHolds η (rows γ ρ) bs (counts γ ρ))) =
            S₂.filter fun η => decide (FormHolds η (rows γ ρ) bs (counts γ ρ)) := by
          apply List.filter_congr
          intro η _
          simp [hchk]
        show (S₂.filter fun η =>
            decide (Check γ ρ ((counts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (FormHolds η (rows γ ρ) bs (counts γ ρ))).length ≤ K - 1
        rw [hfilter]
        rcases bridge_sound q hchar (rows γ ρ) bs (counts γ ρ) ((hlen γ ρ).trans (hK γ ρ).symm)
          (hrow γ ρ) (hc γ ρ) S₂ hS₂ with h | h
        · rw [hK γ ρ] at h
          exact h
        · exact absurd (link γ ρ (h ▸ hchk)) hfalse
      · have hnone : (S₂.filter fun η =>
            decide (Check γ ρ ((counts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (FormHolds η (rows γ ρ) bs (counts γ ρ))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro η _
          simp [hchk]
        show (S₂.filter fun η =>
            decide (Check γ ρ ((counts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (FormHolds η (rows γ ρ) bs (counts γ ρ))).length ≤ K - 1
        rw [hnone]
        exact Nat.zero_le _)
  have hbad1 : ((pairs S₁ Sρ).filter fun gp : F × P =>
      decide (rlc gp.1 truth = rlc gp.1 claimed)).length
      = (S₁.filter fun γ => decide (rlc γ truth = rlc γ claimed)).length * Sρ.length :=
    filter_pairs_fst_length (fun γ => decide (rlc γ truth = rlc γ claimed)) Sρ S₁
  have hpl : (pairs S₁ Sρ).length = S₁.length * Sρ.length := by
    have h := filter_pairs_fst_length (fun _ : F => true) Sρ S₁
    have e1 : (pairs S₁ Sρ).filter (fun _ => true) = pairs S₁ Sρ :=
      List.filter_eq_self.mpr fun _ _ => rfl
    have e2 : S₁.filter (fun _ => true) = S₁ := List.filter_eq_self.mpr fun _ _ => rfl
    rw [e1, e2] at h
    exact h
  rw [hbad1, hpl] at h2
  have hmul : (S₁.filter fun γ => decide (rlc γ truth = rlc γ claimed)).length * Sρ.length * S₂.length
      ≤ (claimed.length - 1) * Sρ.length * S₂.length :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  exact Nat.le_trans h2 (Nat.add_le_add_right hmul _)

end Compose

/-! ## 8. The base field instance -/

/-- In `Fp61`, the cast of `n` is `n mod p61`. -/
theorem castNat_fp61 : ∀ n : Nat, (castNat n : Fp61) = Fp61.ofNat n
  | 0 => Fp61.ext rfl
  | n + 1 => by
    show CommRingOps.add (castNat n : Fp61) Fp61.one = Fp61.ofNat (n + 1)
    rw [castNat_fp61 n, Fp61.ofNat_add n 1]
    rfl

/-- **The naturals below `p61` embed injectively in `Fp61`**: the hypothesis `hchar` of the
bridge theorems, at `q = p61`. -/
theorem castNat_fp61_inj (a b : Nat) (ha : a < Dsig.Piop.p61) (hb : b < Dsig.Piop.p61)
    (h : (castNat a : Fp61) = castNat b) : a = b := by
  rw [castNat_fp61, castNat_fp61] at h
  have hv : a % Dsig.Piop.p61 = b % Dsig.Piop.p61 := congrArg Fp61.val h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

/-- **Bridge soundness over `Fp61`**, with no hypothesis on the field left: for a table of fewer
than `p61` bits and counts below `p61`, false counts let the linear form hold for at most `K - 1`
of any distinct challenges in `Fp61`. -/
theorem bridge_bad_challenges_le_fp61
    (rows : List (List Bool)) (bs : List Bool) (counts : List Nat)
    (hlen : counts.length = rows.length)
    (hrow : ∀ es ∈ rows, es.length < Dsig.Piop.p61) (hc : ∀ c ∈ counts, c < Dsig.Piop.p61)
    (hne : counts ≠ trueCounts rows bs) (S : List Fp61) (hS : S.Nodup) :
    (S.filter fun η => decide (FormHolds η rows bs counts)).length ≤ rows.length - 1 :=
  bridge_bad_challenges_le Dsig.Piop.p61 castNat_fp61_inj rows bs counts hlen hrow hc hne S hS

/-! ## 9. The challenge fields of the implementation -/

/-- In `Ext5`, the cast of `n` is the constant `n mod p61`. -/
theorem castNat_ext5 : ∀ n : Nat,
    (castNat n : Ext5) = ⟨Fp61.ofNat n, zero, zero, zero, zero⟩
  | 0 => rfl
  | n + 1 => by
    show CommRingOps.add (castNat n : Ext5) CommRingOps.one = _
    rw [castNat_ext5 n]
    apply Ext5.ext
    · exact (Fp61.ofNat_add n 1).symm
    · exact LawfulCommRing.add_zero _
    · exact LawfulCommRing.add_zero _
    · exact LawfulCommRing.add_zero _
    · exact LawfulCommRing.add_zero _

/-- The naturals below `p61` embed injectively in `Ext5`: `hchar` at `q = p61` for the field the
bridge's challenge `η` is drawn from. -/
theorem castNat_ext5_inj (a b : Nat) (ha : a < Dsig.Piop.p61) (hb : b < Dsig.Piop.p61)
    (h : (castNat a : Ext5) = castNat b) : a = b := by
  rw [castNat_ext5, castNat_ext5] at h
  have hv : a % Dsig.Piop.p61 = b % Dsig.Piop.p61 := congrArg (fun e : Ext5 => e.c0.val) h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

/-- **Bridge soundness over `Ext5`**, the field of the implementation's `η`
(`Dsig.Piop.Ext5Field.instLawfulIntegralDomain`): false counts let the linear form hold for at
most `K - 1` of any distinct challenges in `Ext5`. -/
theorem bridge_bad_challenges_le_ext5
    (rows : List (List Bool)) (bs : List Bool) (counts : List Nat)
    (hlen : counts.length = rows.length)
    (hrow : ∀ es ∈ rows, es.length < Dsig.Piop.p61) (hc : ∀ c ∈ counts, c < Dsig.Piop.p61)
    (hne : counts ≠ trueCounts rows bs) (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun η => decide (FormHolds η rows bs counts)).length ≤ rows.length - 1 :=
  bridge_bad_challenges_le Dsig.Piop.p61 castNat_ext5_inj rows bs counts hlen hrow hc hne S hS

/-! ## 10. End to end, with the lattice extractor as a hypothesis -/

theorem filter_length_le_of_imp_or {α : Type} (p q r : α → Bool) (h : ∀ x, p x = true → q x = true ∨ r x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length + (l.filter r).length
  | [] => Nat.zero_le _
  | x :: l => by
    have ih := filter_length_le_of_imp_or p q r h l
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp <;>
      first | omega | (have := h x hp; simp [hq, hr] at this)

section EndToEnd
variable {F R : Type} [LawfulIntegralDomain F] [DecidableEq F] [LawfulIntegralDomain R] [DecidableEq R]

/-- **The wrap, end to end, with the lattice layer's assumption in the statement.**

A prover's run is fixed by its challenges: the batching challenge `γ ∈ F`, the history `ρ : P`
between it and the bridge (the sumcheck's challenges), and the bridge's `η ∈ R`. `Accept`
is the verifier's verdict on the whole wrapped proof for those challenges.

The lattice layer enters as the hypothesis `extractor`: there is one bit table `ext` for every
challenge triple (in the protocol, the table the commitment binds, fixed before any challenge;
the commitment itself is not modelled), and a set `openBad` of at most `eOpen` challenge triples
(the opening's own error), such that every accepted triple outside `openBad` passes the check
`Check` (in the protocol, the `GF(2^320)` check) on the claimed parities and has the bridge's
linear form true of `ext`. That is what knowledge soundness and binding of `OuterLab71` / `LaBRADOR` would provide; it is
not proved here. `truth ext` are the extracted table's values at the inner protocol's claimed
points, and `inner` and `link` are the inner protocol's contracts, stated for the extracted
table.

Conclusion: if the relation fails for the extracted table, at most
`eOpen + (K_b - 1) |Sρ| |S₂| + |S₁| |Sρ| (K - 1)` challenge triples are accepted. -/
theorem wrap_end_to_end_sound {P : Type} (q K : Nat)
    (hchar : ∀ a b : Nat, a < q → b < q → (castNat a : R) = castNat b → a = b)
    (Accept : (F × P) × R → Bool)
    (ext : List Bool) (openBad : (F × P) × R → Bool) (eOpen : Nat)
    (rows : F → P → List (List Bool)) (counts : F → P → List Nat)
    (Check : F → P → List Bool → Prop) [∀ γ ρ ps, Decidable (Check γ ρ ps)]
    (extractor : ∀ x, Accept x = true → openBad x = true ∨
      (Check x.1.1 x.1.2 ((counts x.1.1 x.1.2).map fun c => decide (c % 2 = 1)) ∧
        FormHolds x.2 (rows x.1.1 x.1.2) ext (counts x.1.1 x.1.2)))
    (hK : ∀ γ ρ, (rows γ ρ).length = K)
    (hlen : ∀ γ ρ, (counts γ ρ).length = K)
    (hrow : ∀ γ ρ, ∀ es ∈ rows γ ρ, es.length < q) (hc : ∀ γ ρ, ∀ c ∈ counts γ ρ, c < q)
    (claimed : List F) (truth : List Bool → List F) (hclen : claimed.length = (truth ext).length)
    (Rel : List Bool → Prop)
    (link : ∀ γ ρ, Check γ ρ ((rows γ ρ).map fun es => gf2BitDot es ext) →
      rlc γ (truth ext) = rlc γ claimed)
    (inner : claimed = truth ext → Rel ext)
    (failed : ¬ Rel ext) (S₁ : List F) (hS₁ : S₁.Nodup) (Sρ : List P) (S₂ : List R) (hS₂ : S₂.Nodup)
    (hOpen : ((pairs (pairs S₁ Sρ) S₂).filter openBad).length ≤ eOpen) :
    ((pairs (pairs S₁ Sρ) S₂).filter Accept).length
      ≤ eOpen + ((claimed.length - 1) * Sρ.length * S₂.length + S₁.length * Sρ.length * (K - 1)) := by
  have h2 := wrap_two_stage_sound q K hchar ext rows counts hK hlen hrow hc claimed (truth ext) hclen
    Check (Rel ext) link inner failed S₁ hS₁ Sρ S₂ hS₂
  have hsplit := filter_length_le_of_imp_or Accept openBad
    (fun x => decide (rlc x.1.1 (truth ext) = rlc x.1.1 claimed) ||
      (decide (Check x.1.1 x.1.2 ((counts x.1.1 x.1.2).map fun c => decide (c % 2 = 1))) &&
        decide (FormHolds x.2 (rows x.1.1 x.1.2) ext (counts x.1.1 x.1.2))))
    (fun x hx => by
      rcases extractor x hx with h | ⟨hchk, hform⟩
      · exact Or.inl h
      · right; simp [hchk, hform])
    (pairs (pairs S₁ Sρ) S₂)
  omega

end EndToEnd

/-- **The shipped instance.** The batching challenge `γ` is drawn from `GF(2^320)`
(`Dsig.BinField.BinExt320`, the model of `BinExt`) and the bridge's `η` from `Ext5`: both
integral-domain instances are constructed and `hchar` is discharged for `Ext5`, so no
assumption about the fields is left. What is left:

* the lattice extractor (`extractor`, with its error `hOpen`) and the inner protocol's contracts
  (`link`, which also absorbs the sumcheck's own error, and `inner`);
* the no-wrap conditions `hrow` and `hc`, rows shorter than `p61` and counts below it, which the
  implementation meets because `bridge.rs` caps `l1` at 31 (a fact about the Rust, not proved
  here; `falsifier_count_equation_wraps_below_the_table_length` shows what fails without them);
* shape conditions (`hK`, `hlen`, `hclen`) and distinct challenge sets (`hS₁`, `hS₂`);
* and the model itself: `Accept`, `rows`, `counts`, `Check` and `truth` are parameters, not the
  implementation's functions. -/
theorem wrap_end_to_end_sound_shipped {P : Type} (K : Nat)
    (Accept : (Dsig.BinField.BinExt320 × P) × Ext5 → Bool)
    (ext : List Bool) (openBad : (Dsig.BinField.BinExt320 × P) × Ext5 → Bool) (eOpen : Nat)
    (rows : Dsig.BinField.BinExt320 → P → List (List Bool))
    (counts : Dsig.BinField.BinExt320 → P → List Nat)
    (Check : Dsig.BinField.BinExt320 → P → List Bool → Prop) [∀ γ ρ ps, Decidable (Check γ ρ ps)]
    (extractor : ∀ x, Accept x = true → openBad x = true ∨
      (Check x.1.1 x.1.2 ((counts x.1.1 x.1.2).map fun c => decide (c % 2 = 1)) ∧
        FormHolds x.2 (rows x.1.1 x.1.2) ext (counts x.1.1 x.1.2)))
    (hK : ∀ γ ρ, (rows γ ρ).length = K)
    (hlen : ∀ γ ρ, (counts γ ρ).length = K)
    (hrow : ∀ γ ρ, ∀ es ∈ rows γ ρ, es.length < Dsig.Piop.p61)
    (hc : ∀ γ ρ, ∀ c ∈ counts γ ρ, c < Dsig.Piop.p61)
    (claimed : List Dsig.BinField.BinExt320) (truth : List Bool → List Dsig.BinField.BinExt320)
    (hclen : claimed.length = (truth ext).length)
    (Rel : List Bool → Prop)
    (link : ∀ γ ρ, Check γ ρ ((rows γ ρ).map fun es => gf2BitDot es ext) →
      rlc γ (truth ext) = rlc γ claimed)
    (inner : claimed = truth ext → Rel ext) (failed : ¬ Rel ext)
    (S₁ : List Dsig.BinField.BinExt320) (hS₁ : S₁.Nodup) (Sρ : List P) (S₂ : List Ext5)
    (hS₂ : S₂.Nodup) (hOpen : ((pairs (pairs S₁ Sρ) S₂).filter openBad).length ≤ eOpen) :
    ((pairs (pairs S₁ Sρ) S₂).filter Accept).length
      ≤ eOpen + ((claimed.length - 1) * Sρ.length * S₂.length + S₁.length * Sρ.length * (K - 1)) :=
  wrap_end_to_end_sound Dsig.Piop.p61 K castNat_ext5_inj Accept ext openBad eOpen rows counts Check
    extractor hK hlen hrow hc claimed truth hclen Rel link inner failed S₁ hS₁ Sρ S₂ hS₂ hOpen

/-! ## 11. Falsifiers -/

/-- A verifier that stopped at the parity check accepts a false claim: for the table `[1, 1]`
and the row `[1, 1]` the true coordinate is `0`, the claimed count `1` has parity `1`, and no
count equation is consulted. The count equation rejects it (`2 ≠ 1`). -/
theorem falsifier_parity_only_verifier_accepts_a_false_claim :
    gf2BitDot [true, true] [true, true] = false ∧ decide (1 % 2 = 1) = true ∧
      natBitDot [true, true] [true, true] ≠ 1 := by decide

/-- Without the no-wrap condition the count equation does not determine the parity: modulo `3`,
a table of three ones has count `3 ≡ 0`, and the claimed count `0` has the wrong parity.
`count_eq_of_mod_eq` needs the row to be shorter than the modulus. -/
theorem falsifier_count_equation_wraps_below_the_table_length :
    natBitDot [true, true, true] [true, true, true] % 3 = 0 % 3 ∧
      gf2BitDot [true, true, true] [true, true, true] ≠ decide (0 % 2 = 1) := by decide

/-- The linear form alone does not make the column a bit vector: over `Int`, the column `[2]`
against the row `[1]` satisfies the form for the count `2`, which the bit column `[1]` does not,
and which no bit column of length one can (its count is at most `1`). The opening's boolean
zerocheck is what excludes such a column; the theorems above take `bs : List Bool`. -/
theorem falsifier_non_boolean_column_breaks_the_count :
    rdot (wvec (5 : Int) [[1]]) [2] = rlc (5 : Int) [castNat 2] ∧
      rdot (wvec (5 : Int) [[1]]) [1] ≠ rlc (5 : Int) [castNat 2] := by decide

/-- The extractor hypothesis carries the weight of `wrap_end_to_end_sound`. Take `γ, η ∈ Fp61`,
one equation and one claim whose claimed value is wrong, a relation that fails, a check that
never passes, and a verdict that accepts every triple of a `1 × 1 × 2` grid. Every other
hypothesis of the theorem holds; if `extractor` held as well, the theorem would bound the two
accepted triples by `0`. So `extractor` is false here, and it is the only hypothesis that is. -/
theorem falsifier_without_the_extractor_every_triple_can_be_accepted :
    ¬ (∀ x : (Fp61 × Unit) × Fp61, (fun _ => true) x = true → (fun _ => false) x = true ∨
      ((fun (_ : Fp61) (_ : Unit) (_ : List Bool) => False) x.1.1 x.1.2
          (((fun (_ : Fp61) (_ : Unit) => [0]) x.1.1 x.1.2).map fun c => decide (c % 2 = 1)) ∧
        FormHolds x.2 ((fun (_ : Fp61) (_ : Unit) => [[true]]) x.1.1 x.1.2) [true]
          ((fun (_ : Fp61) (_ : Unit) => [0]) x.1.1 x.1.2))) := by
  intro hext
  have h := wrap_end_to_end_sound (F := Fp61) (R := Fp61) (P := Unit) Dsig.Piop.p61 1
    castNat_fp61_inj (fun _ => true) [true] (fun _ => false) 0
    (fun _ _ => [[true]]) (fun _ _ => [0]) (fun _ _ _ => False) hext
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ es hes => by simp at hes; subst hes; decide)
    (fun _ _ c hc => by simp at hc; subst hc; decide)
    [one] (fun _ => [zero]) rfl (fun _ => False)
    (fun _ _ hc => hc.elim) (fun h => absurd (List.cons.inj h).1 (by decide))
    id [zero] (by decide) [()] [zero, one] (by decide) (by decide)
  exact absurd h (by decide)

/-! ## 12. Blinded parity counts (`c' = c + 2 m`) -/

/-- Cast a signed integer into any commutative ring (`n` for `n >= 0`, `-(|n|)` for `n < 0`). -/
def castInt {R : Type} [CommRingOps R] : Int → R
  | Int.ofNat n => castNat n
  | Int.negSucc n => neg (castNat (n + 1))

/-- Adding an even integer mask `2 m` preserves parity over `Int`. -/
theorem parity_add_two_mul (c : Nat) (m : Int) :
    decide ((((c : Int) + 2 * m) % 2) = 1) = decide (c % 2 = 1) := by
  have h : ((c : Int) + 2 * m) % 2 = ((c % 2 : Nat) : Int) := by omega
  rw [h]
  cases Nat.mod_two_eq_zero_or_one c with
  | inl h0 => simp [h0]
  | inr h1 => simp [h1]

/-- If `a % q = b % q` and `-q < a - b < q` for `q > 0`, then `a = b`. -/
theorem int_eq_of_emod_eq_of_diff_lt (q : Nat) (a b : Int)
    (hdiff : -(q : Int) < a - b ∧ a - b < (q : Int))
    (hmod : a % (q : Int) = b % (q : Int)) : a = b := by
  have hsub_mod : (a - b) % (q : Int) = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  obtain ⟨k, hk⟩ := Int.dvd_iff_emod_eq_zero.mpr hsub_mod
  have hq : 0 < (q : Int) := by omega
  by_cases hk0 : k = 0
  · subst hk0; omega
  · by_cases hkpos : 0 < k
    · have : (q : Int) * 1 ≤ (q : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (q : Int) * k ≤ (q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

/-- **No wrap for blinded counts.** If `(c + 2 m)` and `c'` agree modulo `q` and their integer
difference is strictly bounded by `q` (`|c + 2 m - c'| < q`), they are equal over `Int`, and
therefore `c'` has the exact parity of `c`. -/
theorem blinded_count_eq_of_mod_eq (q : Nat) (c : Nat) (m cp : Int)
    (hdiff : -(q : Int) < (c : Int) + 2 * m - cp ∧ (c : Int) + 2 * m - cp < (q : Int))
    (hmod : ((c : Int) + 2 * m) % (q : Int) = cp % (q : Int)) :
    (c : Int) + 2 * m = cp :=
  int_eq_of_emod_eq_of_diff_lt q ((c : Int) + 2 * m) cp hdiff hmod

/-- **Parities of honest blinded counts equal the `GF(2)` linear combination coordinates.** -/
theorem blinded_bridge_parities (q : Nat) (as : List BitVecF) (bs : List Bool)
    (m cp : Nat → Int)
    (hdiff : ∀ t, -(q : Int) < (countAt as bs t : Int) + 2 * m t - cp t ∧
      (countAt as bs t : Int) + 2 * m t - cp t < (q : Int))
    (hmod : ∀ t, ((countAt as bs t : Int) + 2 * m t) % (q : Int) = cp t % (q : Int))
    (t : Nat) :
    xorComb as bs t = decide ((cp t % 2) = 1) := by
  have heq : (countAt as bs t : Int) + 2 * m t = cp t :=
    blinded_count_eq_of_mod_eq q (countAt as bs t) (m t) (cp t) (hdiff t) (hmod t)
  rw [← heq, parity_add_two_mul, xorComb_coord]
  exact parity_of_count (as.map fun a => a t) bs (countAt as bs t) rfl

theorem castInt_ext5_c0 : ∀ z : Int,
    ((castInt z : Ext5).c0.val : Int) = z % (Dsig.Piop.p61 : Int)
  | Int.ofNat n => by
      simp only [castInt, castNat_ext5, Fp61.ofNat, Int.ofNat_eq_natCast]
      omega
  | Int.negSucc n => by
      have hp : Dsig.Piop.p61 = 2287828610704211969 := rfl
      have hneg : (neg (castNat (n + 1) : Ext5)).c0 = Fp61.neg (Fp61.ofNat (n + 1)) := by
        rw [castNat_ext5]; rfl
      simp only [castInt]
      rw [hneg, Fp61.neg_val]
      change (((Dsig.Piop.p61 - (n + 1) % Dsig.Piop.p61) % Dsig.Piop.p61 : Nat) : Int)
        = (Int.negSucc n) % (Dsig.Piop.p61 : Int)
      have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      rw [hns]
      let r := (n + 1) % Dsig.Piop.p61
      change (((Dsig.Piop.p61 - r) % Dsig.Piop.p61 : Nat) : Int) = -((n + 1 : Nat) : Int) % (Dsig.Piop.p61 : Int)
      have hr : r < Dsig.Piop.p61 := Nat.mod_lt _ (by omega)
      have hdiv : ((n + 1 : Nat) : Int) = (Dsig.Piop.p61 : Int) * ((n + 1) / Dsig.Piop.p61 : Nat) + (r : Int) := by
        have h := Nat.div_add_mod (n + 1) Dsig.Piop.p61
        have h' : (((Dsig.Piop.p61 * ((n + 1) / Dsig.Piop.p61) + r : Nat) : Int)) = ((n + 1 : Nat) : Int) :=
          congrArg (fun k : Nat => (k : Int)) h
        simpa [Int.natCast_add, Int.natCast_mul] using h'.symm
      by_cases hr0 : r = 0
      · have h0 : (-((n + 1 : Nat) : Int)) % (Dsig.Piop.p61 : Int) = 0 := by
          apply Int.emod_eq_zero_of_dvd
          refine ⟨-((n + 1) / Dsig.Piop.p61 : Nat), ?_⟩
          rw [hdiv, hr0]; simp [Int.mul_neg]
        rw [h0, hr0, Nat.sub_zero, Nat.mod_self]; rfl
      · have hlt : Dsig.Piop.p61 - r < Dsig.Piop.p61 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hmod : (-((n + 1 : Nat) : Int)) % (Dsig.Piop.p61 : Int) = ((Dsig.Piop.p61 - r : Nat) : Int) := by
          have heq : -((n + 1 : Nat) : Int) = (Dsig.Piop.p61 : Int) * (-(((n + 1) / Dsig.Piop.p61 : Nat) + 1)) + ((Dsig.Piop.p61 - r : Nat) : Int) := by
            have hsub : ((Dsig.Piop.p61 - r : Nat) : Int) = (Dsig.Piop.p61 : Int) - (r : Int) := by omega
            rw [hsub, hdiv, Int.mul_neg, Int.mul_add, Int.mul_one]
            omega
          rw [heq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        exact hmod.symm

/-- **Injectivity of `castInt` on `Ext5` within `(-p61, p61)`.** If two signed integers differ
by strictly less than `p61` and cast to the same `Ext5` element, they are equal over `Int`. -/
theorem castInt_ext5_eq_of_diff_lt (a b : Int)
    (hdiff : -(Dsig.Piop.p61 : Int) < a - b ∧ a - b < (Dsig.Piop.p61 : Int))
    (h : (castInt a : Ext5) = castInt b) : a = b := by
  have hc := congrArg (fun e : Ext5 => (e.c0.val : Int)) h
  rw [castInt_ext5_c0 a, castInt_ext5_c0 b] at hc
  exact int_eq_of_emod_eq_of_diff_lt Dsig.Piop.p61 a b hdiff hc

/-- The blinded true counts `c_i + 2 m_i` over `Int`. -/
def blindedTrueCounts (rows : List (List Bool)) (bs : List Bool) (masks : List Int) : List Int :=
  (trueCounts rows bs).zipWith (fun (c : Nat) (m : Int) => (c : Int) + 2 * m) masks

/-- What the lattice opening + committed mask check certify for challenge `η`:
`Σ_i η^i (c_true_i + 2 m_i) = Σ_i η^i c'_i` in `Ext5`. -/
def BlindedFormHolds (η : Ext5) (rows : List (List Bool)) (bs : List Bool)
    (masks blindedCounts : List Int) : Prop :=
  rlc η ((blindedTrueCounts rows bs masks).map (castInt : Int → Ext5))
    = rlc η (blindedCounts.map (castInt : Int → Ext5))

instance (η : Ext5) (rows : List (List Bool)) (bs : List Bool) (masks blindedCounts : List Int) :
    Decidable (BlindedFormHolds η rows bs masks blindedCounts) := by
  unfold BlindedFormHolds; infer_instance

theorem map_castInt_ext5_inj :
    ∀ (xs ys : List Int), xs.length = ys.length →
      (∀ i (hx : i < xs.length) (hy : i < ys.length),
        -(Dsig.Piop.p61 : Int) < xs[i] - ys[i] ∧ xs[i] - ys[i] < (Dsig.Piop.p61 : Int)) →
      xs.map (castInt : Int → Ext5) = ys.map castInt → xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hdiff, h => by
      have hcons : (castInt x : Ext5) = castInt y ∧
          xs.map (castInt : Int → Ext5) = ys.map castInt := by simpa using h
      have hxy : x = y := castInt_ext5_eq_of_diff_lt x y
        (hdiff 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hcons.1
      have hrest : xs = ys := map_castInt_ext5_inj xs ys (Nat.succ.inj hlen)
        (fun i hx hy => hdiff (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)) hcons.2
      rw [hxy, hrest]

/-- **Blinded bridge soundness over `Ext5` (`bridge.rs` + `wrap.rs`).**
If the claimed blinded counts `c'` do not equal `c_true + 2 m` over `Int` (under the JL-enforced
no-wrap bound `|c_true_i + 2 m_i - c'_i| < p61`), then the blinded linear form holds for at most
`K - 1` distinct challenges `η ∈ Ext5`. -/
theorem blinded_bridge_bad_challenges_le_ext5
    (rows : List (List Bool)) (bs : List Bool) (masks blindedCounts : List Int)
    (hm_len : masks.length = rows.length)
    (hc_len : blindedCounts.length = rows.length)
    (hdiff : ∀ i (h1 : i < (blindedTrueCounts rows bs masks).length)
      (h2 : i < blindedCounts.length),
      -(Dsig.Piop.p61 : Int) < (blindedTrueCounts rows bs masks)[i] - blindedCounts[i] ∧
        (blindedTrueCounts rows bs masks)[i] - blindedCounts[i] < (Dsig.Piop.p61 : Int))
    (hne : blindedCounts ≠ blindedTrueCounts rows bs masks)
    (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun η => decide (BlindedFormHolds η rows bs masks blindedCounts)).length
      ≤ rows.length - 1 := by
  have hbt_len : (blindedTrueCounts rows bs masks).length = rows.length := by
    simp [blindedTrueCounts, trueCounts, hm_len]
  have hlen_eq : (blindedTrueCounts rows bs masks).length = blindedCounts.length := by omega
  have hne' : (blindedTrueCounts rows bs masks).map (castInt : Int → Ext5)
      ≠ blindedCounts.map (castInt : Int → Ext5) := fun h =>
    hne (map_castInt_ext5_inj _ _ hlen_eq hdiff h).symm
  have hlen' : (blindedCounts.map (castInt : Int → Ext5)).length
      = ((blindedTrueCounts rows bs masks).map (castInt : Int → Ext5)).length := by simp [hlen_eq]
  have h := batch_bad_challenges_le _ _ hlen' hne'.symm S hS
  simpa [BlindedFormHolds, hc_len] using h

/-- **Falsifier: why the JL norm bound on the mask `m` is load-bearing.**
Without `|m| << p61 / 4`, a cheating prover can pick `m = (p61 + 1) / 2` so that
`2 * m ≡ 1 (mod p61)` and `0 + 2 * m ≡ 1 (mod p61)`, flipping parity `0` to `1` modulo `p61`! -/
theorem falsifier_unbounded_mask_flips_parity_mod_p61 :
    (0 + 2 * ((Dsig.Piop.p61 + 1) / 2 : Int)) % (Dsig.Piop.p61 : Int) = 1 % (Dsig.Piop.p61 : Int) ∧
      decide ((1 : Int) % 2 = 1) ≠ decide ((0 : Nat) % 2 = 1) := by decide

/-! ## 13. Concrete `Ext5` instantiations of `wrap_two_stage_sound` and `blinded_bridge_sound` -/

/-- **Two-stage outer wrap soundness instantiated at the real `(BinExt320, Ext5)` fields.**
Uses `Dsig.BinField.BinExt320` (`GF(2^320)`) for inner batching and
`Dsig.Piop.Ext5Field.instLawfulIntegralDomain` (`Fp61[X] / (X^5 - X - 5)`, Ben-Or irreducible)
with `castNat_ext5_inj` for the parity bridge: no field hypotheses remain. -/
theorem wrap_two_stage_sound_ext5 {P : Type} (K : Nat)
    (bs : List Bool)
    (rows : Dsig.BinField.BinExt320 → P → List (List Bool))
    (counts : Dsig.BinField.BinExt320 → P → List Nat)
    (hK : ∀ γ ρ, (rows γ ρ).length = K)
    (hlen : ∀ γ ρ, (counts γ ρ).length = K)
    (hrow : ∀ γ ρ, ∀ es ∈ rows γ ρ, es.length < Dsig.Piop.p61)
    (hc : ∀ γ ρ, ∀ c ∈ counts γ ρ, c < Dsig.Piop.p61)
    (claimed truth : List Dsig.BinField.BinExt320) (hclen : claimed.length = truth.length)
    (Check : Dsig.BinField.BinExt320 → P → List Bool → Prop)
    [∀ γ ρ ps, Decidable (Check γ ρ ps)] (Rel : Prop)
    (link : ∀ γ ρ, Check γ ρ ((rows γ ρ).map fun es => gf2BitDot es bs) →
      rlc γ truth = rlc γ claimed)
    (inner : claimed = truth → Rel)
    (failed : ¬ Rel)
    (S₁ : List Dsig.BinField.BinExt320) (hS₁ : S₁.Nodup) (Sρ : List P)
    (S₂ : List Ext5) (hS₂ : S₂.Nodup) :
    ((pairs (pairs S₁ Sρ) S₂).filter fun x =>
        decide (rlc x.1.1 truth = rlc x.1.1 claimed) ||
          (decide (Check x.1.1 x.1.2 ((counts x.1.1 x.1.2).map fun c => decide (c % 2 = 1))) &&
            decide (FormHolds x.2 (rows x.1.1 x.1.2) bs (counts x.1.1 x.1.2)))).length
      ≤ (claimed.length - 1) * Sρ.length * S₂.length + S₁.length * Sρ.length * (K - 1) :=
  wrap_two_stage_sound Dsig.Piop.p61 K castNat_ext5_inj bs rows counts hK hlen hrow hc
    claimed truth hclen Check Rel link inner failed S₁ hS₁ Sρ S₂ hS₂

private theorem parities_of_blindedTrueCounts :
    ∀ (rows : List (List Bool)) (bs : List Bool) (masks : List Int),
      masks.length = rows.length →
      (blindedTrueCounts rows bs masks).map (fun c => decide (c % 2 = 1)) =
        rows.map fun es => gf2BitDot es bs
  | [], _, [], _ => rfl
  | es :: rows, bs, m :: masks, hlen => by
      simp only [blindedTrueCounts, trueCounts, List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨?_, parities_of_blindedTrueCounts rows bs masks (Nat.succ.inj hlen)⟩
      rw [parity_add_two_mul]
      exact (parity_of_count es bs _ rfl).symm

/-- **Blinded parity bridge soundness over `Ext5` (`crates/dsig-compress/src/bridge.rs`).**
For all but at most `K - 1` distinct challenges `η ∈ Ext5`, whenever the blinded linear form holds
and `|c_true_i + 2 m_i - c'_i| < p61`, the claimed blinded parities equal the true `GF(2)` inner
products of the committed bit table `bs`. -/
theorem blinded_bridge_sound
    (rows : List (List Bool)) (bs : List Bool) (masks blindedCounts : List Int)
    (hm_len : masks.length = rows.length)
    (hc_len : blindedCounts.length = rows.length)
    (hdiff : ∀ i (h1 : i < (blindedTrueCounts rows bs masks).length)
      (h2 : i < blindedCounts.length),
      -(Dsig.Piop.p61 : Int) < (blindedTrueCounts rows bs masks)[i] - blindedCounts[i] ∧
        (blindedTrueCounts rows bs masks)[i] - blindedCounts[i] < (Dsig.Piop.p61 : Int))
    (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun η => decide (BlindedFormHolds η rows bs masks blindedCounts)).length ≤ rows.length - 1 ∨
      blindedCounts.map (fun c => decide (c % 2 = 1)) = rows.map fun es => gf2BitDot es bs := by
  by_cases h : blindedCounts = blindedTrueCounts rows bs masks
  · right
    rw [h]
    exact parities_of_blindedTrueCounts rows bs masks hm_len
  · left
    exact blinded_bridge_bad_challenges_le_ext5 rows bs masks blindedCounts hm_len hc_len hdiff h S hS

/-- **Two-stage blinded outer wrap soundness over `(BinExt320, Ext5)`.**
Composes inner `GF(2^320)` batching (`γ ∈ BinExt320`) with the blinded parity bridge
(`η ∈ Ext5`, `c' = c + 2 m` with `|c + 2 m - c'| < p61`). -/
theorem blinded_wrap_two_stage_sound_ext5 {P : Type} (K : Nat)
    (bs : List Bool)
    (rows : Dsig.BinField.BinExt320 → P → List (List Bool))
    (masks blindedCounts : Dsig.BinField.BinExt320 → P → List Int)
    (hK : ∀ γ ρ, (rows γ ρ).length = K)
    (hm_len : ∀ γ ρ, (masks γ ρ).length = K)
    (hc_len : ∀ γ ρ, (blindedCounts γ ρ).length = K)
    (hdiff : ∀ γ ρ i (h1 : i < (blindedTrueCounts (rows γ ρ) bs (masks γ ρ)).length)
      (h2 : i < (blindedCounts γ ρ).length),
      -(Dsig.Piop.p61 : Int) <
        (blindedTrueCounts (rows γ ρ) bs (masks γ ρ))[i] - (blindedCounts γ ρ)[i] ∧
      (blindedTrueCounts (rows γ ρ) bs (masks γ ρ))[i] - (blindedCounts γ ρ)[i] <
        (Dsig.Piop.p61 : Int))
    (claimed truth : List Dsig.BinField.BinExt320) (hclen : claimed.length = truth.length)
    (Check : Dsig.BinField.BinExt320 → P → List Bool → Prop)
    [∀ γ ρ ps, Decidable (Check γ ρ ps)] (Rel : Prop)
    (link : ∀ γ ρ, Check γ ρ ((rows γ ρ).map fun es => gf2BitDot es bs) →
      rlc γ truth = rlc γ claimed)
    (inner : claimed = truth → Rel)
    (failed : ¬ Rel)
    (S₁ : List Dsig.BinField.BinExt320) (hS₁ : S₁.Nodup) (Sρ : List P)
    (S₂ : List Ext5) (hS₂ : S₂.Nodup) :
    ((pairs (pairs S₁ Sρ) S₂).filter fun x =>
        decide (rlc x.1.1 truth = rlc x.1.1 claimed) ||
          (decide (Check x.1.1 x.1.2 ((blindedCounts x.1.1 x.1.2).map fun c => decide (c % 2 = 1))) &&
            decide (BlindedFormHolds x.2 (rows x.1.1 x.1.2) bs (masks x.1.1 x.1.2)
              (blindedCounts x.1.1 x.1.2)))).length
      ≤ (claimed.length - 1) * Sρ.length * S₂.length + S₁.length * Sρ.length * (K - 1) := by
  have hne : claimed ≠ truth := fun h => failed (inner h)
  have h1 := batch_bad_challenges_le claimed truth hclen hne S₁ hS₁
  have h2 := two_stage_bad_le S₂ (fun gp : Dsig.BinField.BinExt320 × P => decide (rlc gp.1 truth = rlc gp.1 claimed))
    (fun gp η => decide (Check gp.1 gp.2 ((blindedCounts gp.1 gp.2).map fun c => decide (c % 2 = 1))) &&
      decide (BlindedFormHolds η (rows gp.1 gp.2) bs (masks gp.1 gp.2) (blindedCounts gp.1 gp.2)))
    (K - 1) (pairs S₁ Sρ) (by
      intro gp _ hγ
      obtain ⟨γ, ρ⟩ := gp
      have hfalse : ¬ rlc γ truth = rlc γ claimed := of_decide_eq_false hγ
      by_cases hchk : Check γ ρ ((blindedCounts γ ρ).map fun c => decide (c % 2 = 1))
      · have hfilter : (S₂.filter fun η =>
            decide (Check γ ρ ((blindedCounts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (BlindedFormHolds η (rows γ ρ) bs (masks γ ρ) (blindedCounts γ ρ))) =
            S₂.filter fun η => decide (BlindedFormHolds η (rows γ ρ) bs (masks γ ρ) (blindedCounts γ ρ)) := by
          apply List.filter_congr
          intro η _
          simp [hchk]
        show (S₂.filter fun η =>
            decide (Check γ ρ ((blindedCounts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (BlindedFormHolds η (rows γ ρ) bs (masks γ ρ) (blindedCounts γ ρ))).length ≤ K - 1
        rw [hfilter]
        rcases blinded_bridge_sound (rows γ ρ) bs (masks γ ρ) (blindedCounts γ ρ)
          ((hm_len γ ρ).trans (hK γ ρ).symm) ((hc_len γ ρ).trans (hK γ ρ).symm)
          (hdiff γ ρ) S₂ hS₂ with h | h
        · rw [hK γ ρ] at h
          exact h
        · exact absurd (link γ ρ (h ▸ hchk)) hfalse
      · have hnone : (S₂.filter fun η =>
            decide (Check γ ρ ((blindedCounts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (BlindedFormHolds η (rows γ ρ) bs (masks γ ρ) (blindedCounts γ ρ))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro η _
          simp [hchk]
        show (S₂.filter fun η =>
            decide (Check γ ρ ((blindedCounts γ ρ).map fun c => decide (c % 2 = 1))) &&
              decide (BlindedFormHolds η (rows γ ρ) bs (masks γ ρ) (blindedCounts γ ρ))).length ≤ K - 1
        rw [hnone]
        exact Nat.zero_le _)
  have hbad1 : ((pairs S₁ Sρ).filter fun gp : Dsig.BinField.BinExt320 × P =>
      decide (rlc gp.1 truth = rlc gp.1 claimed)).length
      = (S₁.filter fun γ => decide (rlc γ truth = rlc γ claimed)).length * Sρ.length :=
    filter_pairs_fst_length (fun γ => decide (rlc γ truth = rlc γ claimed)) Sρ S₁
  have hpl : (pairs S₁ Sρ).length = S₁.length * Sρ.length := by
    have h := filter_pairs_fst_length (fun _ : Dsig.BinField.BinExt320 => true) Sρ S₁
    have e1 : (pairs S₁ Sρ).filter (fun _ => true) = pairs S₁ Sρ :=
      List.filter_eq_self.mpr fun _ _ => rfl
    have e2 : S₁.filter (fun _ => true) = S₁ := List.filter_eq_self.mpr fun _ _ => rfl
    rw [e1, e2] at h
    exact h
  rw [hbad1, hpl] at h2
  have hmul : (S₁.filter fun γ => decide (rlc γ truth = rlc γ claimed)).length * Sρ.length * S₂.length
      ≤ (claimed.length - 1) * Sρ.length * S₂.length :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  exact Nat.le_trans h2 (Nat.add_le_add_right hmul _)

/-- Deployed `Ext5` challenge field size exceeds `2^304`, and deployed `bridge.rs` parameters
(`l1 <= 31`, `BRIDGE_MASK_MAX = 2^31`, `|m_ext| <= 2^50`) stay strictly below `p61` without wrap. -/
theorem deployed_ext5_and_bridge_bounds :
    2 ^ 304 < Dsig.Piop.p61 ^ 5 ∧
      (2 ^ 31 : Int) + 2 * (2 ^ 31) + 2 * (2 ^ 50) < (Dsig.Piop.p61 : Int) := by
  decide +kernel

end Dsig.Crypto.OuterWrap
