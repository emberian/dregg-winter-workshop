-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms

/-!
# Dealerless `(2, 5)` and `(1, 3)` Replicated Secret Sharing for Private Orders

Formal algebraic core for dealerless correlated-randomness generation across a five-producer
committee (`(2, 5)` CNF replicated secret sharing over the `10` excluded pairs of `Fin 5`,
with each producer holding `6` seeds) and the companion three-party trio (`(1, 3)` RSS):

1. **Exact Local Multiplication & Roster Conversion** (over any `LawfulCommRing R`, covering
   `GF(2)`, `GF(2^64)`, `GF(2^128)`, `GF(2^320)`, and `F_{Q1}`):
   - Every pair of excluded `2`-subsets `(t, u)` has a deterministic owner `pairOwner t u : Fin 5`
     holding both `t` and `u`, so `∑ p, localMulShare x y p = rssSum x * rssSum y` with zero
     communication (`local_mul_sum_eq`).
   - One round of two-recipient resharing (`reshareTerm`) promotes additive shares back to
     degree-`1` `(2, 5)` RSS (`reshare5_sum_eq`, `mulAndReshare5_sum_eq`).
   - Any `3`-of-`5` or `4`-of-`5` clearing roster (in any permutation) converts any degree-`1`
     `(2, 5)` RSS value to additive shares locally (`rss_to_trio_sum_eq`,
     `rss_to_any_trio_exact_and_secret`, `rss_to_any_quad_exact_and_secret`).
2. **Exact `2`-Colluder Secrecy Bijections** (explicit two-sided bijections in the ideal
   independent-pad model; standard Lean axioms only via `#assert_std_axioms`; in Rust,
   `TurboShake256`-expanded streams instantiate the hidden seed's outputs via PRG
   indistinguishability):
   - `degree1_mask_coalition_bijection`, `rss_to_any_trio_exact_and_secret`, and
     `rss_to_any_quad_exact_and_secret`: for every `2`-party coalition `c : Fin 10`, any
     secret shift `δ : R`, and ANY distinct `3`-of-`5` or `4`-of-`5` roster in any order,
     `shiftRss c δ` shifts `rssSum x` by `δ` while keeping every component visible to `c`
     and both colluders' converted clearing shares bit-for-bit identical.
   - `reshare5_product_coalition_bijection` and `mulAndReshare5_coalition_bijection`: for
     every `2`-party coalition `c : Fin 10` and any secret shifts `δx, δy : R`, an explicit
     two-sided bijection on `(x, y, pads)` shifts the product to `(rssSum x + δx)(rssSum y + δy)`
     while keeping every component of `x, y`, every pad, every reshare wire message visible
     to `c` across all `5` senders, AND both colluders' converted `3`-of-`5` clearing shares
     (`mulAndReshare5_trio_secret`) bit-for-bit identical.
   - `zeroShare5_exact_and_coalition_bijection`, `opened_zero_check_coalition_bijection`, and
     `masked_open_coalition_bijection`: the `5`-party zero-share sums to `0` and provides an
     explicit two-sided bijection on the hidden seed `w c` keeping ALL FIVE broadcast opened
     check shares (`D_0..D_4` and `T_0..T_4`) and masked opening `V` bit-for-bit identical
     under secret shifts.
3. **Active Security — Shifted Shares and Wrong Products Caught**:
   - `unanimous_open_catches_any_shift`: given a single canonical (non-equivocating) report
     per party (enforced in Rust by Ed25519-signed broadcast and transcript digest agreement),
     any shifted component reported by a `2`-party coalition during unanimous `(2, 5)` RSS
     opening violates agreement with an honest holder (`0%` forgery).
   - `batched_mac_check_roots_le_len`, `batched_product_check_sound`, and
     `batched_triple_check_complete`: over any `LawfulIntegralDomain R`, for any candidate
     triples AND candidate MACs (with no unverified MAC premise), any wrong triple `c_k ≠ a_k * b_k`
     either triggers a nonzero MAC error (caught by `D = 0` for all but at most `2M` challenges)
     or satisfies exact MACs and is caught by `T = 0` (at most `M - 1` bad challenges and at most
     ONE secret MAC key `Δ` per good challenge and adversarial shift `ε_T`).
4. **Companion `(1, 3)` Trio and `N = 4, d = 2` Barrier**:
   - `trio3_local_mul_and_secrecy` proves local product exactness and the explicit two-sided
     `1`-colluder secrecy bijection for `(1, 3)` RSS.
   - `four_party_d2_no_local_holder` certifies over explicit `exclPair4` / `holds4` predicates
     that `4` online producers cannot perform local `2`-private RSS multiplication (`2d = 4 ≮ 4`).
-/

namespace PanZk.Pool.FlowZeroLeakRss

open Dsig.Piop
open Dsig.Piop.CommRingOps
open Dsig.Piop.LawfulCommRing

set_option autoImplicit false

/-! ## 1. Finite Ring-Sum Algebra over Any `LawfulCommRing` -/

/-- Sum of a list of ring elements in any `CommRingOps R`. -/
def ringSum {R : Type} [CommRingOps R] : List R → R
  | [] => zero
  | x :: xs => add x (ringSum xs)

private theorem ringSum_nil {R : Type} [CommRingOps R] :
    ringSum ([] : List R) = zero := rfl

private theorem ringSum_cons {R : Type} [CommRingOps R] (x : R) (xs : List R) :
    ringSum (x :: xs) = add x (ringSum xs) := rfl

private theorem ringSum_append {R : Type} [LawfulCommRing R] (l1 l2 : List R) :
    ringSum (l1 ++ l2) = add (ringSum l1) (ringSum l2) := by
  induction l1 with
  | nil => simp [ringSum, zero_add]
  | cons x xs ih => simp [ringSum, ih, add_assoc]

private theorem ringSum_map_zero {R : Type} [LawfulCommRing R] {α : Type} (l : List α) :
    ringSum (l.map fun _ => (zero : R)) = zero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ringSum, ih, zero_add]

private theorem ringSum_map_add {R : Type} [LawfulCommRing R] {α : Type}
    (l : List α) (f g : α → R) :
    ringSum (l.map fun a => add (f a) (g a)) =
      add (ringSum (l.map f)) (ringSum (l.map g)) := by
  induction l with
  | nil => simp [ringSum, zero_add]
  | cons a xs ih =>
    simp only [List.map_cons, ringSum, ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a) (ringSum (xs.map f)),
        add_assoc (ringSum (xs.map f)), ← add_assoc]

private theorem ringSum_map_mul_left {R : Type} [LawfulCommRing R] {α : Type}
    (c : R) (l : List α) (f : α → R) :
    mul c (ringSum (l.map f)) = ringSum (l.map fun a => mul c (f a)) := by
  induction l with
  | nil => exact mul_zero c
  | cons a xs ih => simp only [List.map_cons, ringSum, left_distrib, ih]

private theorem ringSum_map_mul_right {R : Type} [LawfulCommRing R] {α : Type}
    (l : List α) (f : α → R) (c : R) :
    mul (ringSum (l.map f)) c = ringSum (l.map fun a => mul (f a) c) := by
  rw [mul_comm, ringSum_map_mul_left]
  congr 1
  refine List.map_congr_left fun a _ => mul_comm c (f a)

private theorem ringSum_map_congr {R : Type} [CommRingOps R] {α : Type}
    {l : List α} {f g : α → R} (h : ∀ a ∈ l, f a = g a) :
    ringSum (l.map f) = ringSum (l.map g) := by
  rw [List.map_congr_left h]

private theorem ringSum_ite_eq {R : Type} [LawfulCommRing R] {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (k : α) (hk : k ∈ l) (v : R) :
    ringSum (l.map fun x => if x = k then v else zero) = v := by
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, ringSum]
    by_cases hxk : x = k
    · subst hxk
      have hzero : ringSum (xs.map fun y => if y = x then v else zero) = zero := by
        calc ringSum (xs.map fun y => if y = x then v else zero)
            = ringSum (xs.map fun _ => (zero : R)) := by
              refine ringSum_map_congr fun y hy => ?_
              have hne : y ≠ x := fun he => hnd'.1 (he ▸ hy)
              simp [hne]
          _ = zero := ringSum_map_zero xs
      simp [hzero, add_zero]
    · have hkxs : k ∈ xs := by
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact absurd rfl hxk
        · exact hmem
      simp [hxk, ih hnd'.2 hkxs, zero_add]

private theorem ringSum_ite_not_mem {R : Type} [LawfulCommRing R] {α : Type} [DecidableEq α]
    (l : List α) (k : α) (hk : k ∉ l) (v : R) :
    ringSum (l.map fun x => if x = k then v else zero) = zero := by
  calc ringSum (l.map fun x => if x = k then v else zero)
      = ringSum (l.map fun _ => (zero : R)) := by
        refine ringSum_map_congr fun y hy => ?_
        have hne : y ≠ k := fun he => hk (he ▸ hy)
        simp [hne]
    _ = zero := ringSum_map_zero l

private theorem ringSum_swap {R : Type} [LawfulCommRing R] {α β : Type}
    (l1 : List α) (l2 : List β) (f : α → β → R) :
    ringSum (l1.map fun a => ringSum (l2.map fun b => f a b)) =
      ringSum (l2.map fun b => ringSum (l1.map fun a => f a b)) := by
  induction l1 with
  | nil => simp [ringSum, ringSum_map_zero]
  | cons a xs ih =>
    simp only [List.map_cons, ringSum, ih]
    rw [ringSum_map_add]

private theorem ringSum_partition {R : Type} [LawfulCommRing R] {α β : Type} [DecidableEq β]
    (l : List α) (bs : List β) (hnd : bs.Nodup) (owner : α → β)
    (hmem : ∀ a ∈ l, owner a ∈ bs) (f : α → R) :
    ringSum (bs.map fun b => ringSum (l.map fun a => if owner a = b then f a else zero)) =
      ringSum (l.map f) := by
  rw [ringSum_swap]
  refine ringSum_map_congr fun a ha => ?_
  have h1 : (bs.map fun b => if owner a = b then f a else zero) =
      (bs.map fun b => if b = owner a then f a else zero) :=
    List.map_congr_left fun b _ => by
      by_cases h : owner a = b
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [h1]
  exact ringSum_ite_eq bs hnd (owner a) (hmem a ha) (f a)

private theorem ringSum_flatMap {R : Type} [LawfulCommRing R] {α β : Type}
    (l1 : List α) (l2 : List β) (f : α × β → R) :
    ringSum ((l1.flatMap fun a => l2.map fun b => (a, b)).map f) =
      ringSum (l1.map fun a => ringSum (l2.map fun b => f (a, b))) := by
  induction l1 with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, ringSum_append, ringSum, ih]

private theorem add_sub_cancel_right' {R : Type} [LawfulCommRing R] (a b : R) :
    add (sub a b) b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

private theorem add_neg_cancel_right' {R : Type} [LawfulCommRing R] (a b : R) :
    add (add a b) (neg b) = a := by
  rw [add_assoc, add_right_neg, add_zero]

private theorem sub_add_same_cancel {R : Type} [LawfulCommRing R] (z s δ : R) :
    sub (add z δ) (add s δ) = sub z s := by
  have hneg : neg (add s δ) = add (neg s) (neg δ) := by
    apply add_left_cancel (a := add s δ)
    rw [add_right_neg, add_assoc, ← add_assoc δ, add_comm δ (neg s), add_assoc (neg s),
        add_right_neg, add_zero, add_right_neg]
  rw [sub_eq_add_neg, sub_eq_add_neg, hneg, add_assoc, ← add_assoc δ, add_comm δ (neg s),
      add_assoc (neg s), add_right_neg, add_zero]

private theorem neg_add_distrib' {R : Type} [LawfulCommRing R] (a b : R) :
    neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_right_neg, add_assoc, ← add_assoc b, add_comm b (neg a), add_assoc (neg a),
      add_right_neg, add_zero, add_right_neg]

private theorem neg_neg' {R : Type} [LawfulCommRing R] (a : R) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_right_neg, add_left_neg]

private theorem sub_antisym' {R : Type} [LawfulCommRing R] (a b : R) :
    sub b a = neg (sub a b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib', neg_neg', add_comm]

private theorem sub_eq_zero_iff' {R : Type} [LawfulCommRing R] (a b : R) :
    sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => add u b) h
    rw [add_sub_cancel_right', zero_add] at h1
    exact h1
  · intro h
    subst h
    rw [sub_eq_add_neg, add_right_neg]

/-! ## 2. Combinatorics of the `10` Excluded Pairs of `Fin 5` -/

/-- Canonical list of all `5` producers. -/
def fin5 : List (Fin 5) := [0, 1, 2, 3, 4]

/-- Canonical list of all `10` excluded-pair indices. -/
def fin10 : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Canonical list of all `100` ordered pairs `(t, u) ∈ Fin 10 × Fin 10`. -/
def allPairs10 : List (Fin 10 × Fin 10) :=
  fin10.flatMap fun t => fin10.map fun u => (t, u)

/-- The `10` excluded `2`-subsets `T = (a, b)` (`a < b`) of `Fin 5`. -/
def exclPair : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (1, 4)
  | ⟨7, _⟩ => (2, 3)
  | ⟨8, _⟩ => (2, 4)
  | ⟨9, _⟩ => (3, 4)

/-- Whether producer `p` is excluded from set `t` (i.e., does NOT hold seed `S_t`). -/
def inExcl (p : Fin 5) (t : Fin 10) : Bool :=
  (exclPair t).1 == p || (exclPair t).2 == p

/-- Whether producer `p` holds seed `S_t` (`p ∈ [5] \ T`). -/
def holds (p : Fin 5) (t : Fin 10) : Bool :=
  !(inExcl p t)

/-- Whether the `2`-party coalition `c` (consisting of `(exclPair c).1` and `(exclPair c).2`)
sees component `t` (at least one member of `c` holds `t`). -/
def coalitionSees (c t : Fin 10) : Bool :=
  holds (exclPair c).1 t || holds (exclPair c).2 t

/-- Designated cyclic reshare target pair `T^*_i = {(i + 3) mod 5, (i + 4) mod 5}` for sender `i`.
Held by `{i, (i + 1) mod 5, (i + 2) mod 5}`. -/
def targetPair : Fin 5 → Fin 10
  | ⟨0, _⟩ => 9 -- (3, 4), held by {0, 1, 2}
  | ⟨1, _⟩ => 3 -- (0, 4), held by {1, 2, 3}
  | ⟨2, _⟩ => 0 -- (0, 1), held by {2, 3, 4}
  | ⟨3, _⟩ => 4 -- (1, 2), held by {3, 4, 0}
  | ⟨4, _⟩ => 7 -- (2, 3), held by {4, 0, 1}

/-- Deterministic owner `p ∈ [5] \ (T ∪ U)` assigned to cross-term `(t, u)`.
Scans cyclically from `(t + u) mod 5` so every cross-term is local. -/
def pairOwner (t u : Fin 10) : Fin 5 :=
  let start := (t.val + u.val) % 5
  let p0 : Fin 5 := ⟨start % 5, Nat.mod_lt _ (by decide)⟩
  let p1 : Fin 5 := ⟨(start + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let p2 : Fin 5 := ⟨(start + 2) % 5, Nat.mod_lt _ (by decide)⟩
  let p3 : Fin 5 := ⟨(start + 3) % 5, Nat.mod_lt _ (by decide)⟩
  let p4 : Fin 5 := ⟨(start + 4) % 5, Nat.mod_lt _ (by decide)⟩
  if holds p0 t && holds p0 u then p0
  else if holds p1 t && holds p1 u then p1
  else if holds p2 t && holds p2 u then p2
  else if holds p3 t && holds p3 u then p3
  else p4

/-- Local additive owner inside any `3`-party clearing roster `[a, b, c]` for component `t`. -/
def rosterOwner (a b c : Fin 5) (t : Fin 10) : Fin 5 :=
  if holds a t then a else if holds b t then b else c

/-- Local additive owner inside any `4`-party clearing roster `[a, b, c, d]` for component `t`. -/
def rosterOwner4 (a b c d : Fin 5) (t : Fin 10) : Fin 5 :=
  if holds a t then a else if holds b t then b else if holds c t then c else d

/-- The three sorted holders `(p0, p1, p2)` of excluded pair `t` (`p0 < p1 < p2`). -/
def holders3 : Fin 10 → Fin 5 × Fin 5 × Fin 5
  | ⟨0, _⟩ => (2, 3, 4)
  | ⟨1, _⟩ => (1, 3, 4)
  | ⟨2, _⟩ => (1, 2, 4)
  | ⟨3, _⟩ => (1, 2, 3)
  | ⟨4, _⟩ => (0, 3, 4)
  | ⟨5, _⟩ => (0, 2, 4)
  | ⟨6, _⟩ => (0, 2, 3)
  | ⟨7, _⟩ => (0, 1, 4)
  | ⟨8, _⟩ => (0, 1, 3)
  | ⟨9, _⟩ => (0, 1, 2)

/-- Canonical honest holder of component `t` outside any `2`-party coalition `c`. -/
def honestHolder (c t : Fin 10) : Fin 5 :=
  let (h0, h1, h2) := holders3 c
  if holds h0 t then h0 else if holds h1 t then h1 else h2

theorem fin5_nodup : fin5.Nodup := by decide
theorem fin10_nodup : fin10.Nodup := by decide
theorem mem_fin5 (p : Fin 5) : p ∈ fin5 := by revert p; decide
theorem mem_fin10 (t : Fin 10) : t ∈ fin10 := by revert t; decide

private theorem holds_excl_left (c : Fin 10) : holds (exclPair c).1 c = false := by revert c; decide
private theorem holds_excl_right (c : Fin 10) : holds (exclPair c).2 c = false := by revert c; decide

private theorem holds_false_iff (p : Fin 5) (c : Fin 10) :
    holds p c = false ↔ p = (exclPair c).1 ∨ p = (exclPair c).2 := by
  revert p c; decide

private theorem fin5_partition_by_coalition (c : Fin 10) :
    let a := (exclPair c).1
    let b := (exclPair c).2
    let (h0, h1, h2) := holders3 c
    a ≠ b ∧ a ≠ h0 ∧ a ≠ h1 ∧ a ≠ h2 ∧ b ≠ h0 ∧ b ≠ h1 ∧ b ≠ h2 ∧
    h0 ≠ h1 ∧ h0 ≠ h2 ∧ h1 ≠ h2 ∧
    ∀ p : Fin 5, p = a ∨ p = b ∨ p = h0 ∨ p = h1 ∨ p = h2 := by
  revert c; decide

/-- Basic `(2, 5)` combinatorics: `6` seeds per producer, `3` holders per set,
coalition `c` sees `t ↔ t ≠ c`, every cross-term `(t, u)` is local to `pairOwner t u`,
and every `t` has an honest holder outside every coalition `c`. -/
theorem rss5_combinatorics :
    (∀ p : Fin 5, (fin10.filter (holds p)).length = 6) ∧
    (∀ t : Fin 10, (fin5.filter fun p => holds p t).length = 3) ∧
    (∀ c t : Fin 10, coalitionSees c t = decide (t ≠ c)) ∧
    (∀ t u : Fin 10, holds (pairOwner t u) t = true ∧ holds (pairOwner t u) u = true) ∧
    (∀ i : Fin 5, holds i (targetPair i) = true) ∧
    (∀ c t : Fin 10, holds (honestHolder c t) c = true ∧ holds (honestHolder c t) t = true) := by
  decide

theorem rosterOwner_holds (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Fin 10) :
    holds (rosterOwner a b c t) t = true ∧ rosterOwner a b c t ∈ [a, b, c] := by
  revert a b c t hab hac hbc
  decide

theorem rosterOwner4_holds (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (_hbd : b ≠ d) (_hcd : c ≠ d)
    (t : Fin 10) :
    holds (rosterOwner4 a b c d t) t = true ∧ rosterOwner4 a b c d t ∈ [a, b, c, d] := by
  unfold rosterOwner4
  by_cases ha : holds a t = true
  · simp [ha]
  · have haf : holds a t = false := Bool.eq_false_iff.mpr ha
    by_cases hb : holds b t = true
    · simp [haf, hb]
    · have hbf : holds b t = false := Bool.eq_false_iff.mpr hb
      have hrc : holds c t = true := by
        cases hct : holds c t with
        | true => rfl
        | false =>
          rcases (holds_false_iff a t).mp haf with ha1 | ha2 <;>
          rcases (holds_false_iff b t).mp hbf with hb1 | hb2 <;>
          rcases (holds_false_iff c t).mp hct with hc1 | hc2
          · exact absurd (ha1.trans hb1.symm) hab
          · exact absurd (ha1.trans hb1.symm) hab
          · exact absurd (ha1.trans hc1.symm) hac
          · exact absurd (hb2.trans hc2.symm) hbc
          · exact absurd (hb1.trans hc1.symm) hbc
          · exact absurd (ha2.trans hc2.symm) hac
          · exact absurd (ha2.trans hb2.symm) hab
          · exact absurd (ha2.trans hb2.symm) hab
      simp [haf, hbf, hrc]

theorem holders3_spec (t : Fin 10) :
    let (p0, p1, p2) := holders3 t
    p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
    holds p0 t = true ∧ holds p1 t = true ∧ holds p2 t = true := by
  revert t
  decide

/-! ## 3. Exact Local Multiplication, Resharing, and `5 → 3` Conversion -/

/-- Sum of all `10` `(2, 5)` RSS components. -/
def rssSum {R : Type} [CommRingOps R] (x : Fin 10 → R) : R :=
  ringSum (fin10.map x)

/-- Producer `p`'s local degree-`2` additive share of `rssSum x * rssSum y` (zero communication). -/
def localMulShare {R : Type} [CommRingOps R] (x y : Fin 10 → R) (p : Fin 5) : R :=
  ringSum (allPairs10.map fun tu => if pairOwner tu.1 tu.2 = p then mul (x tu.1) (y tu.2) else zero)

/-- **Local Multiplication Exactness**: summing the `5` local shares equals the exact product
`rssSum x * rssSum y` over any `LawfulCommRing R`. -/
theorem local_mul_sum_eq {R : Type} [LawfulCommRing R] (x y : Fin 10 → R) :
    ringSum (fin5.map (localMulShare x y)) = mul (rssSum x) (rssSum y) := by
  have hpart : ringSum (fin5.map (localMulShare x y)) =
      ringSum (allPairs10.map fun tu => mul (x tu.1) (y tu.2)) :=
    ringSum_partition allPairs10 fin5 fin5_nodup (fun tu => pairOwner tu.1 tu.2)
      (fun _ _ => mem_fin5 _) (fun tu => mul (x tu.1) (y tu.2))
  rw [hpart, allPairs10, ringSum_flatMap]
  unfold rssSum
  rw [ringSum_map_mul_right]
  refine ringSum_map_congr fun t _ => ?_
  rw [ringSum_map_mul_left]

/-- Local additive share of a degree-`1` `(2, 5)` RSS value when converting to clearing trio `[a, b, c]`. -/
def rssToTrioShare {R : Type} [CommRingOps R] (a b c : Fin 5) (x : Fin 10 → R) (p : Fin 5) : R :=
  ringSum (fin10.map fun t => if rosterOwner a b c t = p then x t else zero)

/-- Local additive share of a degree-`1` `(2, 5)` RSS value when converting to clearing quad `[a, b, c, d]`. -/
def rssToQuadShare {R : Type} [CommRingOps R] (a b c d : Fin 5) (x : Fin 10 → R) (p : Fin 5) : R :=
  ringSum (fin10.map fun t => if rosterOwner4 a b c d t = p then x t else zero)

/-- **Zero-Communication `5 → 3` Conversion Exactness**: any `3` distinct producers `[a, b, c]`
locally convert any `(2, 5)` RSS value into `3`-party additive shares with exact sum `rssSum x`. -/
theorem rss_to_trio_sum_eq {R : Type} [LawfulCommRing R]
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 10 → R) :
    ringSum ([a, b, c].map (rssToTrioShare a b c x)) = rssSum x := by
  have hnd : ([a, b, c] : List (Fin 5)).Nodup := by
    simp [hab, hac, hbc]
  exact ringSum_partition fin10 [a, b, c] hnd (rosterOwner a b c)
    (fun t _ => (rosterOwner_holds a b c hab hac hbc t).2) x

/-- **Zero-Communication `5 → 4` Conversion Exactness**: any `4` distinct producers `[a, b, c, d]`
locally convert any `(2, 5)` RSS value into `4`-party additive shares with exact sum `rssSum x`. -/
theorem rss_to_quad_sum_eq {R : Type} [LawfulCommRing R]
    (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x : Fin 10 → R) :
    ringSum ([a, b, c, d].map (rssToQuadShare a b c d x)) = rssSum x := by
  have hnd : ([a, b, c, d] : List (Fin 5)).Nodup := by
    simp [hab, hac, had, hbc, hbd, hcd]
  exact ringSum_partition fin10 [a, b, c, d] hnd (rosterOwner4 a b c d)
    (fun t _ => (rosterOwner4_holds a b c d hab hac had hbc hbd hcd t).2) x

/-- Sum of sender `i`'s `5` PRG pads for sets `u ≠ targetPair i` held by `i`. -/
def resharePadSum {R : Type} [CommRingOps R] (i : Fin 5) (pads : Fin 10 → R) : R :=
  ringSum (fin10.map fun u => if holds i u && u != targetPair i then pads u else zero)

/-- Sender `i`'s `1`-round, `2`-recipient `(2, 5)` RSS resharing of additive value `z_i`:
- `0` on the `4` sets containing `i`,
- `pads t` on the `5` seed-derived sets held by `i` other than `targetPair i`,
- `z_i - resharePadSum i pads` on `targetPair i` (sent only to the `2` peers holding `targetPair i`). -/
def reshareTerm {R : Type} [CommRingOps R] (i : Fin 5) (z : R) (pads : Fin 10 → R) (t : Fin 10) : R :=
  if t = targetPair i then sub z (resharePadSum i pads)
  else if holds i t then pads t
  else zero

/-- Combined `(2, 5)` RSS sharing after all `5` producers reshare their additive shares `z 0..4`. -/
def reshareAll5 {R : Type} [CommRingOps R] (z : Fin 5 → R) (pads : Fin 5 → Fin 10 → R) (t : Fin 10) : R :=
  ringSum (fin5.map fun i => reshareTerm i (z i) (pads i) t)

/-- Full `1`-round local multiplication + `(2, 5)` RSS resharing. -/
def mulAndReshare5 {R : Type} [CommRingOps R] (x y : Fin 10 → R) (pads : Fin 5 → Fin 10 → R) : Fin 10 → R :=
  reshareAll5 (localMulShare x y) pads

/-- **Single-Sender Resharing Exactness**: `rssSum (reshareTerm i z pads) = z`. -/
theorem reshareTerm_sum_eq {R : Type} [LawfulCommRing R] (i : Fin 5) (z : R) (pads : Fin 10 → R) :
    rssSum (reshareTerm i z pads) = z := by
  unfold rssSum reshareTerm
  have hsplit : ∀ t : Fin 10,
      (if t = targetPair i then sub z (resharePadSum i pads) else if holds i t then pads t else zero) =
      add (if t = targetPair i then sub z (resharePadSum i pads) else zero)
          (if holds i t && t != targetPair i then pads t else zero) := by
    intro t
    by_cases ht : t = targetPair i
    · subst ht; simp [add_zero]
    · have hne : (t != targetPair i) = true := bne_iff_ne.mpr ht
      simp [ht, hne, zero_add]
  rw [ringSum_map_congr (fun t _ => hsplit t), ringSum_map_add]
  rw [ringSum_ite_eq fin10 fin10_nodup (targetPair i) (mem_fin10 _)]
  exact add_sub_cancel_right' z (resharePadSum i pads)

/-- **`5`-Party Product-and-Reshare Exactness**: `rssSum (mulAndReshare5 x y pads) = rssSum x * rssSum y`. -/
theorem mulAndReshare5_sum_eq {R : Type} [LawfulCommRing R]
    (x y : Fin 10 → R) (pads : Fin 5 → Fin 10 → R) :
    rssSum (mulAndReshare5 x y pads) = mul (rssSum x) (rssSum y) := by
  unfold mulAndReshare5 rssSum reshareAll5
  rw [ringSum_swap]
  have hinner : ringSum (fin5.map fun i => ringSum (fin10.map fun t => reshareTerm i (localMulShare x y i) (pads i) t)) =
      ringSum (fin5.map (localMulShare x y)) :=
    ringSum_map_congr fun i _ => reshareTerm_sum_eq i (localMulShare x y i) (pads i)
  rw [hinner]
  exact local_mul_sum_eq x y

/-! ## 4. Exact `2`-Colluder Secrecy Bijections (Degree-1 Masks, Reshared Products, Zero-Shares) -/

/-- Explicit bijection shifting a `(2, 5)` RSS value's secret by `δ` exclusively in the
component `c` invisible to coalition `c`. -/
def shiftRss {R : Type} [CommRingOps R] (c : Fin 10) (δ : R) (x : Fin 10 → R) (t : Fin 10) : R :=
  if t = c then add (x t) δ else x t

/-- **Degree-`1` Mask `2`-Colluder Independence Bijection (and `5 → 3` Preservation)**:
For any `2`-party coalition `c : Fin 10`, any shift `δ : R`, and any honest third party `h`
forming a `3`-party clearing roster with `c`, `shiftRss c δ` is an explicit two-sided bijection
that shifts the secret by `δ` while keeping every component visible to `c` AND both colluders'
converted `3`-party additive shares bit-for-bit identical. -/
theorem degree1_mask_coalition_bijection {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δ : R) (x : Fin 10 → R) (h : Fin 5) (hh : holds h c = true) :
    let a := (exclPair c).1
    let b := (exclPair c).2
    shiftRss c (neg δ) (shiftRss c δ x) = x ∧
    shiftRss c δ (shiftRss c (neg δ) x) = x ∧
    rssSum (shiftRss c δ x) = add (rssSum x) δ ∧
    (∀ t : Fin 10, coalitionSees c t = true → shiftRss c δ x t = x t) ∧
    rssToTrioShare a b h (shiftRss c δ x) a = rssToTrioShare a b h x a ∧
    rssToTrioShare a b h (shiftRss c δ x) b = rssToTrioShare a b h x b ∧
    rssToTrioShare a b h (shiftRss c δ x) h = add (rssToTrioShare a b h x h) δ := by
  intro a b
  have hinv1 : shiftRss c (neg δ) (shiftRss c δ x) = x := by
    funext t; unfold shiftRss
    by_cases ht : t = c
    · subst ht; simp [add_neg_cancel_right']
    · simp [ht]
  have hinv2 : shiftRss c δ (shiftRss c (neg δ) x) = x := by
    funext t; unfold shiftRss
    by_cases ht : t = c
    · subst ht; simp [add_assoc, add_left_neg, add_zero]
    · simp [ht]
  have hsum : rssSum (shiftRss c δ x) = add (rssSum x) δ := by
    unfold rssSum shiftRss
    have hsplit : ∀ t : Fin 10,
        (if t = c then add (x t) δ else x t) = add (x t) (if t = c then δ else zero) := by
      intro t; by_cases ht : t = c <;> simp [ht, add_zero]
    rw [ringSum_map_congr (fun t _ => hsplit t), ringSum_map_add,
        ringSum_ite_eq fin10 fin10_nodup c (mem_fin10 c)]
  have hview : ∀ t : Fin 10, coalitionSees c t = true → shiftRss c δ x t = x t := by
    intro t ht
    have hne : t ≠ c := of_decide_eq_true (rss5_combinatorics.2.2.1 c t ▸ ht)
    simp [shiftRss, hne]
  have howner : rosterOwner a b h c = h ∧ h ≠ a ∧ h ≠ b := by
    have ha : holds a c = false := holds_excl_left c
    have hb : holds b c = false := holds_excl_right c
    have hna : h ≠ a := by
      intro he; subst he; rw [ha] at hh; cases hh
    have hnb : h ≠ b := by
      intro he; subst he; rw [hb] at hh; cases hh
    exact ⟨by simp [rosterOwner, ha, hb], hna, hnb⟩
  have hta : rssToTrioShare a b h (shiftRss c δ x) a = rssToTrioShare a b h x a := by
    unfold rssToTrioShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [howner.1, howner.2.1]
    · simp [shiftRss, ht]
  have htb : rssToTrioShare a b h (shiftRss c δ x) b = rssToTrioShare a b h x b := by
    unfold rssToTrioShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [howner.1, howner.2.2]
    · simp [shiftRss, ht]
  have hth : rssToTrioShare a b h (shiftRss c δ x) h = add (rssToTrioShare a b h x h) δ := by
    unfold rssToTrioShare
    have hsplit : ∀ t : Fin 10,
        (if rosterOwner a b h t = h then shiftRss c δ x t else zero) =
        add (if rosterOwner a b h t = h then x t else zero) (if t = c then δ else zero) := by
      intro t
      by_cases ht : t = c
      · subst ht; simp [howner.1, shiftRss]
      · simp [shiftRss, ht, add_zero]
    rw [ringSum_map_congr (fun t _ => hsplit t), ringSum_map_add,
        ringSum_ite_eq fin10 fin10_nodup c (mem_fin10 c)]
  exact ⟨hinv1, hinv2, hsum, hview, hta, htb, hth⟩

/-- **Arbitrary `3`-of-`5` Roster Conversion Exactness & `2`-Colluder Secrecy**:
For EVERY `2`-party coalition `c : Fin 10`, EVERY shift `δ : R`, and EVERY distinct `3`-of-`5`
roster `[r0, r1, r2]` in ANY permutation (containing `0`, `1`, or `2` colluders), `shiftRss c δ`
keeps BOTH colluders' converted additive shares bit-for-bit identical while shifting the `3`-party
sum by `δ`. -/
theorem rss_to_any_trio_exact_and_secret {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δ : R) (x : Fin 10 → R)
    (r0 r1 r2 : Fin 5) (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    ringSum ([r0, r1, r2].map (rssToTrioShare r0 r1 r2 (shiftRss c δ x))) = add (rssSum x) δ ∧
    rssToTrioShare r0 r1 r2 (shiftRss c δ x) (exclPair c).1 =
      rssToTrioShare r0 r1 r2 x (exclPair c).1 ∧
    rssToTrioShare r0 r1 r2 (shiftRss c δ x) (exclPair c).2 =
      rssToTrioShare r0 r1 r2 x (exclPair c).2 := by
  have hown_holds : holds (rosterOwner r0 r1 r2 c) c = true :=
    (rosterOwner_holds r0 r1 r2 h01 h02 h12 c).1
  have hne1 : rosterOwner r0 r1 r2 c ≠ (exclPair c).1 := by
    intro he; rw [he, holds_excl_left] at hown_holds; cases hown_holds
  have hne2 : rosterOwner r0 r1 r2 c ≠ (exclPair c).2 := by
    intro he; rw [he, holds_excl_right] at hown_holds; cases hown_holds
  have hsum : ringSum ([r0, r1, r2].map (rssToTrioShare r0 r1 r2 (shiftRss c δ x))) = add (rssSum x) δ := by
    rw [rss_to_trio_sum_eq r0 r1 r2 h01 h02 h12]
    have hh := (holders3_spec c).2.2.2.1
    exact (degree1_mask_coalition_bijection c δ x (holders3 c).1 hh).2.2.1
  have hc1 : rssToTrioShare r0 r1 r2 (shiftRss c δ x) (exclPair c).1 =
      rssToTrioShare r0 r1 r2 x (exclPair c).1 := by
    unfold rssToTrioShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [hne1]
    · simp [shiftRss, ht]
  have hc2 : rssToTrioShare r0 r1 r2 (shiftRss c δ x) (exclPair c).2 =
      rssToTrioShare r0 r1 r2 x (exclPair c).2 := by
    unfold rssToTrioShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [hne2]
    · simp [shiftRss, ht]
  exact ⟨hsum, hc1, hc2⟩

/-- **Arbitrary `4`-of-`5` Roster Conversion Exactness & `2`-Colluder Secrecy**:
For EVERY `2`-party coalition `c : Fin 10`, EVERY shift `δ : R`, and EVERY distinct `4`-of-`5`
roster `[r0, r1, r2, r3]` in ANY permutation, `shiftRss c δ` keeps BOTH colluders' converted
additive shares bit-for-bit identical while shifting the `4`-party sum by `δ`. -/
theorem rss_to_any_quad_exact_and_secret {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δ : R) (x : Fin 10 → R)
    (r0 r1 r2 r3 : Fin 5)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    ringSum ([r0, r1, r2, r3].map (rssToQuadShare r0 r1 r2 r3 (shiftRss c δ x))) = add (rssSum x) δ ∧
    rssToQuadShare r0 r1 r2 r3 (shiftRss c δ x) (exclPair c).1 =
      rssToQuadShare r0 r1 r2 r3 x (exclPair c).1 ∧
    rssToQuadShare r0 r1 r2 r3 (shiftRss c δ x) (exclPair c).2 =
      rssToQuadShare r0 r1 r2 r3 x (exclPair c).2 := by
  have hown_holds : holds (rosterOwner4 r0 r1 r2 r3 c) c = true :=
    (rosterOwner4_holds r0 r1 r2 r3 h01 h02 h03 h12 h13 h23 c).1
  have hne1 : rosterOwner4 r0 r1 r2 r3 c ≠ (exclPair c).1 := by
    intro he; rw [he, holds_excl_left] at hown_holds; cases hown_holds
  have hne2 : rosterOwner4 r0 r1 r2 r3 c ≠ (exclPair c).2 := by
    intro he; rw [he, holds_excl_right] at hown_holds; cases hown_holds
  have hsum : ringSum ([r0, r1, r2, r3].map (rssToQuadShare r0 r1 r2 r3 (shiftRss c δ x))) = add (rssSum x) δ := by
    rw [rss_to_quad_sum_eq r0 r1 r2 r3 h01 h02 h03 h12 h13 h23]
    have hh := (holders3_spec c).2.2.2.1
    exact (degree1_mask_coalition_bijection c δ x (holders3 c).1 hh).2.2.1
  have hc1 : rssToQuadShare r0 r1 r2 r3 (shiftRss c δ x) (exclPair c).1 =
      rssToQuadShare r0 r1 r2 r3 x (exclPair c).1 := by
    unfold rssToQuadShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [hne1]
    · simp [shiftRss, ht]
  have hc2 : rssToQuadShare r0 r1 r2 r3 (shiftRss c δ x) (exclPair c).2 =
      rssToQuadShare r0 r1 r2 r3 x (exclPair c).2 := by
    unfold rssToQuadShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [hne2]
    · simp [shiftRss, ht]
  exact ⟨hsum, hc1, hc2⟩

/-- Explicit bijection retargeting honest sender `i`'s PRG pads against coalition `c` (`holds i c = true`)
so that shifting `i`'s additive product share `z ↦ z + δ` leaves `c`'s entire view unchanged. -/
def retargetResharePads {R : Type} [CommRingOps R]
    (i : Fin 5) (c : Fin 10) (δ : R) (pads : Fin 10 → R) : Fin 10 → R :=
  if c = targetPair i then pads else shiftRss c δ pads

/-- **Reshared Product `2`-Colluder Independence Bijection**:
For any `2`-party coalition `c : Fin 10`, any honest sender `i` outside `c` (`holds i c = true`),
and any shift `δ : R` to `i`'s additive product share `z`, `retargetResharePads i c δ` is a
two-sided bijection on `pads` keeping:
1. every PRG pad visible to `c` (`coalitionSees c t = true`) bit-for-bit identical, AND
2. every reshared component visible to `c` — including the wire message at `targetPair i` whenever
   either member of `c` receives it — bit-for-bit identical! -/
theorem reshare5_product_coalition_bijection {R : Type} [LawfulCommRing R]
    (i : Fin 5) (c : Fin 10) (hi : holds i c = true) (z δ : R) (pads : Fin 10 → R) :
    retargetResharePads i c (neg δ) (retargetResharePads i c δ pads) = pads ∧
    retargetResharePads i c δ (retargetResharePads i c (neg δ) pads) = pads ∧
    (∀ t : Fin 10, coalitionSees c t = true → retargetResharePads i c δ pads t = pads t) ∧
    (∀ t : Fin 10, coalitionSees c t = true →
      reshareTerm i (add z δ) (retargetResharePads i c δ pads) t = reshareTerm i z pads t) := by
  by_cases hct : c = targetPair i
  · -- Neither member of `c` receives `targetPair i` (`coalitionSees c (targetPair i) = false`).
    have hinv1 : retargetResharePads i c (neg δ) (retargetResharePads i c δ pads) = pads := by
      simp [retargetResharePads, hct]
    have hinv2 : retargetResharePads i c δ (retargetResharePads i c (neg δ) pads) = pads := by
      simp [retargetResharePads, hct]
    have hpad : ∀ t : Fin 10, coalitionSees c t = true → retargetResharePads i c δ pads t = pads t := by
      intro t _; simp [retargetResharePads, hct]
    have hterm : ∀ t : Fin 10, coalitionSees c t = true →
        reshareTerm i (add z δ) (retargetResharePads i c δ pads) t = reshareTerm i z pads t := by
      intro t ht
      have hne : t ≠ c := of_decide_eq_true (rss5_combinatorics.2.2.1 c t ▸ ht)
      have hnt : t ≠ targetPair i := hct ▸ hne
      simp [retargetResharePads, hct, reshareTerm, hnt]
    exact ⟨hinv1, hinv2, hpad, hterm⟩
  · -- `c ≠ targetPair i` and `holds i c = true`, so `pads c` is a secret OTP inside `resharePadSum`.
    have hinv1 : retargetResharePads i c (neg δ) (retargetResharePads i c δ pads) = pads := by
      simp only [retargetResharePads, hct, ↓reduceIte]
      funext t; unfold shiftRss
      by_cases ht : t = c
      · subst ht; simp [add_neg_cancel_right']
      · simp [ht]
    have hinv2 : retargetResharePads i c δ (retargetResharePads i c (neg δ) pads) = pads := by
      simp only [retargetResharePads, hct, ↓reduceIte]
      funext t; unfold shiftRss
      by_cases ht : t = c
      · subst ht; simp [add_assoc, add_left_neg, add_zero]
      · simp [ht]
    have hpad : ∀ t : Fin 10, coalitionSees c t = true → retargetResharePads i c δ pads t = pads t := by
      intro t ht
      have hne : t ≠ c := of_decide_eq_true (rss5_combinatorics.2.2.1 c t ▸ ht)
      simp [retargetResharePads, hct, shiftRss, hne]
    have hpsum : resharePadSum i (shiftRss c δ pads) = add (resharePadSum i pads) δ := by
      unfold resharePadSum
      have hsplit : ∀ u : Fin 10,
          (if holds i u && u != targetPair i then shiftRss c δ pads u else zero) =
          add (if holds i u && u != targetPair i then pads u else zero)
              (if u = c then δ else zero) := by
        intro u
        by_cases hu : u = c
        · subst hu
          simp [hi, hct, shiftRss]
        · simp [shiftRss, hu, add_zero]
      rw [ringSum_map_congr (fun u _ => hsplit u), ringSum_map_add,
          ringSum_ite_eq fin10 fin10_nodup c (mem_fin10 c)]
    have hterm : ∀ t : Fin 10, coalitionSees c t = true →
        reshareTerm i (add z δ) (retargetResharePads i c δ pads) t = reshareTerm i z pads t := by
      intro t ht
      have hne : t ≠ c := of_decide_eq_true (rss5_combinatorics.2.2.1 c t ▸ ht)
      simp only [retargetResharePads, hct, ↓reduceIte, reshareTerm]
      by_cases htg : t = targetPair i
      · simp only [htg, ↓reduceIte, hpsum]
        exact sub_add_same_cancel z (resharePadSum i pads) δ
      · simp [htg, shiftRss, hne]
    exact ⟨hinv1, hinv2, hpad, hterm⟩

/-- Shifting secret `(2, 5)` RSS inputs `x, y` exclusively at component `c` leaves BOTH colluders'
local additive product shares completely unchanged, because every cross-term involving `c` is owned
by a party holding `c` (strictly outside coalition `c`). -/
theorem localMulShare_shift_colluders_invariant {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δx δy : R) (x y : Fin 10 → R) (p : Fin 5) (hp : holds p c = false) :
    localMulShare (shiftRss c δx x) (shiftRss c δy y) p = localMulShare x y p := by
  unfold localMulShare
  refine ringSum_map_congr fun tu _ => ?_
  by_cases hown : pairOwner tu.1 tu.2 = p
  · have hholds := rss5_combinatorics.2.2.2.1 tu.1 tu.2
    rw [hown] at hholds
    have h1 : tu.1 ≠ c := by intro he; rw [he, hp] at hholds; cases hholds.1
    have h2 : tu.2 ≠ c := by intro he; rw [he, hp] at hholds; cases hholds.2
    simp [hown, shiftRss, h1, h2]
  · simp [hown]

/-- Change to producer `i`'s local additive product share under secret shifts `(δx, δy)` on `c`. -/
def localMulDelta {R : Type} [CommRingOps R]
    (c : Fin 10) (x y : Fin 10 → R) (δx δy : R) (i : Fin 5) : R :=
  sub (localMulShare (shiftRss c δx x) (shiftRss c δy y) i) (localMulShare x y i)

/-- Simultaneous pad-retargeting bijection across all `5` senders for `mulAndReshare5`. -/
def retargetAllMulPads {R : Type} [CommRingOps R]
    (c : Fin 10) (x y : Fin 10 → R) (δx δy : R) (pads : Fin 5 → Fin 10 → R) (i : Fin 5) : Fin 10 → R :=
  if holds i c then retargetResharePads i c (localMulDelta c x y δx δy i) (pads i) else pads i

/-- **Full `5`-Sender `mulAndReshare5` `2`-Colluder Secrecy Bijection**:
For EVERY `2`-party coalition `c : Fin 10` and ANY secret shifts `(δx, δy)` to `(x, y)`, the map
`(x, y, pads) ↦ (shiftRss c δx x, shiftRss c δy y, retargetAllMulPads c x y δx δy pads)` is an
explicit two-sided bijection that:
1. shifts the reshared product secret to `(rssSum x + δx) * (rssSum y + δy)`,
2. keeps EVERY visible component of `x`, `y`, and ALL `5` senders' PRG pads bit-for-bit identical, AND
3. keeps EVERY reshared component of EVERY sender `i : Fin 5` (including all wire messages received
   by either colluder) and the combined `mulAndReshare5` sharing visible to `c` bit-for-bit identical! -/
theorem mulAndReshare5_coalition_bijection {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δx δy : R) (x y : Fin 10 → R) (pads : Fin 5 → Fin 10 → R) :
    let x' := shiftRss c δx x
    let y' := shiftRss c δy y
    let pads' := retargetAllMulPads c x y δx δy pads
    shiftRss c (neg δx) x' = x ∧
    shiftRss c (neg δy) y' = y ∧
    retargetAllMulPads c x' y' (neg δx) (neg δy) pads' = pads ∧
    rssSum (mulAndReshare5 x' y' pads') = mul (add (rssSum x) δx) (add (rssSum y) δy) ∧
    (∀ t : Fin 10, coalitionSees c t = true → x' t = x t ∧ y' t = y t) ∧
    (∀ i : Fin 5, ∀ t : Fin 10, coalitionSees c t = true → pads' i t = pads i t) ∧
    (∀ i : Fin 5, ∀ t : Fin 10, coalitionSees c t = true →
      reshareTerm i (localMulShare x' y' i) (pads' i) t =
        reshareTerm i (localMulShare x y i) (pads i) t) ∧
    (∀ t : Fin 10, coalitionSees c t = true →
      mulAndReshare5 x' y' pads' t = mulAndReshare5 x y pads t) := by
  intro x' y' pads'
  have hh := (holders3_spec c).2.2.2.1
  have hbx := degree1_mask_coalition_bijection c δx x (holders3 c).1 hh
  have hby := degree1_mask_coalition_bijection c δy y (holders3 c).1 hh
  have hxinv : shiftRss c (neg δx) x' = x := hbx.1
  have hyinv : shiftRss c (neg δy) y' = y := hby.1
  have hpinv : retargetAllMulPads c x' y' (neg δx) (neg δy) pads' = pads := by
    funext i
    unfold retargetAllMulPads
    by_cases hi : holds i c = true
    · simp only [hi, ↓reduceIte, pads', retargetAllMulPads]
      have hdelta : localMulDelta c x' y' (neg δx) (neg δy) i = neg (localMulDelta c x y δx δy i) := by
        unfold localMulDelta
        rw [hxinv, hyinv]
        exact sub_antisym' (localMulShare x' y' i) (localMulShare x y i)
      rw [hdelta]
      exact (reshare5_product_coalition_bijection i c hi (localMulShare x y i) (localMulDelta c x y δx δy i) (pads i)).1
    · simp [hi, pads', retargetAllMulPads]
  have hprod : rssSum (mulAndReshare5 x' y' pads') = mul (add (rssSum x) δx) (add (rssSum y) δy) := by
    rw [mulAndReshare5_sum_eq, hbx.2.2.1, hby.2.2.1]
  have hxyview : ∀ t : Fin 10, coalitionSees c t = true → x' t = x t ∧ y' t = y t :=
    fun t ht => ⟨hbx.2.2.2.1 t ht, hby.2.2.2.1 t ht⟩
  have hpview : ∀ i : Fin 5, ∀ t : Fin 10, coalitionSees c t = true → pads' i t = pads i t := by
    intro i t ht
    unfold pads' retargetAllMulPads
    by_cases hi : holds i c = true
    · simp only [hi, ↓reduceIte]
      exact (reshare5_product_coalition_bijection i c hi (localMulShare x y i) (localMulDelta c x y δx δy i) (pads i)).2.2.1 t ht
    · simp [hi]
  have htermview : ∀ i : Fin 5, ∀ t : Fin 10, coalitionSees c t = true →
      reshareTerm i (localMulShare x' y' i) (pads' i) t =
        reshareTerm i (localMulShare x y i) (pads i) t := by
    intro i t ht
    unfold pads' retargetAllMulPads
    by_cases hi : holds i c = true
    · simp only [hi, ↓reduceIte]
      have hadd : localMulShare x' y' i = add (localMulShare x y i) (localMulDelta c x y δx δy i) := by
        unfold localMulDelta
        rw [add_comm, add_sub_cancel_right']
      rw [hadd]
      exact (reshare5_product_coalition_bijection i c hi (localMulShare x y i) (localMulDelta c x y δx δy i) (pads i)).2.2.2 t ht
    · have hif : holds i c = false := Bool.eq_false_iff.mpr hi
      simp only [hif, Bool.false_eq_true, ↓reduceIte]
      rw [localMulShare_shift_colluders_invariant c δx δy x y i hif]
  have hmulview : ∀ t : Fin 10, coalitionSees c t = true →
      mulAndReshare5 x' y' pads' t = mulAndReshare5 x y pads t := by
    intro t ht
    unfold mulAndReshare5 reshareAll5
    exact ringSum_map_congr fun i _ => htermview i t ht
  exact ⟨hxinv, hyinv, hpinv, hprod, hxyview, hpview, htermview, hmulview⟩

/-- **Reshared Product Converted Clearing-Share Secrecy**:
Under the `mulAndReshare5_coalition_bijection` map `(x, y, pads) ↦ (x', y', pads')`, for EVERY
distinct `3`-of-`5` clearing roster `[r0, r1, r2]` in ANY permutation, BOTH colluders' converted
`3`-party additive shares of the reshared product are bit-for-bit identical! -/
theorem mulAndReshare5_trio_secret {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δx δy : R) (x y : Fin 10 → R) (pads : Fin 5 → Fin 10 → R)
    (r0 r1 r2 : Fin 5) (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    let prod' := mulAndReshare5 (shiftRss c δx x) (shiftRss c δy y) (retargetAllMulPads c x y δx δy pads)
    let prod := mulAndReshare5 x y pads
    ringSum ([r0, r1, r2].map (rssToTrioShare r0 r1 r2 prod')) =
      mul (add (rssSum x) δx) (add (rssSum y) δy) ∧
    rssToTrioShare r0 r1 r2 prod' (exclPair c).1 = rssToTrioShare r0 r1 r2 prod (exclPair c).1 ∧
    rssToTrioShare r0 r1 r2 prod' (exclPair c).2 = rssToTrioShare r0 r1 r2 prod (exclPair c).2 := by
  intro prod' prod
  have hmb := mulAndReshare5_coalition_bijection c δx δy x y pads
  have hown_holds : holds (rosterOwner r0 r1 r2 c) c = true :=
    (rosterOwner_holds r0 r1 r2 h01 h02 h12 c).1
  have hne1 : rosterOwner r0 r1 r2 c ≠ (exclPair c).1 := by
    intro he; rw [he, holds_excl_left] at hown_holds; cases hown_holds
  have hne2 : rosterOwner r0 r1 r2 c ≠ (exclPair c).2 := by
    intro he; rw [he, holds_excl_right] at hown_holds; cases hown_holds
  have hsum : ringSum ([r0, r1, r2].map (rssToTrioShare r0 r1 r2 prod')) =
      mul (add (rssSum x) δx) (add (rssSum y) δy) := by
    rw [rss_to_trio_sum_eq r0 r1 r2 h01 h02 h12]
    exact hmb.2.2.2.1
  have hc1 : rssToTrioShare r0 r1 r2 prod' (exclPair c).1 =
      rssToTrioShare r0 r1 r2 prod (exclPair c).1 := by
    unfold rssToTrioShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [hne1]
    · have hsees : coalitionSees c t = true := by
        rw [rss5_combinatorics.2.2.1]; exact decide_eq_true ht
      dsimp only [prod', prod]
      rw [hmb.2.2.2.2.2.2.2 t hsees]
  have hc2 : rssToTrioShare r0 r1 r2 prod' (exclPair c).2 =
      rssToTrioShare r0 r1 r2 prod (exclPair c).2 := by
    unfold rssToTrioShare
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; simp [hne2]
    · have hsees : coalitionSees c t = true := by
        rw [rss5_combinatorics.2.2.1]; exact decide_eq_true ht
      dsimp only [prod', prod]
      rw [hmb.2.2.2.2.2.2.2 t hsees]
  exact ⟨hsum, hc1, hc2⟩

/-- One excluded pair `t`'s contribution to the `5`-party zero-share for party `p`:
`+w.1` to `p0`, `+w.2` to `p1`, `-(w.1 + w.2)` to `p2`, and `0` to the `2` excluded parties. -/
def zeroShareTerm {R : Type} [CommRingOps R] (t : Fin 10) (w : R × R) (p : Fin 5) : R :=
  let (p0, p1, p2) := holders3 t
  if p = p0 then w.1 else if p = p1 then w.2 else if p = p2 then neg (add w.1 w.2) else zero

/-- `5`-party zero-share held by party `p` from the `10` PRG seed pairs `w : Fin 10 → R × R`. -/
def zeroShare5 {R : Type} [CommRingOps R] (w : Fin 10 → R × R) (p : Fin 5) : R :=
  ringSum (fin10.map fun t => zeroShareTerm t (w t) p)

/-- Shift only the secret component `w c` (invisible to coalition `c`) by `(δ0, δ1)`. -/
def shiftZeroW {R : Type} [CommRingOps R] (c : Fin 10) (δ0 δ1 : R)
    (w : Fin 10 → R × R) (t : Fin 10) : R × R :=
  if t = c then (add (w t).1 δ0, add (w t).2 δ1) else w t

private theorem zeroShareTerm_sum_zero {R : Type} [LawfulCommRing R] (t : Fin 10) (w : R × R) :
    ringSum (fin5.map fun p => zeroShareTerm t w p) = zero := by
  have hspec := holders3_spec t
  generalize h3 : holders3 t = triple at hspec ⊢
  rcases triple with ⟨p0, p1, p2⟩
  rcases hspec with ⟨h01, h02, h12, _, _, _⟩
  have hsplit : ∀ p : Fin 5,
      (if p = p0 then w.1 else if p = p1 then w.2 else if p = p2 then neg (add w.1 w.2) else zero) =
      add (if p = p0 then w.1 else zero)
        (add (if p = p1 then w.2 else zero) (if p = p2 then neg (add w.1 w.2) else zero)) := by
    intro p
    by_cases hp0 : p = p0
    · subst hp0; simp [h01, h02, add_zero]
    · by_cases hp1 : p = p1
      · subst hp1; simp [hp0, h12, zero_add, add_zero]
      · by_cases hp2 : p = p2
        · subst hp2; simp [hp0, hp1, zero_add]
        · simp [hp0, hp1, hp2, zero_add]
  unfold zeroShareTerm
  rw [h3]
  dsimp only
  rw [ringSum_map_congr (fun p _ => hsplit p), ringSum_map_add, ringSum_map_add]
  rw [ringSum_ite_eq fin5 fin5_nodup p0 (mem_fin5 p0),
      ringSum_ite_eq fin5 fin5_nodup p1 (mem_fin5 p1),
      ringSum_ite_eq fin5 fin5_nodup p2 (mem_fin5 p2)]
  rw [← add_assoc, add_right_neg]

/-- **`5`-Party Zero-Share Exactness & `2`-Colluder Shift Bijection**:
`zeroShare5 w` always sums to `0` across the `5` producers, and for any `2`-party coalition `c`
and any `(δ0, δ1)`, shifting `w c` leaves all visible seeds and both colluders' zero-shares
unchanged while shifting the `3` honest parties' zero-shares by `(δ0, δ1, -(δ0 + δ1))` (yielding
`opened_zero_check_coalition_bijection` below for opened broadcast shares). -/
theorem zeroShare5_exact_and_coalition_bijection {R : Type} [LawfulCommRing R]
    (c : Fin 10) (δ0 δ1 : R) (w : Fin 10 → R × R) :
    let (h0, h1, h2) := holders3 c
    ringSum (fin5.map (zeroShare5 w)) = zero ∧
    (∀ t : Fin 10, coalitionSees c t = true → shiftZeroW c δ0 δ1 w t = w t) ∧
    zeroShare5 (shiftZeroW c δ0 δ1 w) (exclPair c).1 = zeroShare5 w (exclPair c).1 ∧
    zeroShare5 (shiftZeroW c δ0 δ1 w) (exclPair c).2 = zeroShare5 w (exclPair c).2 ∧
    zeroShare5 (shiftZeroW c δ0 δ1 w) h0 = add (zeroShare5 w h0) δ0 ∧
    zeroShare5 (shiftZeroW c δ0 δ1 w) h1 = add (zeroShare5 w h1) δ1 ∧
    zeroShare5 (shiftZeroW c δ0 δ1 w) h2 = add (zeroShare5 w h2) (neg (add δ0 δ1)) := by
  have hsum : ringSum (fin5.map (zeroShare5 w)) = zero := by
    unfold zeroShare5
    rw [ringSum_swap]
    calc ringSum (fin10.map fun t => ringSum (fin5.map fun p => zeroShareTerm t (w t) p))
        = ringSum (fin10.map fun _ => (zero : R)) :=
          ringSum_map_congr fun t _ => zeroShareTerm_sum_zero t (w t)
      _ = zero := ringSum_map_zero fin10
  have hview : ∀ t : Fin 10, coalitionSees c t = true → shiftZeroW c δ0 δ1 w t = w t := by
    intro t ht
    have hne : t ≠ c := of_decide_eq_true (rss5_combinatorics.2.2.1 c t ▸ ht)
    simp [shiftZeroW, hne]
  have hspec := holders3_spec c
  have hc_excl : holds (exclPair c).1 c = false ∧ holds (exclPair c).2 c = false :=
    ⟨holds_excl_left c, holds_excl_right c⟩
  generalize h3 : holders3 c = triple at hspec ⊢
  rcases triple with ⟨h0, h1, h2⟩
  rcases hspec with ⟨h01, h02, h12, hh0, hh1, hh2⟩
  have he1 : (exclPair c).1 ≠ h0 ∧ (exclPair c).1 ≠ h1 ∧ (exclPair c).1 ≠ h2 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he] at hc_excl
    · rw [hh0] at hc_excl; cases hc_excl.1
    · rw [hh1] at hc_excl; cases hc_excl.1
    · rw [hh2] at hc_excl; cases hc_excl.1
  have he2 : (exclPair c).2 ≠ h0 ∧ (exclPair c).2 ≠ h1 ∧ (exclPair c).2 ≠ h2 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he] at hc_excl
    · rw [hh0] at hc_excl; cases hc_excl.2
    · rw [hh1] at hc_excl; cases hc_excl.2
    · rw [hh2] at hc_excl; cases hc_excl.2
  have hcol1 : zeroShare5 (shiftZeroW c δ0 δ1 w) (exclPair c).1 = zeroShare5 w (exclPair c).1 := by
    unfold zeroShare5
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; unfold zeroShareTerm; rw [h3]; simp [he1.1, he1.2.1, he1.2.2]
    · simp [shiftZeroW, ht]
  have hcol2 : zeroShare5 (shiftZeroW c δ0 δ1 w) (exclPair c).2 = zeroShare5 w (exclPair c).2 := by
    unfold zeroShare5
    refine ringSum_map_congr fun t _ => ?_
    by_cases ht : t = c
    · subst ht; unfold zeroShareTerm; rw [h3]; simp [he2.1, he2.2.1, he2.2.2]
    · simp [shiftZeroW, ht]
  have hh0_eq : zeroShare5 (shiftZeroW c δ0 δ1 w) h0 = add (zeroShare5 w h0) δ0 := by
    unfold zeroShare5
    have hsp : ∀ t : Fin 10,
        zeroShareTerm t (shiftZeroW c δ0 δ1 w t) h0 =
        add (zeroShareTerm t (w t) h0) (if t = c then δ0 else zero) := by
      intro t
      by_cases ht : t = c
      · subst ht; unfold zeroShareTerm; rw [h3]; simp [shiftZeroW]
      · simp [shiftZeroW, ht, add_zero]
    rw [ringSum_map_congr (fun t _ => hsp t), ringSum_map_add,
        ringSum_ite_eq fin10 fin10_nodup c (mem_fin10 c)]
  have hh1_eq : zeroShare5 (shiftZeroW c δ0 δ1 w) h1 = add (zeroShare5 w h1) δ1 := by
    unfold zeroShare5
    have hsp : ∀ t : Fin 10,
        zeroShareTerm t (shiftZeroW c δ0 δ1 w t) h1 =
        add (zeroShareTerm t (w t) h1) (if t = c then δ1 else zero) := by
      intro t
      by_cases ht : t = c
      · subst ht; unfold zeroShareTerm; rw [h3]; simp [shiftZeroW, Ne.symm h01]
      · simp [shiftZeroW, ht, add_zero]
    rw [ringSum_map_congr (fun t _ => hsp t), ringSum_map_add,
        ringSum_ite_eq fin10 fin10_nodup c (mem_fin10 c)]
  have hh2_eq : zeroShare5 (shiftZeroW c δ0 δ1 w) h2 = add (zeroShare5 w h2) (neg (add δ0 δ1)) := by
    unfold zeroShare5
    have hneg_add : ∀ a b : R, neg (add a b) = add (neg a) (neg b) := by
      intro a b
      apply add_left_cancel (a := add a b)
      rw [add_right_neg, add_assoc, ← add_assoc b, add_comm b (neg a), add_assoc (neg a),
          add_right_neg, add_zero, add_right_neg]
    have hrearr : neg (add (add (w c).1 δ0) (add (w c).2 δ1)) =
        add (neg (add (w c).1 (w c).2)) (neg (add δ0 δ1)) := by
      have h1' : add (add (w c).1 δ0) (add (w c).2 δ1) = add (add (w c).1 (w c).2) (add δ0 δ1) := by
        rw [add_assoc, ← add_assoc δ0, add_comm δ0 (w c).2, add_assoc (w c).2, ← add_assoc]
      rw [h1', hneg_add]
    have hsp : ∀ t : Fin 10,
        zeroShareTerm t (shiftZeroW c δ0 δ1 w t) h2 =
        add (zeroShareTerm t (w t) h2) (if t = c then neg (add δ0 δ1) else zero) := by
      intro t
      by_cases ht : t = c
      · subst ht; unfold zeroShareTerm; rw [h3]
        simp [shiftZeroW, Ne.symm h02, Ne.symm h12, hrearr]
      · simp [shiftZeroW, ht, add_zero]
    rw [ringSum_map_congr (fun t _ => hsp t), ringSum_map_add,
        ringSum_ite_eq fin10 fin10_nodup c (mem_fin10 c)]
  exact ⟨hsum, hview, hcol1, hcol2, hh0_eq, hh1_eq, hh2_eq⟩

private theorem ringSum_fin5_split_coalition {R : Type} [LawfulCommRing R]
    (c : Fin 10) (f : Fin 5 → R) :
    let a := (exclPair c).1
    let b := (exclPair c).2
    let (h0, h1, h2) := holders3 c
    ringSum (fin5.map f) = add (f a) (add (f b) (add (f h0) (add (f h1) (f h2)))) := by
  have hpart := fin5_partition_by_coalition c
  generalize h3 : holders3 c = triple at hpart ⊢
  rcases triple with ⟨h0, h1, h2⟩
  rcases hpart with ⟨hab, ha0, ha1, ha2, hb0, hb1, hb2, h01, h02, h12, hcov⟩
  dsimp only
  let a := (exclPair c).1
  let b := (exclPair c).2
  have hsp : ∀ p : Fin 5,
      f p = add (if p = a then f a else zero)
        (add (if p = b then f b else zero)
          (add (if p = h0 then f h0 else zero)
            (add (if p = h1 then f h1 else zero)
              (if p = h2 then f h2 else zero)))) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl | rfl
    · simp [a, b, hab, ha0, ha1, ha2, add_zero]
    · simp [a, b, Ne.symm hab, hb0, hb1, hb2, zero_add, add_zero]
    · simp [a, b, Ne.symm ha0, Ne.symm hb0, h01, h02, zero_add, add_zero]
    · simp [a, b, Ne.symm ha1, Ne.symm hb1, Ne.symm h01, h12, zero_add, add_zero]
    · simp [a, b, Ne.symm ha2, Ne.symm hb2, Ne.symm h02, Ne.symm h12, zero_add]
  rw [ringSum_map_congr (fun p _ => hsp p), ringSum_map_add, ringSum_map_add,
      ringSum_map_add, ringSum_map_add]
  rw [ringSum_ite_eq fin5 fin5_nodup a (mem_fin5 a),
      ringSum_ite_eq fin5 fin5_nodup b (mem_fin5 b),
      ringSum_ite_eq fin5 fin5_nodup h0 (mem_fin5 h0),
      ringSum_ite_eq fin5 fin5_nodup h1 (mem_fin5 h1),
      ringSum_ite_eq fin5 fin5_nodup h2 (mem_fin5 h2)]

/-- Retarget the secret zero-share seed `w c` so that two zero-sum raw check-share vectors
`raw1, raw2 : Fin 5 → R` (e.g. `D_raw` or `T_raw` before and after secret shifts) produce
bit-for-bit identical broadcast check shares across ALL FIVE producers. -/
def retargetZeroCheckW {R : Type} [CommRingOps R]
    (c : Fin 10) (raw1 raw2 : Fin 5 → R) (w : Fin 10 → R × R) : Fin 10 → R × R :=
  let (h0, h1, _) := holders3 c
  shiftZeroW c (sub (raw1 h0) (raw2 h0)) (sub (raw1 h1) (raw2 h1)) w

/-- **Opened Check Message (`D_0..D_4` and `T_0..T_4`) `2`-Colluder Secrecy Bijection**:
Whenever two zero-sum check-share vectors `raw1, raw2 : Fin 5 → R` agree on both colluders
`(exclPair c).1, (exclPair c).2` (as established by `localMulShare_shift_colluders_invariant`),
`retargetZeroCheckW c raw1 raw2` is an explicit two-sided bijection on the `zeroShare5` seeds `w`
keeping every seed visible to `c` AND ALL FIVE broadcast opened shares `raw p + zeroShare5 w p`
(`∀ p : Fin 5`) bit-for-bit identical! -/
theorem opened_zero_check_coalition_bijection {R : Type} [LawfulCommRing R]
    (c : Fin 10) (raw1 raw2 : Fin 5 → R) (w : Fin 10 → R × R)
    (hsum1 : ringSum (fin5.map raw1) = zero)
    (hsum2 : ringSum (fin5.map raw2) = zero)
    (hc1 : raw2 (exclPair c).1 = raw1 (exclPair c).1)
    (hc2 : raw2 (exclPair c).2 = raw1 (exclPair c).2) :
    let w' := retargetZeroCheckW c raw1 raw2 w
    retargetZeroCheckW c raw2 raw1 w' = w ∧
    (∀ t : Fin 10, coalitionSees c t = true → w' t = w t) ∧
    (∀ p : Fin 5, add (raw2 p) (zeroShare5 w' p) = add (raw1 p) (zeroShare5 w p)) := by
  have hpart := fin5_partition_by_coalition c
  have hs1 := ringSum_fin5_split_coalition c raw1
  have hs2 := ringSum_fin5_split_coalition c raw2
  let d0 := sub (raw1 (holders3 c).1) (raw2 (holders3 c).1)
  let d1 := sub (raw1 (holders3 c).2.1) (raw2 (holders3 c).2.1)
  have hz := zeroShare5_exact_and_coalition_bijection c d0 d1 w
  generalize h3 : holders3 c = triple at hpart hs1 hs2 hz ⊢
  rcases triple with ⟨h0, h1, h2⟩
  dsimp only at hpart hs1 hs2 hz ⊢
  have hd0_def : d0 = sub (raw1 h0) (raw2 h0) := by simp [d0, h3]
  have hd1_def : d1 = sub (raw1 h1) (raw2 h1) := by simp [d1, h3]
  rw [hd0_def, hd1_def] at hz
  have hinv : retargetZeroCheckW c raw2 raw1 (retargetZeroCheckW c raw1 raw2 w) = w := by
    funext t
    unfold retargetZeroCheckW
    rw [h3]
    dsimp only
    unfold shiftZeroW
    by_cases ht : t = c
    · subst ht
      simp only [↓reduceIte]
      have hd0 : sub (raw2 h0) (raw1 h0) = neg (sub (raw1 h0) (raw2 h0)) := sub_antisym' _ _
      have hd1 : sub (raw2 h1) (raw1 h1) = neg (sub (raw1 h1) (raw2 h1)) := sub_antisym' _ _
      rw [hd0, hd1, add_neg_cancel_right', add_neg_cancel_right']
    · simp [ht]
  have hview : ∀ t : Fin 10, coalitionSees c t = true →
      retargetZeroCheckW c raw1 raw2 w t = w t := by
    intro t ht
    unfold retargetZeroCheckW
    rw [h3]
    exact hz.2.1 t ht
  have hhon_sum : add (raw2 h0) (add (raw2 h1) (raw2 h2)) =
      add (raw1 h0) (add (raw1 h1) (raw1 h2)) := by
    have heq : ringSum (fin5.map raw2) = ringSum (fin5.map raw1) := hsum2.trans hsum1.symm
    rw [hs2, hs1, hc1, hc2] at heq
    exact add_left_cancel (add_left_cancel heq)
  have hh0_cancel : add (raw2 h0) (sub (raw1 h0) (raw2 h0)) = raw1 h0 := by
    rw [add_comm, add_sub_cancel_right']
  have hh1_cancel : add (raw2 h1) (sub (raw1 h1) (raw2 h1)) = raw1 h1 := by
    rw [add_comm, add_sub_cancel_right']
  have hh2_cancel : add (raw2 h2) (neg (add (sub (raw1 h0) (raw2 h0)) (sub (raw1 h1) (raw2 h1)))) = raw1 h2 := by
    let e0 := sub (raw1 h0) (raw2 h0)
    let e1 := sub (raw1 h1) (raw2 h1)
    have hbig : add (add (raw2 h0) e0) (add (add (raw2 h1) e1) (add (raw2 h2) (neg (add e0 e1)))) =
        add (raw1 h0) (add (raw1 h1) (raw1 h2)) := by
      calc add (add (raw2 h0) e0) (add (add (raw2 h1) e1) (add (raw2 h2) (neg (add e0 e1))))
          = add (add (raw2 h0) (add (raw2 h1) (raw2 h2))) (add (add e0 e1) (neg (add e0 e1))) := by
            rw [add_assoc (raw2 h0), add_assoc (raw2 h1), ← add_assoc e1 (raw2 h2),
                add_comm e1 (raw2 h2), add_assoc (raw2 h2) e1,
                ← add_assoc e0 (raw2 h1), add_comm e0 (raw2 h1), add_assoc (raw2 h1) e0,
                ← add_assoc e0 (raw2 h2), add_comm e0 (raw2 h2), add_assoc (raw2 h2) e0,
                ← add_assoc e0 e1, ← add_assoc (raw2 h1), ← add_assoc (raw2 h0)]
        _ = add (raw2 h0) (add (raw2 h1) (raw2 h2)) := by rw [add_right_neg, add_zero]
        _ = add (raw1 h0) (add (raw1 h1) (raw1 h2)) := hhon_sum
    have hbig' : add (raw1 h0) (add (raw1 h1) (add (raw2 h2) (neg (add e0 e1)))) =
        add (raw1 h0) (add (raw1 h1) (raw1 h2)) := by
      simpa [e0, e1, hh0_cancel, hh1_cancel] using hbig
    exact add_left_cancel (add_left_cancel hbig')
  have hall : ∀ p : Fin 5,
      add (raw2 p) (zeroShare5 (retargetZeroCheckW c raw1 raw2 w) p) =
        add (raw1 p) (zeroShare5 w p) := by
    intro p
    unfold retargetZeroCheckW
    rw [h3]
    dsimp only
    rcases hpart.2.2.2.2.2.2.2.2.2.2 p with hp | hp | hp | hp | hp
    · rw [hp, hc1, hz.2.2.1]
    · rw [hp, hc2, hz.2.2.2.1]
    · rw [hp, hz.2.2.2.2.1, ← add_assoc, add_comm (raw2 h0), add_assoc, hh0_cancel, add_comm]
    · rw [hp, hz.2.2.2.2.2.1, ← add_assoc, add_comm (raw2 h1), add_assoc, hh1_cancel, add_comm]
    · rw [hp, hz.2.2.2.2.2.2, ← add_assoc, add_comm (raw2 h2), add_assoc, hh2_cancel, add_comm]
  exact ⟨hinv, hview, hall⟩

/-- **Masked Opening (`V = s + rssSum rMask`) `2`-Colluder Secrecy Bijection**:
Shifting any linear combination `s ↦ s + δV` and retargeting the `(2, 5)` RSS mask `rMask` via
`shiftRss c (neg δV)` is a two-sided bijection keeping the publicly opened value `V` AND every
component of `rMask` visible to coalition `c` bit-for-bit identical. -/
theorem masked_open_coalition_bijection {R : Type} [LawfulCommRing R]
    (c : Fin 10) (s δV : R) (rMask : Fin 10 → R) :
    let rMask' := shiftRss c (neg δV) rMask
    shiftRss c δV rMask' = rMask ∧
    add (add s δV) (rssSum rMask') = add s (rssSum rMask) ∧
    (∀ t : Fin 10, coalitionSees c t = true → rMask' t = rMask t) := by
  intro rMask'
  have hh := (holders3_spec c).2.2.2.1
  have hb := degree1_mask_coalition_bijection c (neg δV) rMask (holders3 c).1 hh
  have hb2 := degree1_mask_coalition_bijection c δV rMask (holders3 c).1 hh
  refine ⟨hb2.2.1, ?_, hb.2.2.2.1⟩
  rw [hb.2.2.1, add_assoc s δV, ← add_assoc δV (rssSum rMask), add_comm δV (rssSum rMask),
      add_assoc (rssSum rMask) δV, add_right_neg, add_zero]

/-! ## 5. Active Security: Shifted Shares and Product Errors Are Caught -/

/-- **Unanimous `(2, 5)` RSS Opening Has `0%` Forgery**:
When the `3` honest parties outside any `2`-party coalition `c` report truthfully, passing the
unanimous holder agreement check implies EVERY reported share equals the true component `x t`.
Equivalently, any shifted share `report p t ≠ x t` is caught with probability `1`. -/
theorem unanimous_open_catches_any_shift {R : Type} (c : Fin 10)
    (x : Fin 10 → R) (report : Fin 5 → Fin 10 → R)
    (hhonest : ∀ p t, holds p c = true → holds p t = true → report p t = x t)
    (hunanimous : ∀ p q t, holds p t = true → holds q t = true → report p t = report q t) :
    ∀ p t, holds p t = true → report p t = x t := by
  intro p t hpt
  have hh := rss5_combinatorics.2.2.2.2.2 c t
  exact (hunanimous p (honestHolder c t) t hpt hh.2).trans (hhonest (honestHolder c t) t hh.1 hh.2)

/-- **Batched MAC Check Soundness (`D = 0`)**:
Over any `LawfulIntegralDomain R` (`GF(2^128)` or `F_{Q1}`), if ANY MAC error — either the
blind mask error `δR` or any element of `δs` — is nonzero, then across any duplicate-free
challenge set `S : List R`, at most `δs.length` challenges `χ ∈ S` satisfy
`δR + ∑ χ^{k+1} δ_k = 0`. -/
theorem batched_mac_check_roots_le_len {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (δR : R) (δs : List R) (S : List R) (hS : S.Nodup)
    (hne : δR ≠ zero ∨ ∃ d ∈ δs, d ≠ zero) :
    (S.filter fun χ => decide ((UniPoly.mk (δR :: δs)).eval χ = zero)).length ≤ δs.length := by
  have hmem : ∃ d ∈ (δR :: δs), d ≠ zero := by
    rcases hne with hR | ⟨d, hdMem, hdNe⟩
    · exact ⟨δR, List.mem_cons_self, hR⟩
    · exact ⟨d, List.mem_cons_of_mem _ hdMem, hdNe⟩
  exact schwartzZippel_roots_le_deg δs.length ⟨δR :: δs⟩ S hS (by simp) hmem

/-- One candidate multiplication triple `(a, b, c)` in any ring `R`. -/
structure Triple (R : Type) where
  a : R
  b : R
  c : R

private theorem evalCoeffs_map_mul_left {R : Type} [LawfulCommRing R]
    (Δ χ : R) (cs : List R) :
    UniPoly.evalCoeffs (cs.map (mul Δ)) χ = mul Δ (UniPoly.evalCoeffs cs χ) := by
  induction cs with
  | nil => simp [UniPoly.evalCoeffs, mul_zero]
  | cons c tl ih =>
    simp only [List.map_cons, UniPoly.evalCoeffs, ih, left_distrib]
    rw [← mul_assoc, mul_comm χ Δ, mul_assoc]

/-- **Batched Triple Check Residual Identity**:
When MACs are verified (`m_c = Δ * c`, `m_a = Δ * a`), the opened inner product
`T = ∑ χ^k (m_{c,k} - m_{a,k} * b_k)` equals `Δ * ∑ χ^k (c_k - a_k * b_k)` identically. -/
theorem batched_product_residual_eq_mul_delta {R : Type} [LawfulCommRing R]
    (Δ χ : R) (triples : List (Triple R)) :
    UniPoly.evalCoeffs (triples.map fun t => sub (mul Δ t.c) (mul (mul Δ t.a) t.b)) χ =
      mul Δ (UniPoly.evalCoeffs (triples.map fun t => sub t.c (mul t.a t.b)) χ) := by
  rw [← evalCoeffs_map_mul_left]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_def]
  have hneg : mul Δ (neg (mul t.a t.b)) = neg (mul Δ (mul t.a t.b)) := by
    apply add_left_cancel (a := mul Δ (mul t.a t.b))
    rw [← left_distrib, add_right_neg, mul_zero, add_right_neg]
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, hneg, mul_assoc]

/-- **Batched Product Check Soundness (`T = 0`)**:
Over any `LawfulIntegralDomain R`:
1. If any triple satisfies `t.c ≠ t.a * t.b`, then at most `triples.length - 1` challenges `χ`
   in any `Nodup` set `S` annihilate the error polynomial `P_e(χ) = ∑ χ^k (c_k - a_k * b_k)`.
2. For every challenge `χ` with `P_e(χ) ≠ 0` and ANY adversarial additive shift `εT : R`
   added when opening `T`, at most ONE secret MAC key `Δ ∈ R` satisfies `T(Δ, χ) + εT = 0`. -/
theorem batched_product_check_sound {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (triples : List (Triple R)) (S : List R) (hS : S.Nodup)
    (hbad : ∃ t ∈ triples, t.c ≠ mul t.a t.b) :
    let errs := triples.map fun t => sub t.c (mul t.a t.b)
    (S.filter fun χ => decide ((UniPoly.mk errs).eval χ = zero)).length ≤ triples.length - 1 ∧
    (∀ (χ εT Δ1 Δ2 : R), (UniPoly.mk errs).eval χ ≠ zero →
      add (UniPoly.evalCoeffs (triples.map fun t => sub (mul Δ1 t.c) (mul (mul Δ1 t.a) t.b)) χ) εT = zero →
      add (UniPoly.evalCoeffs (triples.map fun t => sub (mul Δ2 t.c) (mul (mul Δ2 t.a) t.b)) χ) εT = zero →
      Δ1 = Δ2) := by
  intro errs
  obtain ⟨t, htMem, htNe⟩ := hbad
  have hne_err : sub t.c (mul t.a t.b) ≠ zero := by
    intro h0
    apply htNe
    have h1 := congrArg (fun u => add u (mul t.a t.b)) h0
    rw [add_sub_cancel_right', zero_add] at h1
    exact h1
  have hlen_pos : 1 ≤ triples.length := List.length_pos_of_mem htMem
  have hroots : (S.filter fun χ => decide ((UniPoly.mk errs).eval χ = zero)).length ≤ triples.length - 1 := by
    refine schwartzZippel_roots_le_deg (triples.length - 1) ⟨errs⟩ S hS ?_ ?_
    · simp only [errs, List.length_map]; omega
    · exact ⟨sub t.c (mul t.a t.b), List.mem_map.mpr ⟨t, htMem, rfl⟩, hne_err⟩
  refine ⟨hroots, ?_⟩
  intro χ εT Δ1 Δ2 hpe h1 h2
  rw [batched_product_residual_eq_mul_delta] at h1 h2
  have heq : mul Δ1 ((UniPoly.mk errs).eval χ) = mul Δ2 ((UniPoly.mk errs).eval χ) :=
    add_right_cancel (h1.trans h2.symm)
  exact LawfulIntegralDomain.mul_right_cancel hpe heq

private theorem list_zipWith_eq_map_of_zero {R : Type} [LawfulCommRing R]
    (Δ : R) (ma mc : List R) (ts : List (Triple R))
    (hma : ma.length = ts.length) (hmc : mc.length = ts.length)
    (hzeroA : ∀ d ∈ List.zipWith (fun m (t : Triple R) => sub m (mul Δ t.a)) ma ts, d = zero)
    (hzeroC : ∀ d ∈ List.zipWith (fun m (t : Triple R) => sub m (mul Δ t.c)) mc ts, d = zero) :
    List.zipWith (fun m_c (p : R × Triple R) => sub m_c (mul p.1 p.2.b)) mc (ma.zip ts) =
      ts.map fun t => sub (mul Δ t.c) (mul (mul Δ t.a) t.b) := by
  induction ts generalizing ma mc with
  | nil =>
    cases ma <;> cases mc <;> simp_all
  | cons t tl ih =>
    cases ma with
    | nil => simp at hma
    | cons a0 atl =>
      cases mc with
      | nil => simp at hmc
      | cons c0 ctl =>
        have ha0 : a0 = mul Δ t.a :=
          (sub_eq_zero_iff' a0 (mul Δ t.a)).mp (hzeroA _ (by simp [List.zipWith]))
        have hc0 : c0 = mul Δ t.c :=
          (sub_eq_zero_iff' c0 (mul Δ t.c)).mp (hzeroC _ (by simp [List.zipWith]))
        simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons, ha0, hc0]
        congr 1
        refine ih atl ctl (by simpa using hma) (by simpa using hmc) ?_ ?_
        · intro d hd; exact hzeroA d (List.mem_cons_of_mem _ hd)
        · intro d hd; exact hzeroC d (List.mem_cons_of_mem _ hd)

/-- **Combined End-to-End Active Triple Soundness (No Unverified MAC Assumption)**:
Given ANY candidate triples `ts` AND ANY candidate MAC lists `ma, mc` (with `ma.length = ts.length`,
`mc.length = ts.length`) under MAC key `Δ`, if ANY triple is wrong (`t.c ≠ t.a * t.b`), then:
- **Either** at least one MAC error in `macErrs` (`m_a - Δ * a` or `m_c - Δ * c`) is nonzero, so
  for every blind error `δR` the batched MAC check `D = 0` rejects for all but at most `2 * ts.length`
  challenges `χ ∈ S`;
- **Or** every MAC is exact (`m_a = Δ * a`, `m_c = Δ * c`), in which case the actual MAC-based
  product check residual `T_raw(χ) = ∑ χ^k (m_{c,k} - m_{a,k} * b_k)` equals `Δ * P_e(χ)`, at most
  `ts.length - 1` challenges `χ ∈ S` annihilate `P_e(χ)`, and for every good `χ` and adversarial
  shift `εT`, at most ONE MAC key `Δ'` satisfies `T_raw(Δ', χ) + εT = 0`. -/
theorem batched_triple_check_complete {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (Δ : R) (ts : List (Triple R)) (ma mc : List R)
    (hma : ma.length = ts.length) (hmc : mc.length = ts.length)
    (S : List R) (hS : S.Nodup)
    (hbad : ∃ t ∈ ts, t.c ≠ mul t.a t.b) :
    let macErrs :=
      List.zipWith (fun m (t : Triple R) => sub m (mul Δ t.a)) ma ts ++
      List.zipWith (fun m (t : Triple R) => sub m (mul Δ t.c)) mc ts
    let prodRes := List.zipWith (fun m_c (p : R × Triple R) => sub m_c (mul p.1 p.2.b)) mc (ma.zip ts)
    let errs := ts.map fun t => sub t.c (mul t.a t.b)
    (∀ δR : R, (S.filter fun χ => decide ((UniPoly.mk (δR :: macErrs)).eval χ = zero)).length ≤
      2 * ts.length) ∨
    ((∀ χ : R, UniPoly.evalCoeffs prodRes χ = mul Δ ((UniPoly.mk errs).eval χ)) ∧
     (S.filter fun χ => decide ((UniPoly.mk errs).eval χ = zero)).length ≤ ts.length - 1 ∧
     (∀ (χ εT Δ1 Δ2 : R), (UniPoly.mk errs).eval χ ≠ zero →
        add (UniPoly.evalCoeffs (ts.map fun t => sub (mul Δ1 t.c) (mul (mul Δ1 t.a) t.b)) χ) εT = zero →
        add (UniPoly.evalCoeffs (ts.map fun t => sub (mul Δ2 t.c) (mul (mul Δ2 t.a) t.b)) χ) εT = zero →
        Δ1 = Δ2)) := by
  intro macErrs prodRes errs
  by_cases hmac : ∃ d ∈ macErrs, d ≠ zero
  · left
    intro δR
    have hlen : macErrs.length = 2 * ts.length := by
      simp [macErrs, List.length_append, List.length_zipWith, hma, hmc, Nat.two_mul]
    rw [← hlen]
    exact batched_mac_check_roots_le_len δR macErrs S hS (Or.inr hmac)
  · right
    have hall0 : ∀ d ∈ macErrs, d = zero := by
      intro d hd
      cases decEq d zero with
      | isTrue h0 => exact h0
      | isFalse hne => exact False.elim (hmac ⟨d, hd, hne⟩)
    have hzeroA : ∀ d ∈ List.zipWith (fun m (t : Triple R) => sub m (mul Δ t.a)) ma ts, d = zero :=
      fun d hd => hall0 d (List.mem_append_left _ hd)
    have hzeroC : ∀ d ∈ List.zipWith (fun m (t : Triple R) => sub m (mul Δ t.c)) mc ts, d = zero :=
      fun d hd => hall0 d (List.mem_append_right _ hd)
    have hprod_eq : prodRes = ts.map fun t => sub (mul Δ t.c) (mul (mul Δ t.a) t.b) :=
      list_zipWith_eq_map_of_zero Δ ma mc ts hma hmc hzeroA hzeroC
    have hres : ∀ χ : R, UniPoly.evalCoeffs prodRes χ = mul Δ ((UniPoly.mk errs).eval χ) := by
      intro χ
      rw [hprod_eq]
      exact batched_product_residual_eq_mul_delta Δ χ ts
    have hps := batched_product_check_sound ts S hS hbad
    exact ⟨hres, hps.1, hps.2⟩

/-! ## 6. Companion `(1, 3)` Trio RSS and `N = 4, d = 2` Barrier -/

/-- Canonical list of `3` parties for `(1, 3)` trio RSS. -/
def fin3 : List (Fin 3) := [0, 1, 2]

/-- Local owner for cross-term `(t, u)` in `(1, 3)` RSS (where `t : Fin 3` excludes party `t`). -/
def trioOwner (t u : Fin 3) : Fin 3 :=
  if t ≠ 0 && u ≠ 0 then 0 else if t ≠ 1 && u ≠ 1 then 1 else 2

theorem trioOwner_holds (t u : Fin 3) : trioOwner t u ≠ t ∧ trioOwner t u ≠ u := by
  revert t u; decide

/-- All `9` ordered pairs of `Fin 3`. -/
def allPairs3 : List (Fin 3 × Fin 3) :=
  fin3.flatMap fun t => fin3.map fun u => (t, u)

/-- Party `p`'s local additive product share in `(1, 3)` RSS. -/
def trioLocalMulShare {R : Type} [CommRingOps R] (x y : Fin 3 → R) (p : Fin 3) : R :=
  ringSum (allPairs3.map fun tu => if trioOwner tu.1 tu.2 = p then mul (x tu.1) (y tu.2) else zero)

/-- **`(1, 3)` Trio Local Multiplication Exactness & Two-Sided `1`-Colluder Secrecy Bijection**. -/
theorem trio3_local_mul_and_secrecy {R : Type} [LawfulCommRing R]
    (x y : Fin 3 → R) (c : Fin 3) (δ : R) :
    let shift3 : R → (Fin 3 → R) → (Fin 3 → R) := fun d v t => if t = c then add (v t) d else v t
    ringSum (fin3.map (trioLocalMulShare x y)) = mul (ringSum (fin3.map x)) (ringSum (fin3.map y)) ∧
    shift3 (neg δ) (shift3 δ x) = x ∧
    shift3 δ (shift3 (neg δ) x) = x ∧
    ringSum (fin3.map (shift3 δ x)) = add (ringSum (fin3.map x)) δ ∧
    (∀ t : Fin 3, t ≠ c → shift3 δ x t = x t) := by
  intro shift3
  have hnd3 : fin3.Nodup := by decide
  have hmem3 : ∀ p : Fin 3, p ∈ fin3 := by decide
  have hmul : ringSum (fin3.map (trioLocalMulShare x y)) =
      mul (ringSum (fin3.map x)) (ringSum (fin3.map y)) := by
    have hpart : ringSum (fin3.map (trioLocalMulShare x y)) =
        ringSum (allPairs3.map fun tu => mul (x tu.1) (y tu.2)) :=
      ringSum_partition allPairs3 fin3 hnd3 (fun tu => trioOwner tu.1 tu.2)
        (fun _ _ => hmem3 _) (fun tu => mul (x tu.1) (y tu.2))
    rw [hpart, allPairs3, ringSum_flatMap, ringSum_map_mul_right]
    refine ringSum_map_congr fun t _ => ?_
    rw [ringSum_map_mul_left]
  have hinv1 : shift3 (neg δ) (shift3 δ x) = x := by
    funext t; dsimp only [shift3]
    by_cases ht : t = c
    · subst ht; simp [add_neg_cancel_right']
    · simp [ht]
  have hinv2 : shift3 δ (shift3 (neg δ) x) = x := by
    funext t; dsimp only [shift3]
    by_cases ht : t = c
    · subst ht; simp [add_assoc, add_left_neg, add_zero]
    · simp [ht]
  have hsum : ringSum (fin3.map (shift3 δ x)) = add (ringSum (fin3.map x)) δ := by
    have hsp : ∀ t : Fin 3, shift3 δ x t = add (x t) (if t = c then δ else zero) := by
      intro t; by_cases ht : t = c <;> simp [shift3, ht, add_zero]
    rw [ringSum_map_congr (fun t _ => hsp t), ringSum_map_add,
        ringSum_ite_eq fin3 hnd3 c (hmem3 c)]
  exact ⟨hmul, hinv1, hinv2, hsum, fun t ht => by simp [shift3, ht]⟩

/-- The `6` excluded `2`-subsets of `Fin 4` for hypothetical `(2, 4)` RSS. -/
def exclPair4 : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- Whether party `p : Fin 4` holds excluded-pair component `t : Fin 6` in `(2, 4)` RSS. -/
def holds4 (p : Fin 4) (t : Fin 6) : Bool :=
  !((exclPair4 t).1 == p || (exclPair4 t).2 == p)

/-- **`N = 4, d = 2` Local Multiplication Barrier**:
Under the `6` excluded `2`-subsets `exclPair4` of `Fin 4` (`holds4`), the disjoint excluded pairs
`t = 0` (`(0, 1)`) and `u = 5` (`(2, 3)`) leave NO party `p : Fin 4` holding both components
(`holds4 p t = true ∧ holds4 p u = true` is impossible for every `p`). -/
theorem four_party_d2_no_local_holder :
    ∃ t u : Fin 6, ∀ p : Fin 4, !(holds4 p t && holds4 p u) = true := by
  exact ⟨0, 5, by decide⟩

/-- **Naive `1`-Recipient MAC Resharing Counterexample (Why `2`-Recipient Resharing Is Necessary)**:
If sender `0` splits its local product share `z0` using seeds `t1 = 9` (excluded `(3, 4)`, held by
`{0, 1, 2}`) and `t2 = 8` (excluded `(2, 4)`, held by `{0, 1, 3}`) and sends `w = z0 - r1 - r2`
to recipient `4`, then party `1` holds BOTH `t1` and `t2` while party `4` receives `w`, so the
allowed `2`-party coalition `{1, 4}` reconstructs `z0 = w + r2 + r1` identically over every
`LawfulCommRing R`. -/
theorem naive_one_recipient_reshare_leaks_to_coalition {R : Type} [LawfulCommRing R]
    (z0 r1 r2 : R) :
    let t1 : Fin 10 := 9 -- excluded (3, 4), held by {0, 1, 2}
    let t2 : Fin 10 := 8 -- excluded (2, 4), held by {0, 1, 3}
    let w := sub (sub z0 r1) r2
    holds 0 t1 = true ∧ holds 0 t2 = true ∧
    holds 1 t1 = true ∧ holds 1 t2 = true ∧
    holds 4 t1 = false ∧ holds 4 t2 = false ∧
    add (add w r2) r1 = z0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [add_sub_cancel_right', add_sub_cancel_right']

#assert_std_axioms
  rss5_combinatorics
  rosterOwner_holds
  rosterOwner4_holds
  holders3_spec
  local_mul_sum_eq
  rss_to_trio_sum_eq
  rss_to_quad_sum_eq
  reshareTerm_sum_eq
  mulAndReshare5_sum_eq
  degree1_mask_coalition_bijection
  rss_to_any_trio_exact_and_secret
  rss_to_any_quad_exact_and_secret
  reshare5_product_coalition_bijection
  localMulShare_shift_colluders_invariant
  mulAndReshare5_coalition_bijection
  mulAndReshare5_trio_secret
  zeroShare5_exact_and_coalition_bijection
  opened_zero_check_coalition_bijection
  masked_open_coalition_bijection
  unanimous_open_catches_any_shift
  batched_mac_check_roots_le_len
  batched_product_residual_eq_mul_delta
  batched_product_check_sound
  batched_triple_check_complete
  trio3_local_mul_and_secrecy
  four_party_d2_no_local_holder
  naive_one_recipient_reshare_leaks_to_coalition

end PanZk.Pool.FlowZeroLeakRss
