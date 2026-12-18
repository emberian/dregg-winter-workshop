-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.BinField.BinExt

/-!
# `Dsig.Piop.SpanRlc` — two runs of words are equal when one random linear combination agrees

A range operation whose length is data (a copy, a compare, a set) checks a run of `n` words
against another run, or against a constant, with one identity instead of `n`: after both runs are
committed, the verifier draws `r` and the prover shows `Σ_{i<n} r^i a_i = Σ_{i<n} r^i b_i`
(`rlc a r = rlc b r`, Horner's form `UniPoly.evalCoeffs`). The difference is a polynomial in `r`
of degree below `n` whose coefficients are `a_i - b_i`; a nonzero one has at most `n - 1` roots
(`Piop.UniPoly.schwartzZippel_roots_le_deg`). So:

* `rlc_roots_le` — **soundness**: for runs `a ≠ b` of length `n`, among any distinct challenges
  `S` at most `n - 1` make the identity hold. Over the channel's field `BinExt320` (`GF(2^320)`,
  `rlc_roots_le_binExt320`), drawing `r` uniformly from it, the identity holds for unequal runs
  with probability at most `(n - 1) / 2^320`.
* `eq_of_rlc_roots` — the same read the other way: if more than `n - 1` distinct challenges make
  the identity hold, the runs are equal.
* `rlc_map_roots_le` — for runs of words (`W`, 64-bit words) embedded in the field by an injective
  map, the same bound on the words themselves.
* `rlc_replicate` — a set (`memset`) compares with the constant run, `Σ r^i c`, which the verifier
  computes itself.

The identity's two sides come from committed words: a destination run the copy commits, and a
source window of a region committed once (call data, code, return data, an input region before
its first write). How the circuit evaluates the sides (a linear claim on the committed words, or
a running sum) is the protocol's; what this module gives is that agreement at the drawn challenge
means equal runs, except with the stated probability.
-/

namespace Dsig.Piop.SpanRlc

open Dsig.Piop CommRingOps

set_option autoImplicit false

variable {R : Type}

/-- `Σ_{i < n} r^i a_i`, in Horner's form. -/
def rlc [CommRingOps R] (a : List R) (r : R) : R := UniPoly.evalCoeffs a r

/-- The difference run. -/
def diff [CommRingOps R] (a b : List R) : List R := List.zipWith sub a b

theorem rlc_diff [LawfulCommRing R] : ∀ (a b : List R), a.length = b.length → ∀ r,
    rlc (diff a b) r = sub (rlc a r) (rlc b r)
  | [], [], _, r => by simp [rlc, diff, UniPoly.evalCoeffs, LawfulCommRing.sub_self]
  | x :: a, y :: b, h, r => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := rlc_diff a b h r
    simp only [rlc, diff, List.zipWith_cons_cons, UniPoly.evalCoeffs] at ih ⊢
    rw [ih, LawfulCommRing.mul_sub, LawfulCommRing.add_sub_sub_comm]

theorem diff_length [CommRingOps R] (a b : List R) (h : a.length = b.length) :
    (diff a b).length = a.length := by
  simp [diff, List.length_zipWith, h]

/-- Runs whose difference run is all zero are equal. -/
theorem eq_of_diff_zero [LawfulCommRing R] : ∀ (a b : List R), a.length = b.length →
    (∀ c ∈ diff a b, c = zero) → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, h, hz => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [diff, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
    rw [LawfulCommRing.eq_of_sub_eq_zero hz.1, eq_of_diff_zero a b h hz.2]

/-- A run that differs has a nonzero difference word. -/
theorem diff_ne_zero [LawfulCommRing R] : ∀ (a b : List R), a.length = b.length → a ≠ b →
    ∃ c ∈ diff a b, c ≠ zero := by
  intro a b h hne
  exact Classical.byContradiction fun hall => hne (eq_of_diff_zero a b h fun c hc =>
    Classical.byContradiction fun hc0 => hall ⟨c, hc, hc0⟩)

/-- The constant run, against which a set compares. -/
theorem rlc_replicate_succ [CommRingOps R] (c r : R) (n : Nat) :
    rlc (List.replicate (n + 1) c) r = add c (mul r (rlc (List.replicate n c) r)) := rfl

theorem map_inj {W : Type} {e : W → R} (he : Function.Injective e) :
    ∀ (a b : List W), a.map e = b.map e → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [he h.1, map_inj he a b h.2]

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- **Soundness of one identity per run.** Unequal runs of length `n + 1` agree at no more than
`n` of any distinct challenges. -/
theorem rlc_roots_le (n : Nat) (a b : List R) (ha : a.length = n + 1) (hb : b.length = n + 1)
    (hne : a ≠ b) (S : List R) (hS : S.Nodup) :
    (S.filter fun r => decide (rlc a r = rlc b r)).length ≤ n := by
  have hlen : (diff a b).length ≤ n + 1 := Nat.le_of_eq (by rw [diff_length a b (by rw [ha, hb]), ha])
  have hsz := schwartzZippel_roots_le_deg n ⟨diff a b⟩ S hS hlen
    (diff_ne_zero a b (by rw [ha, hb]) hne)
  have hcongr : (S.filter fun r => decide (rlc a r = rlc b r)) =
      S.filter fun r => decide ((⟨diff a b⟩ : UniPoly R).eval r = zero) := by
    apply List.filter_congr
    intro r _
    have e : (⟨diff a b⟩ : UniPoly R).eval r = sub (rlc a r) (rlc b r) := rlc_diff a b (by rw [ha, hb]) r
    rw [e]
    by_cases h : rlc a r = rlc b r
    · simp [h, LawfulCommRing.sub_self]
    · have : sub (rlc a r) (rlc b r) ≠ zero := fun h0 => h (LawfulCommRing.eq_of_sub_eq_zero h0)
      simp [h, this]
  rw [hcongr]; exact hsz

/-- Agreement at more than `n` distinct challenges makes runs of length `n + 1` equal. -/
theorem eq_of_rlc_roots (n : Nat) (a b : List R) (ha : a.length = n + 1) (hb : b.length = n + 1)
    (S : List R) (hS : S.Nodup) (hgt : n < (S.filter fun r => decide (rlc a r = rlc b r)).length) :
    a = b := by
  exact Classical.byContradiction fun hne => by
    have := rlc_roots_le n a b ha hb hne S hS
    omega

/-- **Runs of words.** For words embedded in the field injectively, unequal runs of `n + 1` words
agree at no more than `n` of any distinct challenges. -/
theorem rlc_map_roots_le {W : Type} (e : W → R) (he : Function.Injective e) (n : Nat) (a b : List W)
    (ha : a.length = n + 1) (hb : b.length = n + 1) (hne : a ≠ b) (S : List R) (hS : S.Nodup) :
    (S.filter fun r => decide (rlc (a.map e) r = rlc (b.map e) r)).length ≤ n :=
  rlc_roots_le n (a.map e) (b.map e) (by simp [ha]) (by simp [hb])
    (fun h => hne (map_inj he a b h)) S hS

end Dsig.Piop.SpanRlc

namespace Dsig.BinField

open Dsig.Piop

/-- **Over the channel's field** `GF(2^320)`: unequal runs of `n + 1` elements agree at no more
than `n` of any distinct challenges, so a uniform challenge passes them with probability at most
`n / 2^320`. -/
theorem rlc_roots_le_binExt320 (n : Nat) (a b : List BinExt320) (ha : a.length = n + 1)
    (hb : b.length = n + 1) (hne : a ≠ b) (S : List BinExt320) (hS : S.Nodup) :
    (S.filter fun r => decide (SpanRlc.rlc a r = SpanRlc.rlc b r)).length ≤ n :=
  SpanRlc.rlc_roots_le n a b ha hb hne S hS

end Dsig.BinField
