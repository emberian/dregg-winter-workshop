import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic
import Dsig.Tactics.StdAxioms

/-!
# The sharing of a round's sealing key: as many shares as the base give it, fewer say nothing of it

`solana_squared::round_layer` seals what a member gives in a precommit under a key drawn from a secret that is shared
among the seats (`RoundBook::layer`, `RoundKeys::open`). Each seat has a pad, made from its seed of the round. The
sharing polynomial has degree below the number of the *base* seats (the first `n - f`) and goes through their pads;
the secret is its value at zero; a later seat's share is its value at that seat's point, and the layer carries the
*correction*, that share less the seat's pad. An opener that has the pads of some seats adds the corrections and
interpolates at zero.

`PanZk.Zkvm.RoundKeyLayer` counts the seeds of a round and takes two facts of this sharing as given. They are proved
here, for any field and any distinct points other than zero:

* `opened_eq_secret`: the pads of any seats as many as the base, with the layer's corrections, give the secret.
* `fewer_say_nothing`: for the pads of fewer seats, every value is the secret of some pads that those seats hold the
  same and that give the same correction for every seat. So what an opener has from fewer seats is what it would have
  whatever the secret is. `opened_of_view`: an opener's result is a function of that alone.

A share in the Rust is sixteen elements of GF(2^16) and the sharing is made element by element: sixteen of these.

Not said here: that the pad of one round's seed says nothing of another round's (pads are a hash of the seed, the
round's index, the holder and the dealer), and that a layer's tags, which are hashes of the shares, say nothing of
them. And GF(2^16) as the Rust reduces it is taken to be a field.
-/

open Polynomial Finset

namespace DsigReal.RoundKeySharing

variable {F : Type*} [Field F] {n : ℕ}

/-- A dealer's sharing polynomial: of degree below the number of `base` seats, through their pads. -/
noncomputable def sharing (base : Finset (Fin n)) (x pad : Fin n → F) : F[X] :=
  Lagrange.interpolate base x pad

/-- What the sealing key is drawn from: the polynomial at zero. -/
noncomputable def secret (base : Finset (Fin n)) (x pad : Fin n → F) : F :=
  (sharing base x pad).eval 0

/-- Seat `i`'s share: the polynomial at its point. -/
noncomputable def share (base : Finset (Fin n)) (x pad : Fin n → F) (i : Fin n) : F :=
  (sharing base x pad).eval (x i)

/-- What a layer carries for seat `i`: its share less its pad. -/
noncomputable def correction (base : Finset (Fin n)) (x pad : Fin n → F) (i : Fin n) : F :=
  share base x pad i - pad i

/-- What an opener makes of the pads of the seats `A` and a layer's corrections. -/
noncomputable def opened (A : Finset (Fin n)) (x pad corr : Fin n → F) : F :=
  (Lagrange.interpolate A x fun i => pad i + corr i).eval 0

section

variable {base A : Finset (Fin n)} {x : Fin n → F}

/-- A base seat's share is its pad. -/
theorem share_of_base (hx : Function.Injective x) (pad : Fin n → F) {i : Fin n} (hi : i ∈ base) :
    share base x pad i = pad i :=
  Lagrange.eval_interpolate_at_node pad hx.injOn hi

/-- So a layer carries nothing for it. -/
theorem correction_of_base (hx : Function.Injective x) (pad : Fin n → F) {i : Fin n} (hi : i ∈ base) :
    correction base x pad i = 0 := by
  rw [correction, share_of_base hx pad hi, sub_self]

theorem degree_sharing_lt (hx : Function.Injective x) (pad : Fin n → F) : (sharing base x pad).degree < #base :=
  Lagrange.degree_interpolate_lt pad hx.injOn

/-- An opener's result is a function of the pads of its seats and the corrections. -/
theorem opened_of_view {pad pad' : Fin n → F} (corr : Fin n → F) (h : ∀ i ∈ A, pad' i = pad i) :
    opened A x pad' corr = opened A x pad corr := by
  have e : Lagrange.interpolate A x (fun i => pad' i + corr i) = Lagrange.interpolate A x fun i => pad i + corr i :=
    Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => by simp [h i hi]
  rw [opened, opened, e]

/-- **The pads of any seats as many as the base, with the layer's corrections, give the secret.** -/
theorem opened_eq_secret (hx : Function.Injective x) (pad : Fin n → F) (hA : #base ≤ #A) :
    opened A x pad (correction base x pad) = secret base x pad := by
  have e : sharing base x pad = Lagrange.interpolate A x fun i => pad i + correction base x pad i :=
    Lagrange.eq_interpolate_of_eval_eq _ hx.injOn
      (lt_of_lt_of_le (degree_sharing_lt hx pad) (by exact_mod_cast hA)) fun i _ => by
        simp only [correction, share]
        ring
  rw [opened, ← e, secret]

/-- A polynomial of degree below `d` that takes the values of `p` at the seats of `A`, fewer than `d`, and any value
`s` at zero. -/
theorem exists_same_at_seats_other_at_zero (h0 : ∀ i, x i ≠ 0) (p : F[X]) {d : ℕ} (hp : p.degree < d) (hA : #A < d)
    (s : F) : ∃ q : F[X], q.degree < d ∧ (∀ i ∈ A, q.eval (x i) = p.eval (x i)) ∧ q.eval 0 = s := by
  have hN : (Lagrange.nodal A x).eval 0 ≠ 0 := Lagrange.eval_nodal_not_at_node fun i _ => (h0 i).symm
  refine ⟨p + ((s - p.eval 0) / (Lagrange.nodal A x).eval 0) • Lagrange.nodal A x, ?_, fun i hi => ?_, ?_⟩
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt hp ((degree_smul_le _ _).trans_lt ?_))
    rw [Lagrange.degree_nodal]
    exact_mod_cast hA
  · simp [eval_smul, Lagrange.eval_nodal_at_node hi]
  · have h : (s - p.eval 0) / (Lagrange.nodal A x).eval 0 * (Lagrange.nodal A x).eval 0 = s - p.eval 0 :=
      div_mul_cancel₀ _ hN
    simp only [eval_add, eval_smul, smul_eq_mul, h]
    ring

/-- **The pads of fewer seats than the base say nothing of the secret.** Whatever the pads are, for every value `s`
there are pads that the seats of `A` hold the same, that give the same correction for every seat, and whose secret is
`s`. -/
theorem fewer_say_nothing (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (pad : Fin n → F) (hA : #A < #base) (s : F) :
    ∃ pad' : Fin n → F, (∀ i ∈ A, pad' i = pad i) ∧ (∀ i, correction base x pad' i = correction base x pad i) ∧
      secret base x pad' = s := by
  obtain ⟨q, hq, hqA, hq0⟩ :=
    exists_same_at_seats_other_at_zero h0 (sharing base x pad) (degree_sharing_lt hx pad) hA s
  -- Pads that make `q` the sharing polynomial and leave every correction as it is.
  have hsh : sharing base x (fun i => q.eval (x i) - correction base x pad i) = q :=
    (Lagrange.eq_interpolate_of_eval_eq _ hx.injOn hq fun i hi => by
      simp [correction_of_base hx pad hi]).symm
  refine ⟨fun i => q.eval (x i) - correction base x pad i, fun i hi => ?_, fun i => ?_, ?_⟩
  · show q.eval (x i) - correction base x pad i = pad i
    rw [hqA i hi, correction, share]
    ring
  · show share base x _ i - (q.eval (x i) - correction base x pad i) = correction base x pad i
    rw [share, hsh]
    ring
  · rw [secret, hsh, hq0]

/-- The two together: with as many seats as the base an opener has the secret, and with fewer, pads that it cannot
tell from the dealer's have any other secret. -/
theorem opens_exactly_at_the_base (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (pad : Fin n → F) :
    (#base ≤ #A → opened A x pad (correction base x pad) = secret base x pad) ∧
      (#A < #base → ∀ s, ∃ pad', opened A x pad' (correction base x pad') = opened A x pad (correction base x pad) ∧
        secret base x pad' = s) :=
  ⟨opened_eq_secret hx pad, fun hA s => by
    obtain ⟨pad', same, corr, sec⟩ := fewer_say_nothing hx h0 pad hA s
    have e : correction base x pad' = correction base x pad := funext corr
    refine ⟨pad', ?_, sec⟩
    rw [e]
    exact opened_of_view _ same⟩

end

/-- Points for four seats over the field of seven elements, as the Rust numbers them (`seat + 1`): distinct, and
none is zero. -/
theorem points_exist : ∃ x : Fin 4 → ZMod 7, Function.Injective x ∧ ∀ i, x i ≠ 0 :=
  ⟨fun i => (i.val : ZMod 7) + 1, by decide, by decide⟩

#assert_std_axioms share_of_base correction_of_base degree_sharing_lt opened_of_view opened_eq_secret
  exists_same_at_seats_other_at_zero fewer_say_nothing opens_exactly_at_the_base points_exist

end DsigReal.RoundKeySharing
