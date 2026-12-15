import Hfhss.StreamReinsPire

/-!
# One key-switch dot product for a batch of encrypted projections

A StreamSession row can use one upload across distinct layers. The layers may
have different input and output widths. The public maps, ordered inputs,
upload and responses must all be fixed before independent probe coordinates
are drawn. The summed adjoint must be computed or authenticated against
those maps. These lemmas establish the linear check and the unique passing
coordinate for a fixed error. They do not authenticate the maps, certify a
Fiat–Shamir sampler, or prove a nonlinear transition between layers.

Keep the per-response pre-decryption gate. A later public batch can check
work already done, but cannot justify decrypting unchecked answers earlier.
-/

namespace Hfhss.StreamReinsPire.Batch

open Lean.Grind

variable {R : Type} [CommRing R]

/-- A public linear map and the encrypted input for one layer of one row. -/
structure Layer (R : Type) where
  K : Nat
  N : Nat
  W : Nat → Nat → R
  H : Nat → Nat → R
  B : Nat → R

/-- The response determined by the input, maps and shared upload of length L. -/
def expected (L : Nat) (layers : Nat → Layer R) (ksk : Nat → R) (t j : Nat) : R :=
  sumTo (fun k => (layers t).B k * (layers t).W k j) (layers t).K +
  sumTo (fun l => (layers t).H j l * ksk l) L

def project (T : Nat) (layers : Nat → Layer R) (rho out : Nat → Nat → R) : R :=
  sumTo (fun t => sumTo (fun j => rho t j * out t j) (layers t).N) T

def scan (a : Layer R) (rho : Nat → R) : R :=
  sumTo (fun k => sumTo (fun j => a.W k j * rho j) a.N * a.B k) a.K

def adjoint (a : Layer R) (rho : Nat → R) (l : Nat) : R :=
  sumTo (fun j => rho j * a.H j l) a.N

/-- Sum all layer adjoints first, then touch the shared upload once. -/
def checkValue (T L : Nat) (layers : Nat → Layer R) (ksk : Nat → R) (rho : Nat → Nat → R) : R :=
  sumTo (fun t => scan (layers t) (rho t)) T +
  sumTo (fun l => sumTo (fun t => adjoint (layers t) (rho t) l) T * ksk l) L

/-- Equality with the sum of separate right-hand sides. -/
theorem fold_adjoint (T L : Nat) (layers : Nat → Layer R) (ksk : Nat → R) (rho : Nat → Nat → R) :
    sumTo (fun t => scan (layers t) (rho t) +
      sumTo (fun l => adjoint (layers t) (rho t) l * ksk l) L) T =
    checkValue T L layers ksk rho := by
  unfold checkValue
  rw [sumTo_add, sumTo_comm T L (fun t l => adjoint (layers t) (rho t) l * ksk l)]
  congr 1
  exact sumTo_congr _ _ L (fun l _ => sumTo_mul_right _ _ _)

/-- Every honest response batch passes for every probe. -/
theorem complete (T L : Nat) (layers : Nat → Layer R) (ksk : Nat → R) (rho : Nat → Nat → R) :
    project T layers rho (expected L layers ksk) = checkValue T L layers ksk rho := by
  rw [← fold_adjoint]
  apply sumTo_congr
  intro t _
  exact direct_complete (layers t).K (layers t).N L (layers t).W (layers t).H
    (layers t).B ksk (rho t) (expected L layers ksk t) (fun _ => rfl)

private theorem term_eq (n i : Nat) (hi : i < n) {f g : Nat → R}
    (agree : ∀ j, j < n → j ≠ i → f j = g j) (h : sumTo f n = sumTo g n) : f i = g i := by
  have rest : sumTo (fun j => if j = i then 0 else f j) n =
      sumTo (fun j => if j = i then 0 else g j) n := by
    apply sumTo_congr
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, agree j hj hji]
  rw [sumTo_split_at f i n hi, sumTo_split_at g i n hi, rest] at h
  grind

private theorem project_error (T : Nat) (layers : Nat → Layer R) (rho out b : Nat → Nat → R) :
    project T layers rho (fun t j => out t j - b t j) + project T layers rho b =
      project T layers rho out := by
  unfold project
  rw [← sumTo_add]
  apply sumTo_congr
  intro t _
  rw [← sumTo_add]
  exact sumTo_congr _ _ _ (fun _ _ => by grind)

/-- At any erroneous coordinate with cancellable difference, fixing the
remaining probes leaves at most one passing value. Over a field a fresh
independent uniform probe thus has error at most 1/q per fixed wrong batch. -/
theorem sound (T L : Nat) (layers : Nat → Layer R) (ksk : Nat → R)
    (out rho sigma : Nat → Nat → R) (t i : Nat) (ht : t < T) (hi : i < (layers t).N)
    (agree : ∀ a j, a < T → j < (layers a).N → (a ≠ t ∨ j ≠ i) → rho a j = sigma a j)
    (cancel : ∀ x y, (out t i - expected L layers ksk t i) * x =
      (out t i - expected L layers ksk t i) * y → x = y)
    (hr : project T layers rho out = checkValue T L layers ksk rho)
    (hs : project T layers sigma out = checkValue T L layers ksk sigma) :
    rho t i = sigma t i := by
  let err := fun a j => out a j - expected L layers ksk a j
  have zero : ∀ p, project T layers p out = checkValue T L layers ksk p →
      project T layers p err = 0 := by
    intro p hp
    have h := project_error T layers p out (expected L layers ksk)
    rw [complete, hp] at h
    unfold err
    grind
  have same := (zero rho hr).trans (zero sigma hs).symm
  unfold project at same
  have row := term_eq T t ht (f := fun a => sumTo (fun j => rho a j * err a j) (layers a).N)
    (g := fun a => sumTo (fun j => sigma a j * err a j) (layers a).N)
    (fun a ha hat => sumTo_congr _ _ _ (fun j hj => by rw [agree a j ha hj (.inl hat)])) same
  have coord := term_eq (layers t).N i hi (f := fun j => rho t j * err t j)
    (g := fun j => sigma t j * err t j) (fun j hj hji => by rw [agree t j ht hj (.inr hji)]) row
  apply cancel
  unfold err at coord
  grind

/-- Reusing one probe on two layers would let equal and opposite errors cancel. -/
theorem reused_probe_cancels (r d : R) : r * d + r * (-d) = 0 := by grind

end Hfhss.StreamReinsPire.Batch

#assert_std_axioms
  Hfhss.StreamReinsPire.Batch.fold_adjoint
  Hfhss.StreamReinsPire.Batch.complete
  Hfhss.StreamReinsPire.Batch.sound
  Hfhss.StreamReinsPire.Batch.reused_probe_cancels
