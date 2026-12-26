import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.ZMod
import Dsig.Tactics.StdAxioms
import PanZk.Zkvm.RoundKeyLayer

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

`Layer.layer_tag_share_hiding` composes these equations with the ideal function permutations of
`PanZk.Zkvm.RoundKeyLayer` for a whole tagged share. `Layer.counts_without_keys` counts possible observations
when fewer than the threshold of seeds of a round have been sent.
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

/-! ## A precommit with ideal pad and tag functions

Use the two domain-separated tables of `PanZk.Zkvm.RoundKeyLayer.Ideal`. The holder seeds, public setup, salt
and binding are fixed. We count the pairs of tables giving a specified observation. A share is a vector
of sixteen field elements and has one tag. The observation includes every other round's pads, the other dealers'
pads, the exposed seats' pads and shares, all corrections, all tags and the exposed seats' entire tag rows.
It excludes the hidden inputs' oracle answers other than the tags themselves and makes no claim about the
sealed body, seed commitments, concrete hash functions or the Rust field implementation. -/

namespace Layer

open PanZk.Zkvm.RoundKeyLayer PanZk.Zkvm.RoundKeyLayer.Ideal
open PanZk.Zkvm.GuestPrivacy (Match extend)
open PanZk.Zkvm.FractalSolanaSquared (cnt)

def disclosed (n : ℕ) (S : Seeds) (r : ℕ) : Finset (Fin n) :=
  univ.filter fun i => S r i.val = true

theorem card_disclosed (S : Seeds) (r n : ℕ) : #(disclosed n S r) = cnt n (S r) := by
  simp only [disclosed, Finset.card_filter]
  induction n with
  | zero => simp [cnt]
  | succ n ih => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, cnt]

variable {K : Type} [Field K] {base A : Finset (Fin n)} {x : Fin n → K}

abbrev WordVec (K : Type) := Fin 16 → K
abbrev Schedule (n : ℕ) := RoundId → Fin n → Seed
abbrev Coins (n : ℕ) (K : Type) := PadTable n (WordVec K) × TagTable n (WordVec K)

def row (seed : Schedule n) (r : RoundId) (d : Fin n) (H : PadTable n (WordVec K)) (i : Fin n) :=
  pads seed r H (d, i)

noncomputable def shares (base : Finset (Fin n)) (x : Fin n → K) (p : Fin n → WordVec K) (i : Fin n) : WordVec K :=
  fun j => share base x (fun k => p k j) i

noncomputable def keyMaterial (base : Finset (Fin n)) (x : Fin n → K) (p : Fin n → WordVec K) : WordVec K :=
  fun j => secret base x (fun k => p k j)

/-- Apply the old interpolation theorem at zero pads. The resulting increment changes no correction,
and vanishes on the exposed seats. One increment works for every starting pad vector. -/
private theorem increment (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (hA : #A < #base)
    (z : WordVec K) :
    ∃ v : Fin n → WordVec K, (∀ i ∈ A, v i = 0) ∧ shares base x v = v ∧ keyMaterial base x v = z := by
  choose w hw hc hs using fun j => fewer_say_nothing hx h0 (0 : Fin n → K) hA (z j)
  refine ⟨fun i j => w j i, fun i hi => funext fun j => hw j i hi, ?_, funext hs⟩
  funext i j
  change share base x (w j) i = w j i
  have e := hc j i
  have hz : correction base x 0 i = 0 := by simp [correction, share, sharing]
  rw [hz, correction] at e
  exact sub_eq_zero.mp e

/-- Observation before tags. Include the equality test on the secret to count each possible value. -/
noncomputable def before (base A : Finset (Fin n)) (x : Fin n → K) (seed : Schedule n) (r : RoundId)
    (d : Fin n) (a : WordVec K) (H : PadTable n (WordVec K)) :=
  let p := row seed r d H
  ((fun i (_ : i ∈ A) => shares base x p i),
    (fun i (_ : i ∈ A) => p i),
    (fun i j => correction base x (fun k => p k j) i),
    (fun s (_ : s ≠ r) => pads seed s H),
    (fun e (_ : e ≠ d) => row seed r e H),
    keyMaterial base x p = a)

noncomputable def tagged (base A : Finset (Fin n)) (x : Fin n → K) (seed : Schedule n)
    (r : RoundId) (d : Fin n) (H : PadTable n (WordVec K)) :=
  tagView (fun i => i ∈ A) (shares base x (row seed r d H))

noncomputable def view (base A : Finset (Fin n)) (x : Fin n → K) (seed : Schedule n)
    (r : RoundId) (d : Fin n) (a : WordVec K) :=
  extend (before base A x seed r d a) (tagged base A x seed r d)

/-- Translate just the selected dealer's pads. The same shift is used for every table, so subtraction
is its inverse. The sharing polynomial is linear in its base pads. -/
private theorem before_match (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (hA : #A < #base)
    (seed : Schedule n) (r : RoundId) (d : Fin n) (a b : WordVec K) :
    Nonempty (Match (before base A x seed r d a) (before base A x seed r d b)) := by
  obtain ⟨v, hv, hs, hz⟩ := increment hx h0 hA (b - a)
  let shift := fun q : Pair n => if q.1 = d then v q.2 else 0
  let f := fun q (y : WordVec K) => y + shift q
  let g := fun q (y : WordVec K) => y - shift q
  refine ⟨⟨change (padKey seed r) f, change (padKey seed r) g,
    change_cancel _ f g (fun _ _ => add_sub_cancel_right _ _),
    change_cancel _ g f (fun _ _ => sub_add_cancel _ _), ?_⟩⟩
  intro H
  let p := row seed r d H
  have shifted : row seed r d (change (padKey seed r) f H) = p + v := by
    funext i
    simp [row, pads, read_change, f, shift, p]
  have addShares : shares base x (p + v) = shares base x p + v := by
    conv => rhs; rw [← hs]
    funext i j
    change share base x ((fun k => p k j) + (fun k => v k j)) i = _
    simp only [share, shares, sharing, map_add, eval_add, Pi.add_apply]
  have addKey : keyMaterial base x (p + v) = keyMaterial base x p + (b - a) := by
    rw [← hz]
    funext j
    change secret base x ((fun k => p k j) + (fun k => v k j)) = _
    simp only [secret, keyMaterial, sharing, map_add, eval_add, Pi.add_apply]
  simp only [before, shifted]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · funext i hi
    change shares base x (p + v) i = shares base x p i
    rw [addShares]
    simp [hv i hi]
  · funext i hi
    simp [hv i hi, p]
  · funext i j
    change shares base x (p + v) i j - (p + v) i j = shares base x p i j - p i j
    rw [addShares]
    simp
  · funext s h q
    exact change_other (padKey seed r) f H q (padKey seed s q) (fun e => h (congrArg Prod.fst e))
  · funext e h i
    simp [row, pads, read_change, f, shift, h]
  · apply propext
    change keyMaterial base x (p + v) = b ↔ keyMaterial base x p = a
    rw [addKey, ← eq_sub_iff_add_eq, sub_sub_cancel]

/-- **Below threshold the entire tagged observation has the same counts for every secret.** The
permutation of pad tables fixes the known shares. For each resulting pair of sharings use the permutation
of tag tables that preserves exactly these rows and every published tag. -/
theorem layer_tag_share_hiding (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (hA : #A < #base)
    (seed : Schedule n) (r : RoundId) (d : Fin n) (a b : WordVec K) :
    Nonempty (Match (view base A x seed r d a) (view base A x seed r d b)) := by
  obtain ⟨m⟩ := before_match hx h0 hA seed r d a b
  refine ⟨m.append (f := tagged base A x seed r d) (g := tagged base A x seed r d) ?_⟩
  intro H
  have same : ∀ i ∈ A, shares base x (row seed r d H) i = shares base x (row seed r d (m.go H)) i :=
    fun i hi => (congrFun (congrFun (congrArg Prod.fst (m.same H)) i) hi).symm
  exact (matchTags (fun i => i ∈ A) _ _ same).post Prod.fst

/-- From the actual seed predicate in `RoundKeyLayer`, count arbitrary observations, including conditioning
on any particular public statement, disclosed shares, corrections, tags and other rounds. -/
theorem counts_without_keys [Finite K] (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (S : Seeds) (rounds : ℕ) (r : RoundId) (few : ¬ Keys n (#base) S (roundNumber rounds r))
    (seed : Schedule n) (d : Fin n) (a b : WordVec K)
    (test : _ → Prop) :
    Nat.card {c : Coins n K // test (view base (disclosed n S (roundNumber rounds r)) x seed r d a c)} =
    Nat.card {c : Coins n K // test (view base (disclosed n S (roundNumber rounds r)) x seed r d b c)} := by
  have hA : #(disclosed n S (roundNumber rounds r)) < #base := by
    rw [card_disclosed]
    exact Nat.lt_of_not_ge few
  obtain ⟨m⟩ := layer_tag_share_hiding hx h0 hA seed r d a b
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (⟨m.go, m.back, m.left, m.right⟩ : Coins n K ≃ Coins n K)
    (fun c => iff_of_eq (congrArg test (m.same c).symm))

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- In the four-seat schedule the known seats include a base seat and the corrected seat. Both
zero and a nonzero secret have witnesses with exactly the same observations at round 0, and round 3
meets the threshold. -/
theorem relock_example :
    let B : Finset (Fin 4) := {0, 1, 2}
    let A := disclosed 4 relockSeeds 0
    let seed : Schedule 4 := fun _ _ => 0
    #B = 3 ∧ A = {0, 3} ∧ ¬ Keys 4 3 relockSeeds 0 ∧ Keys 4 3 relockSeeds 3 ∧
    ∃ (x : Fin 4 → ZMod 7) (c c' : Coins 4 (ZMod 7)), Function.Injective x ∧ (∀ i, x i ≠ 0) ∧
      keyMaterial B x (row seed (0, 0) 0 c.1) = 0 ∧
      keyMaterial B x (row seed (0, 0) 0 c'.1) = 1 ∧
      view B A x seed (0, 0) 0 0 c = view B A x seed (0, 0) 0 1 c' := by
  intro B A seed
  obtain ⟨x, hx, h0⟩ := points_exist
  obtain ⟨m⟩ := layer_tag_share_hiding (base := B) (A := A) hx h0 (by decide) seed (0, 0) 0 0 1
  let c : Coins 4 (ZMod 7) := (fun _ _ => 0, fun _ _ => 0)
  have hz : keyMaterial B x (row seed (0, 0) 0 c.1) = 0 := by
    funext j
    simp [keyMaterial, row, pads, Ideal.read, c, secret, sharing]
  have e := m.same c
  refine ⟨by decide, by decide, by decide, by decide, x, c, m.go c, hx, h0, hz, ?_, e.symm⟩
  exact Eq.mpr (congrArg (fun o => o.1.2.2.2.2.2) e) hz

#assert_std_axioms card_disclosed layer_tag_share_hiding counts_without_keys relock_example

end Layer

end DsigReal.RoundKeySharing
