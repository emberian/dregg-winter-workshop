import PanZk.Zkvm.LineFold

/-!
# One round over the table index of a forest opening

`dsig_binfield::pcs::forest` opens several committed tables with one
opening. Before the opening's own sum-check it binds the table index:
a round pairs the tables `(p0, p1)` with their weights `(w0, w1)`, the
prover sends `(c0, c2)`, and at the coin `t` the pair becomes the table
`line p0 p1 t` with the weight `line w0 w1 t` and the claim becomes
`sent claim c0 c2 t`.

`round_bound` counts, for coins drawn after the message, how many of
them leave a false claim true. `round_complete` gives the message that
keeps a true claim true at every coin. Both are about the round's
equation over the index set of the tables' coefficients. The Rust
computes `sent` in `sumcheck_challenge`, the message in `pair_terms`
and `line` in `bind_pair`; that correspondence is read, not proved.
The proximity of the combined stage-0 word is a separate obligation,
stated in the module documentation of the Rust.
-/
namespace PanZk.Zkvm.ForestRound
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.BinExtVole PanZk.Zkvm.LineFold

set_option autoImplicit false
variable {ι : Type}

/-- The pairing of a table with a weight over a list of coefficient indices. -/
def pair (p w : ι → E) : List ι → E
  | [] => 0
  | i :: is => p i * w i + pair p w is

/-- The claim after a round with message `(c0, c2)` at the coin `t`. -/
def sent (claim c0 c2 t : E) : E := c0 + t * ((claim + c2) + t * c2)

theorem pair_degree (p0 p1 w0 w1 : ι → E) (idx : List ι) :
    DegLe 2 (fun t => pair (line p0 p1 t) (line w0 w1 t) idx) := by
  induction idx with
  | nil => exact DegLe.const 2 0
  | cons i is ih =>
    have a : DegLe 1 (fun t => line p0 p1 t i) := DegLe.affine _ _
    have b : DegLe 1 (fun t => line w0 w1 t i) := DegLe.affine _ _
    exact (a.mul b).add ih

theorem sent_degree (claim c0 c2 : E) : DegLe 2 (sent claim c0 c2) := by
  have inner : DegLe 1 (fun t : E => (claim + c2) + t * c2) := DegLe.affine _ _
  have ht : DegLe 1 (fun t : E => t) := by
    simpa only [LawfulCommRing.mul_one, LawfulCommRing.zero_add] using
      (DegLe.affine (CommRingOps.zero : E) CommRingOps.one)
  exact (DegLe.const 2 c0).add (ht.mul inner)

/-- A round on a false claim: whatever message is sent, at most two
    coins of any duplicate-free list leave the next claim true. -/
theorem round_bound (idx : List ι) (p0 p1 w0 w1 : ι → E) (claim c0 c2 : E)
    (bad : pair p0 w0 idx + pair p1 w1 idx ≠ claim) (S : List E) (nd : S.Nodup) :
    (S.filter fun t => decide
      (sent claim c0 c2 t = pair (line p0 p1 t) (line w0 w1 t) idx)).length ≤ 2 := by
  apply agree (sent_degree claim c0 c2) (pair_degree p0 p1 w0 w1 idx) _ S nd
  by_cases h : c0 = pair p0 w0 idx
  · refine ⟨1, ?_⟩
    simp only [sent, line_one]
    intro e
    apply bad
    grind
  · refine ⟨0, ?_⟩
    simp only [sent, line_zero]
    grind

private theorem sent_add (a b c a' b' c' t : E) :
    sent (a + a') (b + b') (c + c') t = sent a b c t + sent a' b' c' t := by
  unfold sent
  grind

/-- The message of the tables themselves keeps a true claim true at
    every coin: `c0` pairs the first table with its weight and `c2`
    pairs the two sums. -/
theorem round_complete (idx : List ι) (p0 p1 w0 w1 : ι → E) (t : E) :
    sent (pair p0 w0 idx + pair p1 w1 idx) (pair p0 w0 idx)
      (pair (fun i => p0 i + p1 i) (fun i => w0 i + w1 i) idx) t
      = pair (line p0 p1 t) (line w0 w1 t) idx := by
  induction idx with
  | nil => simp only [pair, sent]; grind
  | cons i is ih =>
    simp only [pair]
    rw [← ih]
    have one : sent (p0 i * w0 i + p1 i * w1 i) (p0 i * w0 i)
        ((p0 i + p1 i) * (w0 i + w1 i)) t = line p0 p1 t i * line w0 w1 t i := by
      simp only [sent, line, lerp]
      grind
    rw [← one, ← sent_add]
    congr 1 <;> grind

#assert_std_axioms pair_degree sent_degree round_bound round_complete

end PanZk.Zkvm.ForestRound
