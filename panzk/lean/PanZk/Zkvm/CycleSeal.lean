import PanZk.Zkvm.CycleSound

/-! # `PanZk.Zkvm.CycleSeal`: what a sealed cycle receipt shows

A cycle receipt is a public statement (count, state, published words,
digest), the carried line claim, and one Slab proof under a registered
key. A *sealed* receipt is the same object with that last proof produced in
a hiding mode. Its acceptance is the acceptance `CycleSound.Decision`
already describes, so `CycleSound.reaches` applies to it unchanged, with the
knowledge-soundness field of `Residual` discharged for the hiding prover
instead of the transparent one.

What this file settles is the carry, which stays in the clear. The fresh
point of a verification consists of Fiat-Shamir coordinates of the child's
transcript and the selector bits of the child's kind (`Query::new` in
`dsig-sheetpan/src/transition/prefix/query.rs` reads no proof message), and
the two folding challenges come from the same transcript. `carry_eq_sim`
shows that the carry of any receipt that passes the receiver's terminal
check is the graph of the registered polynomial over a point that is an
affine function of those draws alone: no state, witness word, proposed
answer or quotient coefficient enters it. `sealed_view` composes this with a
simulator for the last proof.

The draws themselves are hash outputs. They are independent of the history
for a receiver who cannot evaluate the transcript, which needs each node's
commitment to contain words the receiver does not know. `Cycle::issue`
writes such words from the prover's seed into table words no row reads.
-/

namespace PanZk.Zkvm.CycleSeal
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.LineFold PanZk.Zkvm.CycleSound

set_option autoImplicit false
variable {ι : Type}

/-- What one in-circuit verification of a child takes from that child's
    transcript: the fresh point, the mixing challenge `b` and the folding
    challenge `t`. -/
structure Draw (ι : Type) where
  x : ι → E
  mix : E
  t : E

/-- The shape of a history with the draws of every verification in it. A
    Join verifies two children and then folds the two results at `t`. -/
inductive Shape (ι : Type) where
  | leaf
  | step (child : Shape ι) (d : Draw ι)
  | join (left right : Shape ι) (dl dr : Draw ι) (t : E)

/-- The point and mixing coordinate of the carry: affine in the draws. -/
def Shape.point : Shape ι → (ι → E) × E
  | .leaf => (fun _ => 0, 0)
  | .step c d => (line c.point.1 d.x d.t, lerp c.point.2 d.mix d.t)
  | .join l r dl dr t =>
    (line (line l.point.1 dl.x dl.t) (line r.point.1 dr.x dr.t) t,
     lerp (lerp l.point.2 dl.mix dl.t) (lerp r.point.2 dr.mix dr.t) t)

/-- The carry computed from the registered maps, the shape and the draws. -/
def sim (m : Maps ι) (s : Shape ι) : Carry ι :=
  ⟨s.point.1, s.point.2, m.weight s.point.1 + s.point.2 * m.correction s.point.1⟩

/-- The carries a history of a given shape can publish through the line
    gate. Proposed answers and quotients are unconstrained here: the gate
    equations fix only how points and mixing coordinates combine
    (`LineFold.Rows.correct`), and a leaf publishes the neutral carry. -/
inductive Folds : Shape ι → Carry ι → Prop
  | leaf : Folds .leaf neutral
  | step {s : Shape ι} {a fresh out : Carry ι} {d : Draw ι} {q : UniPoly E} :
      Folds s a → fresh.x = d.x → fresh.mix = d.mix →
      out = merge a fresh q d.t → Folds (.step s d) out
  | join {l r : Shape ι} {aL aR fL fR out : Carry ι} {dl dr : Draw ι} {t : E}
      {qL qR q : UniPoly E} :
      Folds l aL → Folds r aR →
      fL.x = dl.x → fL.mix = dl.mix → fR.x = dr.x → fR.mix = dr.mix →
      out = merge (merge aL fL qL dl.t) (merge aR fR qR dr.t) q t →
      Folds (.join l r dl dr t) out

/-- The point of a published carry depends on the shape and draws only. -/
theorem Folds.point {s : Shape ι} {c : Carry ι} (h : Folds s c) :
    c.x = s.point.1 ∧ c.mix = s.point.2 := by
  induction h with
  | leaf => exact ⟨rfl, rfl⟩
  | step _ hx hm ho ih =>
    subst ho
    simp only [merge, Shape.point, ih.1, ih.2, hx, hm, and_self]
  | join _ _ hlx hlm hrx hrm ho ihl ihr =>
    subst ho
    simp only [merge, Shape.point, ihl.1, ihl.2, ihr.1, ihr.2, hlx, hlm, hrx, hrm, and_self]

/-- A carry that passes the receiver's terminal check is `sim` of its shape:
    the receiver could have computed every one of its fields from the
    registered maps and the draws. -/
theorem carry_eq_sim (m : Maps ι) {s : Shape ι} {c : Carry ι}
    (h : Folds s c) (ok : c.Holds m) : c = sim m s := by
  obtain ⟨hx, hm⟩ := h.point
  obtain ⟨x, mix, val⟩ := c
  simp only at hx hm
  subst hx hm
  simp only [Claim.Holds] at ok
  simp only [sim, ok]

/-- Two histories with the same shape and draws publish the same carry,
    whatever their states, witnesses and published words. -/
theorem carry_indep (m : Maps ι) {s : Shape ι} {c c' : Carry ι}
    (h : Folds s c) (h' : Folds s c') (ok : c.Holds m) (ok' : c'.Holds m) : c = c' :=
  (carry_eq_sim m h ok).trans (carry_eq_sim m h' ok').symm

/-- What the holder of a sealed receipt has: the public statement, the
    carry, and the last node's proof. -/
structure View (σ π : Type) (ι : Type) where
  statement : σ
  carry : Carry ι
  proof : π

/-- The sealed receipt of a history is simulated from its statement, shape
    and draws once the last node's proof is.

    `prove st c w r` is the last node's proof of statement `st` and carry
    `c` from witness `w` with prover randomness `r`. The hypothesis `node`
    says that a simulator `S` produces the same proof without the witness
    after re-keying the randomness by `shift w`, which `back w` inverts, so
    uniform `r` gives the same distribution on both sides.

    Who discharges `node`: the hiding-mode run of the node's key. For
    dsig-slab's hiding mode the re-keying is the pad shift of
    `Dsig.Crypto.HiddenAlgebra.view_shift` on every padded message and
    product, together with the uniform-row opening for the linear queries.
    No cycle key runs in that mode today, because `UnifiedStepCo` and the
    Keccak GKR coprocessor implement only the transparent traits. -/
theorem sealed_view {σ π ω ρ : Type} (m : Maps ι) {s : Shape ι} {c : Carry ι}
    (prove : σ → Carry ι → ω → ρ → π) (S : σ → Carry ι → ρ → π)
    (shift back : ω → ρ → ρ) (st : σ) (w : ω)
    (h : Folds s c) (ok : c.Holds m)
    (node : ∀ r, prove st c w r = S st c (shift w r))
    (inv : ∀ r, back w (shift w r) = r ∧ shift w (back w r) = r) :
    (∀ r, (⟨st, c, prove st c w r⟩ : View σ π ι) = ⟨st, sim m s, S st (sim m s) (shift w r)⟩) ∧
    (∀ r, (⟨st, sim m s, S st (sim m s) r⟩ : View σ π ι) = ⟨st, c, prove st c w (back w r)⟩) := by
  have e := carry_eq_sim m h ok
  subst e
  exact ⟨fun r => by rw [node r], fun r => by rw [node (back w r), (inv r).2]⟩

#assert_std_axioms Folds.point carry_eq_sim carry_indep sealed_view

end PanZk.Zkvm.CycleSeal
