import PanZk.Zkvm.CycleSound
import Dsig.Crypto.HiddenAlgebra
import Dsig.Crypto.OpeningMask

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

    Who discharges `node` and `inv`: `sealed_view_hiding` below, for the
    hiding mode in which `Cycle::advance_sealed` proves the last node. -/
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

/-! ## The hiding mode of the last node

`Cycle::advance_sealed` (`dsig-sheetpan/src/transition/prefix/terminal.rs`) proves the last node
with `dsig_slab::zk::ZkSlabProver`: the table is committed with a bank of pads and with uniform
words, the key's coprocessors run in `dsig_slab::hidden`'s mode in key order (every `KeccakCo`
of the key, the `SelfShoutCo` lookup, then `UnifiedStepCo`), and the uniform opening answers the
linear queries they leave: the evaluation claims, and one word claim `W` on the bank, the bank
queries folded by one challenge (`dsig_slab::zk::fold_bank_queries`). At fixed verifier coins run
`j` shows `Dsig.Crypto.HiddenAlgebra.view` of its clear messages and product factors (what its
`prove_in` sends, `Coprocessor::hidden_shape` many) under its own pads, and the opening shows the
linear view `(Fib, S, LR)` of the committed table (`Dsig.Crypto.OpeningMask`), whose data part
holds the witness table and the bank and whose uniform words the prover draws. The claim values
the opening batches are functions of these views and of public data, so they are not modelled
apart.

The word claim is why the masking statement is `OpeningMask.MaskedKer` and not
`OpeningMask.Masked`. The first stage's sum-check ties `LR`, `S` and `W` by one relation, so no
change of the uniform words hides a change of the data that moves `W`
(`OpeningMask.not_masked_of_wordClaim`): `Masked` does not hold for this opening once a bank query
is folded. What holds is that two witnesses of one statement give tables with the same `W`: the
folded value is the verifier's, computed from the runs' padded messages, so it is a function `wv`
of the runs' views. -/

section Hiding

open Dsig.Crypto

variable {F : Type} [Lean.Grind.CommRing F] {Idx KF KS KL KW : Type}

/-- The committed table: the uniform words `u` where `unif` holds, the data `d` elsewhere. -/
def assemble (unif : Idx → Bool) (d u : Idx → F) : Idx → F := fun i => if unif i then u i else d i

/-- What the last node shows at fixed coins: each run's padded view and the opening's view. -/
structure NodeView (F : Type) (n : Nat) (KF KS KL : Type) where
  runs : Fin n → HiddenAlgebra.View F
  fib : KF → F
  stage : KS → F
  early : KL → F

/-- The last node's view: run `j` under the product challenge `e j` and its pads `p j`, and the
opening's view of the table with data `d` and uniform words `u`. -/
def nodeView {n : Nat} (e : Fin n → F) (unif : Idx → Bool) (Fib : (Idx → F) → KF → F)
    (S : (Idx → F) → KS → F) (LR : (Idx → F) → KL → F) (clear : Fin n → HiddenAlgebra.Clear F)
    (p : Fin n → HiddenAlgebra.Pads F) (d u : Idx → F) : NodeView F n KF KS KL :=
  ⟨fun j => HiddenAlgebra.view (e j) (clear j) (p j), Fib (assemble unif d u),
    S (assemble unif d u), LR (assemble unif d u)⟩

variable {unif : Idx → Bool} {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
  {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}

/-- The re-keying from a run with clear values `c` and data `d` (a function of the pads, since the
bank is in the table) to one with `c'` and `d'`: each run's pads by `HiddenAlgebra.shift`, the
uniform words by `OpeningMask.shiftKer`. -/
noncomputable def rekey {n : Nat} (e : Fin n → F) (hm : OpeningMask.MaskedKer unif Fib S LR W)
    (c c' : Fin n → HiddenAlgebra.Clear F) (d d' : (Fin n → HiddenAlgebra.Pads F) → Idx → F)
    (r : (Fin n → HiddenAlgebra.Pads F) × (Idx → F)) : (Fin n → HiddenAlgebra.Pads F) × (Idx → F) :=
  (fun j => HiddenAlgebra.shift (e j) (c j) (c' j) (r.1 j),
   fun i => if unif i then
     OpeningMask.shiftKer hm (assemble unif (d r.1) r.2)
       (assemble unif (d' (fun j => HiddenAlgebra.shift (e j) (c j) (c' j) (r.1 j))) r.2) i
   else r.2 i)

/-- The re-keyed table is the opening's shift of the original one. -/
theorem assemble_rekey {n : Nat} (e : Fin n → F) (hm : OpeningMask.MaskedKer unif Fib S LR W)
    (c c' : Fin n → HiddenAlgebra.Clear F) (d d' : (Fin n → HiddenAlgebra.Pads F) → Idx → F)
    (r : (Fin n → HiddenAlgebra.Pads F) × (Idx → F)) :
    assemble unif (d' (rekey e hm c c' d d' r).1) (rekey e hm c c' d d' r).2 =
      OpeningMask.shiftKer hm (assemble unif (d r.1) r.2)
        (assemble unif (d' (rekey e hm c c' d d' r).1) r.2) := by
  funext i
  cases hi : unif i
  · rw [OpeningMask.shiftKer_data hm _ _ i hi]
    simp only [assemble, rekey, hi, Bool.false_eq_true, ↓reduceIte]
  · simp only [assemble, rekey, hi, ↓reduceIte]

/-- **Simulator, part 1.** The view of one run is the view of the other under the re-keyed
randomness, when the word claim's value on each side is the same function `wv` of the runs'
views (`hd`, `hd'`). -/
theorem nodeView_rekey {n : Nat} (h2 : (2 : F) = 0) (hFib : OpeningMask.Additive Fib)
    (hS : OpeningMask.Additive S) (hLR : OpeningMask.Additive LR) (hW : OpeningMask.Additive W)
    (hWu : OpeningMask.VanishesOn unif W) (e : Fin n → F)
    (hm : OpeningMask.MaskedKer unif Fib S LR W)
    (c c' : Fin n → HiddenAlgebra.Clear F) (d d' : (Fin n → HiddenAlgebra.Pads F) → Idx → F)
    (wv : (Fin n → HiddenAlgebra.View F) → KW → F)
    (hd : ∀ p u, W (assemble unif (d p) u) = wv (fun j => HiddenAlgebra.view (e j) (c j) (p j)))
    (hd' : ∀ p u, W (assemble unif (d' p) u) = wv (fun j => HiddenAlgebra.view (e j) (c' j) (p j)))
    (r : (Fin n → HiddenAlgebra.Pads F) × (Idx → F)) :
    nodeView e unif Fib S LR c r.1 (d r.1) r.2 =
      nodeView e unif Fib S LR c' (rekey e hm c c' d d' r).1 (d' (rekey e hm c c' d d' r).1)
        (rekey e hm c c' d d' r).2 := by
  have hruns : (fun j => HiddenAlgebra.view (e j) (c j) (r.1 j)) =
      (fun j => HiddenAlgebra.view (e j) (c' j) ((rekey e hm c c' d d' r).1 j)) := by
    funext j
    exact HiddenAlgebra.view_shift h2 (e j) (c j) (c' j) (r.1 j)
  have hWt : W (assemble unif (d r.1) r.2) =
      W (assemble unif (d' (rekey e hm c c' d d' r).1) r.2) := by
    rw [hd, hd', hruns]
  obtain ⟨hF, hSt, hL, -⟩ := OpeningMask.shiftKer_view h2 hFib hS hLR hW hWu hm
    (assemble unif (d r.1) r.2) (assemble unif (d' (rekey e hm c c' d d' r).1) r.2) hWt
  simp only [nodeView]
  rw [assemble_rekey e hm c c' d d' r, hF, hSt, hL, hruns]

/-- **Simulator, part 2.** Re-keying back is the identity, so the re-keying is a bijection of the
randomness (pads and uniform words) and preserves the uniform distribution. -/
theorem rekey_rekey {n : Nat} (h2 : (2 : F) = 0) (e : Fin n → F)
    (hm : OpeningMask.MaskedKer unif Fib S LR W)
    (c c' : Fin n → HiddenAlgebra.Clear F) (d d' : (Fin n → HiddenAlgebra.Pads F) → Idx → F)
    (r : (Fin n → HiddenAlgebra.Pads F) × (Idx → F)) :
    rekey e hm c' c d' d (rekey e hm c c' d d' r) = r := by
  have hp : (fun j => HiddenAlgebra.shift (e j) (c' j) (c j) ((rekey e hm c c' d d' r).1 j)) = r.1 := by
    funext j
    exact HiddenAlgebra.shift_shift h2 (e j) (c j) (c' j) (r.1 j)
  obtain ⟨p, u⟩ := r
  refine Prod.ext hp ?_
  funext i
  cases hi : unif i
  · simp only [rekey, hi, Bool.false_eq_true, ↓reduceIte]
  · have hback := assemble_rekey e hm c c' d d' (p, u)
    generalize rekey e hm c c' d d' (p, u) = R at hp hback ⊢
    dsimp only at hp hback ⊢
    have hdata : ∀ k, unif k = false →
        assemble unif (d (fun j => HiddenAlgebra.shift (e j) (c' j) (c j) (R.1 j))) R.2 k =
          assemble unif (d p) u k := by
      intro k hk
      simp only [assemble, hk, Bool.false_eq_true, ↓reduceIte, hp]
    show (if unif i = true then
        OpeningMask.shiftKer hm (assemble unif (d' R.1) R.2)
          (assemble unif (d (fun j => HiddenAlgebra.shift (e j) (c' j) (c j) (R.1 j))) R.2) i
      else R.2 i) = u i
    simp only [hi, ↓reduceIte]
    rw [hback, OpeningMask.shiftKer_congr hm _ _ (assemble unif (d p) u) hdata,
      OpeningMask.shiftKer_shiftKer h2 hm]
    simp only [assemble, hi, ↓reduceIte]

/-- **`node` and `inv` of `sealed_view` for the hiding mode.** A sealed receipt of a history
whose carry passes the receiver's check is the receipt of a reference witness `w₀` of the same
statement with the simulated carry `sim m s`, under the re-keyed randomness, and back. So for
uniform pads and uniform words what the holder sees is a function of the statement, the shape
and draws, and uniform randomness: the history's witness (its states, words and quotients) is
not in it.

Who discharges each hypothesis:
* `h2`: the field of the slab, `GF(2^64)^5`, has characteristic 2.
* `hFib`, `hS`, `hLR`, `hW`: the opening's three maps and the word claim are linear in the table
  (`OpeningMask`'s model of the uniform opening of `dsig_slab::zk`).
* `hWu`: the word claim reads no uniform word; `UniformPlan::open` refuses one that does
  (`pcs_uniform.rs`, `open_inner`).
* `hm`: `OpeningMask.maskedKer_of_three` from H1, H2 and the `ker W` form of H3 for the shipped
  uniform plan. H1 is the pads' interpolation on the coset (`OpeningPads.block_pads_reach`). H2
  is `OpeningMask.rowsReach_of_reaches_le` from the pencil's reach at the least bound, the first
  rank `UniformPlan::family` checks; H3 is the second rank `UniformPlan::general_position` checks.
  The prover checks both before it returns an opening and redraws its uniform words otherwise
  (`ZkSlabError::GeneralPosition`); the check reads public values and coins only.
* `wv`, `hbank`: each bank query's value is the verifier's, computed from the run's padded
  messages and public values (`SparseQuery::value`), and the honest bank satisfies every query,
  so the folded word claim's value on a table of witness `w` is a function of the runs' views.
* `clear`, `data`: what the coprocessors of the key send at fixed coins and the table with its
  bank. The Rust gates `keccak::hidden_tests` and `unified::tests::plain_mode_matches_the_transparent_prover`
  pin each hiding run's messages to the transparent prover's, and `Coprocessor::hidden_shape`
  counts them.
* `h`, `ok`: the history's line folds and the receiver's terminal check (`Cycle::verify_sealed`).
-/
theorem sealed_view_hiding {σ ω : Type} {n : Nat} (h2 : (2 : F) = 0) (m : Maps ι) {s : Shape ι}
    {c : Carry ι} (hFib : OpeningMask.Additive Fib) (hS : OpeningMask.Additive S)
    (hLR : OpeningMask.Additive LR) (hW : OpeningMask.Additive W)
    (hWu : OpeningMask.VanishesOn unif W) (e : Fin n → F)
    (hm : OpeningMask.MaskedKer unif Fib S LR W)
    (clear : σ → Carry ι → ω → Fin n → HiddenAlgebra.Clear F)
    (data : σ → Carry ι → ω → (Fin n → HiddenAlgebra.Pads F) → Idx → F)
    (wv : σ → Carry ι → (Fin n → HiddenAlgebra.View F) → KW → F)
    (hbank : ∀ st c w p u, W (assemble unif (data st c w p) u) =
      wv st c (fun j => HiddenAlgebra.view (e j) (clear st c w j) (p j)))
    (st : σ) (w w₀ : ω) (h : Folds s c) (ok : c.Holds m) :
    let prove := fun (st : σ) (c : Carry ι) (w : ω) (r : (Fin n → HiddenAlgebra.Pads F) × (Idx → F)) =>
      nodeView e unif Fib S LR (clear st c w) r.1 (data st c w r.1) r.2
    let shift := rekey e hm (clear st c w) (clear st c w₀) (data st c w) (data st c w₀)
    let back := rekey e hm (clear st c w₀) (clear st c w) (data st c w₀) (data st c w)
    (∀ r, (⟨st, c, prove st c w r⟩ : View σ (NodeView F n KF KS KL) ι) =
      ⟨st, sim m s, prove st (sim m s) w₀ (shift r)⟩) ∧
    (∀ r, (⟨st, sim m s, prove st (sim m s) w₀ r⟩ : View σ (NodeView F n KF KS KL) ι) =
      ⟨st, c, prove st c w (back r)⟩) := by
  intro prove shift back
  have e' := carry_eq_sim m h ok
  subst e'
  exact sealed_view m (fun st c w r => prove st c w r) (fun st c r => prove st c w₀ r)
    (fun _ => shift) (fun _ => back) st w h ok
    (fun r => nodeView_rekey h2 hFib hS hLR hW hWu e hm _ _ _ _ (wv st (sim m s))
      (hbank st (sim m s) w) (hbank st (sim m s) w₀) r)
    (fun r => ⟨rekey_rekey h2 e hm _ _ _ _ r, rekey_rekey h2 e hm _ _ _ _ r⟩)

end Hiding

#assert_std_axioms assemble_rekey nodeView_rekey rekey_rekey sealed_view_hiding

end PanZk.Zkvm.CycleSeal
