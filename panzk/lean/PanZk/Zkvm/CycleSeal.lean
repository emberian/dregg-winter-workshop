import PanZk.Zkvm.CycleSound
import Dsig.Crypto.HiddenAlgebra
import Dsig.Crypto.OpeningMask
import Dsig.Prelude.CountingGame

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
of the key, the `PointerLinkCo` lookup, then `UnifiedStepCo`), and the uniform opening answers the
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
* `hm`: `Dsig.Crypto.OpeningShipped.gf64_shipped_maskedKer`, for the code's opened fibers on the
  shipped `GF(2^64)` coset and the step-`f0` domain `Subspaces::on_coset` reaches. H1 there is
  proved (`CosetPads.code_step_pads_reach`), and so are the factor theorem and the stage's form
  behind H2 (`OpeningShipped.stage_rowsReach`). What it takes is the two checks the prover makes
  before it returns an opening: the pivot count of `FlatMatrix::eliminate` on the uniform rows'
  pencil (`UniformPlan::family`), from which `RowRank.reaches_of_rank` proves the pencil's reach,
  and the `ker W` form of H3 (`UniformPlan::general_position`). A failed check redraws the uniform
  words (`ZkSlabError::GeneralPosition`); the checks read public values and coins only.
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

/-! ## A hiding child continued by another party

Today only the last node is sealed: a receipt that is advanced is transparent, so a party who
continues someone else's cycle (a Step over their receipt, or a Join over it) reads that child's
witness from its proof. The design that closes this: the child is proved in the hiding mode, and
the parent's in-circuit verifier is the hiding verifier.

What the Step verifies of a hiding child. The same decision `CycleSound` describes (the child's
key by its kind word, its statement, the carry folded through the line gate) with the child's
proof checked as `ZkSlabVerifier` checks it: the coprocessors' padded messages replayed in key
order, each product's two equations (`HiddenAlgebra.productCheck`), the bank queries folded into
one word claim, and the uniform opening of the coset `BinPcs` commitment with that word claim
(`UniformPlan::verify_bound`). The carry is derived from the child's transcript draws as before:
the transcript absorbs the padded messages, and `carry_eq_sim` holds of any history whatever the
child's proof mode. A hiding child exposes nothing else to its parent.

What the parent's prover sees, and what a receiver of the parent sees. The parent's prover holds
the child's whole receipt (statement, carry, proof), its own witness and randomness, and
whatever it later produces (its own proof, transparent or sealed, and every receipt above it) is a
function of those. `continued_view_hiding` and `joined_view_hiding` state that every such function
of a hiding child's receipt is the same function of the simulated receipt under the bijection of
the child's randomness that `sealed_view` gives: the child's witness enters nothing the parent's
prover or any later holder sees. The child's statement does, by design: a party continuing a
cycle starts from the state the child published (with the salted commitment, from the state and
salt the child's prover hands over).

Who discharges `node` and `inv` for a child: `sealed_view_hiding`, for a child proved in the
hiding mode of the last node. That the Step's in-circuit verifier accepts such a child is the
change to the verifier the decision above describes; it is not built yet. -/

/-- **A hiding child continued by another party.** `cont` is anything the parent's party computes
from the child's receipt and its own inputs `b`: its in-circuit verification of the child, its own
proof, and every later receipt. Its value on the real receipt of witness `w` under randomness `r`
is its value on the simulated receipt under `shift w r`, and back.

Who discharges each hypothesis: `node`, `inv` by `sealed_view_hiding` when the child is proved in
the hiding mode; `h`, `ok` by the child's line folds and the terminal check of the carry. -/
theorem continued_view_hiding {σ π ω ρ β γ : Type} (m : Maps ι) {s : Shape ι} {c : Carry ι}
    (prove : σ → Carry ι → ω → ρ → π) (S : σ → Carry ι → ρ → π)
    (shift back : ω → ρ → ρ) (st : σ) (w : ω)
    (h : Folds s c) (ok : c.Holds m)
    (node : ∀ r, prove st c w r = S st c (shift w r))
    (inv : ∀ r, back w (shift w r) = r ∧ shift w (back w r) = r)
    (cont : View σ π ι → β → γ) :
    (∀ r b, cont ⟨st, c, prove st c w r⟩ b = cont ⟨st, sim m s, S st (sim m s) (shift w r)⟩ b) ∧
    (∀ r b, cont ⟨st, sim m s, S st (sim m s) r⟩ b = cont ⟨st, c, prove st c w (back w r)⟩ b) := by
  obtain ⟨h1, h2⟩ := sealed_view m prove S shift back st w h ok node inv
  exact ⟨fun r b => by rw [h1 r], fun r b => by rw [h2 r]⟩

/-- **A Join over two hiding children of two parties.** The joining party's output on the two real
receipts is its output on the two simulated receipts, each under its own child's re-keyed
randomness: neither child's witness enters it. Hypotheses as in `continued_view_hiding`, once per
child. -/
theorem joined_view_hiding {σ π ω ρ β γ : Type} (m : Maps ι) {sL sR : Shape ι} {cL cR : Carry ι}
    (prove : σ → Carry ι → ω → ρ → π) (S : σ → Carry ι → ρ → π)
    (shift back : ω → ρ → ρ) (stL stR : σ) (wL wR : ω)
    (hL : Folds sL cL) (okL : cL.Holds m) (hR : Folds sR cR) (okR : cR.Holds m)
    (nodeL : ∀ r, prove stL cL wL r = S stL cL (shift wL r))
    (nodeR : ∀ r, prove stR cR wR r = S stR cR (shift wR r))
    (invL : ∀ r, back wL (shift wL r) = r ∧ shift wL (back wL r) = r)
    (invR : ∀ r, back wR (shift wR r) = r ∧ shift wR (back wR r) = r)
    (cont : View σ π ι → View σ π ι → β → γ) :
    ∀ rL rR b, cont ⟨stL, cL, prove stL cL wL rL⟩ ⟨stR, cR, prove stR cR wR rR⟩ b =
      cont ⟨stL, sim m sL, S stL (sim m sL) (shift wL rL)⟩
        ⟨stR, sim m sR, S stR (sim m sR) (shift wR rR)⟩ b := by
  intro rL rR b
  rw [(sealed_view m prove S shift back stL wL hL okL nodeL invL).1 rL,
    (sealed_view m prove S shift back stR wR hR okR nodeR invR).1 rR]

#assert_std_axioms continued_view_hiding joined_view_hiding

/-! ## The salted commitment of the history

A sealed receipt that published its state words and digest in the clear would show them to every
holder. The digest, `chain(digest, public ‖ state)` at every step, is a function of the whole
history, so a holder who knows all of a history but one value can test guesses of that value
against it, and the state words are that value outright. The sealed statement replaces those
words by one commitment `c = H(x, s)`: `x` the words the history determines (state and digest),
`s` a salt of uniform words the prover draws, `H` the circuit's hash. A holder who is given `x`
and `s` checks `c`; a holder who is not learns about `x` at most what `q` evaluations of `H` find.

The treatment is the random oracle: `H` is a uniform function, and a holder is a program that
makes adaptive evaluations of it (`Recv`). Reprogramming `H` at the one point `(x, s)` is a
bijection of the coins (`reprogram_reprogram`) that turns "oracle `H'`, commitment `H' (x, s)`"
into "oracle `update H (x, s) r`, commitment `r`" (`reprogram_at`). Unless the program asks for
`(x, s)` it runs the same with oracle `H` (`Recv.run_congr`), and there neither `x` nor `s`
enters. For each `H` and `r` it asks for at most `q` salts (`count_asked_le`), so over `N` salts
the counts of two histories differ by at most `2 q` (`salted_commit_hides`): a gap of `2 q / N`.
With the four salt words of the circuit, `N = 2^256`.

What the holder's program is given besides `c`: the rest of the sealed receipt, which
`sealed_view_hiding` simulates from the statement (now `c` and the published words) and uniform
randomness under a bijection of the prover's randomness. So `R` below is any function of `c`, the
published words, that randomness and oracle answers.

What `x` is. Besides the state words and the digest, a receipt over an anchor names the anchor
graph's states (`Accepted.outputs` in `dsig-sheetpan/src/transition/prefix/cycle.rs`, the last its
tip, the state the cycle started from). They are history as much as the state words are: the
start of it. A sealed statement that published them would separate two histories from different
tips with no evaluation of `H` at all, so the commitment covers them: `x` is `Committed` (outputs,
state, digest), the Seal key publishes none of the three, and `committed_hides` is
`salted_commit_hides` at that `x`. What stays published is the count, the keys' identities, the
carry and the latest step's public words, which the application publishes by design. -/

section Commit

open Dsig.Prelude.CountingGame (qsum qsum_congr qsum_const qsum_add qsum_le_qsum qsum_le_mul
  natAbsDiff natAbsDiff_self natAbsDiff_comm natAbsDiff_triangle natAbsDiff_qsum_le
  natAbsDiff_indicator_le)

/-- A holder's program: ask the oracle at a point and continue on the answer, or decide. -/
inductive Recv (M O : Type) where
  | ret : Bool → Recv M O
  | ask : M → (O → Recv M O) → Recv M O

/-- The decision of a program with oracle `H`. -/
def Recv.run {M O : Type} : Recv M O → (M → O) → Bool
  | .ret b, _ => b
  | .ask m k, H => (k (H m)).run H

/-- The points a program asks for with oracle `H`, in order. -/
def Recv.asked {M O : Type} : Recv M O → (M → O) → List M
  | .ret _, _ => []
  | .ask m k, H => m :: (k (H m)).asked H

/-- A program's decision depends on the oracle at the points it asks for only. -/
theorem Recv.run_congr {M O : Type} : ∀ (R : Recv M O) (H H' : M → O),
    (∀ m ∈ R.asked H, H' m = H m) → R.run H' = R.run H
  | .ret _, _, _, _ => rfl
  | .ask m k, H, H', h => by
    have hm : H' m = H m := h m (List.mem_cons_self ..)
    simp only [Recv.run, hm]
    exact Recv.run_congr (k (H m)) H H' (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))

/-- `H` with the value `v` at `m`. -/
def update {M O : Type} [DecidableEq M] (H : M → O) (m : M) (v : O) : M → O :=
  fun m' => if m' = m then v else H m'

/-- Reprogramming at `m`: the oracle takes the second coin there, and the second coin the old
value. -/
def reprogram {M O : Type} [DecidableEq M] (m : M) (p : (M → O) × O) : (M → O) × O :=
  (update p.1 m p.2, p.1 m)

/-- Reprogramming is its own inverse, so a bijection of the coins: uniform `(H, r)` gives uniform
`reprogram m (H, r)`. -/
theorem reprogram_reprogram {M O : Type} [DecidableEq M] (m : M) (p : (M → O) × O) :
    reprogram m (reprogram m p) = p := by
  obtain ⟨H, v⟩ := p
  refine Prod.ext ?_ ?_
  · funext m'
    show (if m' = m then H m else (if m' = m then v else H m')) = H m'
    by_cases h : m' = m
    · subst h; simp
    · simp [h]
  · show (if m = m then v else H m) = v
    simp

/-- The reprogrammed oracle's value at `m` is the second coin: "oracle `H'`, commitment `H' m`"
over the reprogrammed coins is "oracle `update H m r`, commitment `r`" over the coins. -/
theorem reprogram_at {M O : Type} [DecidableEq M] (m : M) (p : (M → O) × O) :
    (reprogram m p).1 m = p.2 := by
  simp only [reprogram, update, ↓reduceIte]

/-- At most one index below `n` has the value `k`. -/
theorem qsum_val_eq_le_one (k : Nat) : ∀ n : Nat, qsum n (fun i => if i.val = k then 1 else 0) ≤ 1
  | 0 => Nat.zero_le 1
  | n + 1 => by
    have ih := qsum_val_eq_le_one k n
    show qsum n (fun i => if i.castSucc.val = k then 1 else 0) + (if (Fin.last n).val = k then 1 else 0) ≤ 1
    by_cases hk : n = k
    · have h0 : qsum n (fun i : Fin n => if i.castSucc.val = k then 1 else 0) = 0 := by
        rw [qsum_congr (g := fun _ => 0) (fun i => by
          have hi : i.castSucc.val ≠ k := by simp only [Fin.val_castSucc]; have := i.isLt; omega
          simp only [hi, ↓reduceIte])]
        simp only [qsum_const, Nat.mul_zero]
      rw [h0]; split <;> omega
    · have hl : ¬ (Fin.last n).val = k := by simp only [Fin.val_last]; exact hk
      simp only [hl, ↓reduceIte, Nat.add_zero]
      exact ih

/-- At most `L.length` salts `s` put `(x, s)` in `L`. -/
theorem count_asked_le {X : Type} [DecidableEq X] {N : Nat} (x : X) :
    ∀ L : List (X × Fin N), qsum N (fun s => if (x, s) ∈ L then 1 else 0) ≤ L.length
  | [] => by
    rw [qsum_congr (g := fun _ => 0) (fun s => by simp)]
    simp only [qsum_const, Nat.mul_zero]
    exact Nat.zero_le _
  | a :: L => by
    have ih := count_asked_le x L
    have h1 : qsum N (fun s => if (x, s) = a then 1 else 0) ≤ 1 := by
      refine Nat.le_trans (qsum_le_qsum (g := fun s => if s.val = a.2.val then 1 else 0) ?_)
        (qsum_val_eq_le_one a.2.val N)
      intro s
      by_cases h : (x, s) = a
      · subst h; simp
      · simp only [h, ↓reduceIte]; exact Nat.zero_le _
    have hle : qsum N (fun s => if (x, s) ∈ a :: L then 1 else 0) ≤
        qsum N (fun s => (if (x, s) = a then 1 else 0) + (if (x, s) ∈ L then 1 else 0)) := by
      apply qsum_le_qsum
      intro s
      by_cases h : (x, s) = a
      · simp [h]
      · by_cases h' : (x, s) ∈ L
        · simp [h, h']
        · simp [h, h']
    rw [qsum_add] at hle
    simp only [List.length_cons]
    omega

/-- **One history against none.** For one oracle `H` and one commitment `r`, a program `R` that
asks for at most `q` points decides the same on the real experiment at salt `s` (oracle
`update H (x, s) r`) and on the experiment that does not involve `x` (oracle `H`) for all but at
most `q` of the `N` salts. -/
theorem salted_commit_one {X O : Type} [DecidableEq X] {N : Nat} (x : X) (q : Nat)
    (R : Recv (X × Fin N) O) (H : X × Fin N → O) (r : O) (hR : (R.asked H).length ≤ q) :
    natAbsDiff (qsum N fun s => if R.run (update H (x, s) r) then 1 else 0)
      (qsum N fun _ => if R.run H then 1 else 0) ≤ q := by
  refine Nat.le_trans (natAbsDiff_qsum_le _ _)
    (Nat.le_trans ?_ (Nat.le_trans (count_asked_le x (R.asked H)) hR))
  apply qsum_le_qsum
  intro s
  by_cases hs : (x, s) ∈ R.asked H
  · simp only [hs, ↓reduceIte]
    exact natAbsDiff_indicator_le _ _
  · have hrun : R.run (update H (x, s) r) = R.run H := R.run_congr H _ (fun m hm => by
      have hne : m ≠ (x, s) := fun h => hs (h ▸ hm)
      simp only [update, hne, ↓reduceIte])
    simp only [hrun, natAbsDiff_self, hs, ↓reduceIte, Nat.le_refl]

/-- **The commitment hides the history.** For one oracle `H` and one commitment `r`, a program
that asks for at most `q` points decides differently on the sealed receipts of two histories
`x₀`, `x₁` for at most `2 q` of the `N` salts.

`R` is the holder's program given the commitment `r` and the rest of the receipt; nothing else is
assumed of it. That the real experiment over uniform `(H', s)` is this one over uniform `(H, r)`
is `reprogram_reprogram` and `reprogram_at`. -/
theorem salted_commit_hides {X O : Type} [DecidableEq X] {N : Nat} (x₀ x₁ : X) (q : Nat)
    (R : Recv (X × Fin N) O) (H : X × Fin N → O) (r : O) (hR : (R.asked H).length ≤ q) :
    natAbsDiff (qsum N fun s => if R.run (update H (x₀, s) r) then 1 else 0)
      (qsum N fun s => if R.run (update H (x₁, s) r) then 1 else 0) ≤ 2 * q := by
  have h0 := salted_commit_one x₀ q R H r hR
  have h1 := salted_commit_one x₁ q R H r hR
  rw [natAbsDiff_comm] at h1
  have ht := natAbsDiff_triangle (qsum N fun s => if R.run (update H (x₀, s) r) then 1 else 0)
    (qsum N fun _ => if R.run H then 1 else 0)
    (qsum N fun s => if R.run (update H (x₁, s) r) then 1 else 0)
  omega

/-- **Averaged over the coins.** For any `n` draws of the oracle and the commitment, and a holder
whose program may depend on the commitment, the total counts of two histories differ by at most
`n * 2 q`: with every `(H, r)` drawn once, a distinguishing gap of at most `2 q / N`. -/
theorem salted_commit_hides_avg {X O : Type} [DecidableEq X] {N n : Nat} (x₀ x₁ : X) (q : Nat)
    (R : O → Recv (X × Fin N) O) (hR : ∀ r H, ((R r).asked H).length ≤ q)
    (coin : Fin n → (X × Fin N → O) × O) :
    natAbsDiff
      (qsum n fun i => qsum N fun s =>
        if (R (coin i).2).run (update (coin i).1 (x₀, s) (coin i).2) then 1 else 0)
      (qsum n fun i => qsum N fun s =>
        if (R (coin i).2).run (update (coin i).1 (x₁, s) (coin i).2) then 1 else 0) ≤ n * (2 * q) :=
  Nat.le_trans (natAbsDiff_qsum_le _ _)
    (qsum_le_mul (fun i => salted_commit_hides x₀ x₁ q (R (coin i).2) (coin i).1 (coin i).2
      (hR _ _)))

/-- What a sealed receipt's commitment covers: the anchor graph's states, the state words and the
digest (`Accepted.outputs`, `Accepted.state`, `Accepted.digest`). -/
structure Committed (St Wd D : Type) where
  outputs : List St
  state : List Wd
  digest : D
  deriving DecidableEq

/-- **The commitment hides the anchor's states with the rest of the history.** Two histories that
differ anywhere in their anchor states, state words or digest are decided differently by a holder
asking at most `q` points for at most `2 q` of the `N` salts, at every oracle and commitment. -/
theorem committed_hides {St Wd D O : Type} [DecidableEq St] [DecidableEq Wd] [DecidableEq D] {N : Nat}
    (x₀ x₁ : Committed St Wd D) (q : Nat) (R : Recv (Committed St Wd D × Fin N) O)
    (H : Committed St Wd D × Fin N → O) (r : O) (hR : (R.asked H).length ≤ q) :
    natAbsDiff (qsum N fun s => if R.run (update H (x₀, s) r) then 1 else 0)
      (qsum N fun s => if R.run (update H (x₁, s) r) then 1 else 0) ≤ 2 * q :=
  salted_commit_hides x₀ x₁ q R H r hR

/-- Without a salt (`N = 1`) one evaluation tells two states apart: the program asks for the
commitment of `true` and compares. -/
example :
    (qsum 1 fun s => if (Recv.ask (true, s) (fun v => .ret v) : Recv (Bool × Fin 1) Bool).run
      (update (fun _ => false) (true, s) true) then 1 else 0) = 1 ∧
    (qsum 1 fun s => if (Recv.ask (true, s) (fun v => .ret v) : Recv (Bool × Fin 1) Bool).run
      (update (fun _ => false) (false, s) true) then 1 else 0) = 0 := by
  decide

end Commit

#assert_std_axioms Recv.run_congr reprogram_reprogram reprogram_at count_asked_le
  salted_commit_one salted_commit_hides salted_commit_hides_avg committed_hides

end PanZk.Zkvm.CycleSeal
