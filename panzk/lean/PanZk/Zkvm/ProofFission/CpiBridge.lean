-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmSound
import PanZk.Zkvm.ProofFission.OrderbookSound

/-!
# One venue invocation from a proved batch

The receiver supplies the opening of the pre-state and the one order with its answer.
The three book soundness theorems supply the corresponding Accepted propositions.
The post-state, both changes in holdings and the answer all belong to the same step.
A row here is one logical account transition. Opening ticks and walking across them
can take multiple circuit lanes. The deployment and instruction ABI live in SolanaLift.
-/

namespace PanZk.Zkvm.ProofFission.CpiBridge
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

variable {S I R : Type} {E : Venue S I R} {s s' : S} {i : I} {r : R}

/-- The transition that the instruction must implement, including its answer. -/
structure Step (E : Venue S I R) (s : S) (i : I) (s' : S) (r : R) : Prop where
  valid : E.Ok s
  result : E.step s i = (s', r)

theorem Step.one_row (h : Step E s i s' r) :
    E.rows s [i] = [⟨s, i, s'⟩] ∧ E.Ok s' ∧
    ((E.held s').sol.held : Int) = (E.held s).sol.held - (E.gains i r).1 ∧
    ((E.held s').token.held : Int) = (E.held s).token.held - (E.gains i r).2 := by
  have ok := E.step_ok i h.valid
  have moves := E.moves i h.valid
  rw [h.result] at ok moves
  exact ⟨by simp only [Venue.rows, h.result], ok, moves⟩

theorem of_singleton (ok : E.Ok s) (h : E.runs s [i] = (s', [(i, r)])) : Step E s i s' r := by
    have state := congrArg Prod.fst h
    have answer := congrArg (fun a : S × List (I × R) => (a.2.headD (i, r)).2) h
    exact ⟨ok, Prod.ext state answer⟩

/-- The constant-product pool in the common venue interface. -/
def cpmm (t : Terms) (ht : t.Ok) : Venue Pool Order Nat where
  Ok := Pool.Ok
  step := fill t
  held := id
  gains := gains
  held_ok h := h
  step_ok o h := fill_ok ht h o
  moves o _ := fill_moves ht _ o

variable {H : Comp} {Q : Asked} {t post : Dg} {n d0 d1 : BitVec 64}

theorem cpmm_step (nb : ¬ Broken H Q) {p : Pool} (ok : p.Ok) (asked : Q (dgOf p) poolTag)
    {k : Dg} (hin : ChainIn H Q Dg.zero [k])
    (h : Book.Accepted H Q (H (dgOf p) poolTag) t post (n :: d0 :: d1 :: (chain H [k]).words)) :
    ∃ (q : Pool) (ht : (termsOf t).Ok), Step (cpmm (termsOf t) ht) p (orderOf k) q k.d.toNat ∧
      post = H (dgOf q) poolTag ∧ n = 1#64 ∧ ∀ asset, legMoves asset d0 d1 = movesTo asset p q := by
  obtain ⟨q, _, ht, root, count, run, moves⟩ := batch_fills nb ok asked hin h
  exact ⟨q, ht, of_singleton ok run, root, count, moves⟩

theorem clmm_step (nb : ¬ Broken H Q) {p : Clmm.ClmmPool} (ok : p.Ok) (fit : Clmm.Fits p)
    (asked : Clmm.PoolIn H Q p) {k : Slip} (canon : k.Canon) (hin : ChainIn H Q Dg.zero (flat [k]))
    (h : Clmm.Accepted H Q (Clmm.commit H (dgOf p.reserves) (Clmm.dgOfSpot p.spot)
      (chain H (p.ticks.map Clmm.dgOfTick))) t post (n :: d0 :: d1 :: (chain H (flat [k])).words)) :
    ∃ (q : Clmm.ClmmPool) (ht : (termsOf t).Ok),
      Step (Clmm.clmm (termsOf t) ht) p (Clmm.orderOf k) q (Clmm.paidOf k) ∧ q.ticks = p.ticks ∧
      wide post = Clmm.commitOf H q ∧ n = 1#64 ∧
      ∀ asset, legMoves asset d0 d1 = movesTo asset p.reserves q.reserves := by
  obtain ⟨q, ht, _, ticks, root, count, run, moves⟩ :=
    Clmm.clmm_batch_fills nb ok fit asked (ks := [k]) (by simpa using canon) hin h
  exact ⟨q, ht, of_singleton ok run, ticks, root, count, moves⟩

theorem lob_step (nb : ¬ Broken H Q) {p : Lob.Orderbook} (ok : p.Ok) (named : Lob.Named p)
    (asked : ChainIn H Q Dg.zero (Lob.ownBlocks p)) {k : Slip} (canon : k.Canon)
    (hin : ChainIn H Q Dg.zero (flat [k]))
    (h : Lob.Accepted H Q (chain H (Lob.ownBlocks p)) t post (n :: d0 :: d1 :: (chain H (flat [k])).words)) :
    ∃ (q : Lob.Orderbook) (ht : (termsOf t).Ok),
      Step (Lob.lob (termsOf t) ht) p (Lob.opOf k) q (Lob.answerOf k) ∧
      wide post = Lob.commitOf H q ∧ n = 1#64 ∧
      ∀ asset, legMoves asset d0 d1 = movesTo asset p.reserves q.reserves := by
  obtain ⟨q, ht, _, root, count, run, moves⟩ :=
    Lob.lob_batch_fills nb ok named asked (ks := [k]) (by simpa using canon) hin h
  exact ⟨q, ht, of_singleton ok run, root, count, moves⟩

/-- Reserve and payout vector shared with the Rust CPI fixture. -/
theorem fixture_step :
    Step (cpmm ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ ⟨by decide, by decide⟩)
      ⟨3000, 1000, 0, 0⟩ ⟨false, 1000, 1⟩ ⟨4000, 750, 0, 0⟩ 250 :=
  ⟨⟨by decide, by decide⟩, rfl⟩

end PanZk.Zkvm.ProofFission.CpiBridge

open PanZk.Zkvm.ProofFission.CpiBridge in
#assert_std_axioms Step.one_row of_singleton cpmm_step clmm_step lob_step fixture_step
