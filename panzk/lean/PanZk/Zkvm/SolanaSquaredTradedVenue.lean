-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingVenue

/-! # The market leg of a checked stretch of signed orders -/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.ProofFission (flat)
open PanZk.Zkvm.SemVmRefine (SRec)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-- Read the two checked records of lane 16 together. The venue interpretation
can be chosen once the actual list of descriptors is known. Its pre-state,
post-state, terms and gains come from the same statement as the count and
slip digest matched against the signed orders. The signed takers account for
the stretch up to `mid`, followed by exactly the market claim. -/
theorem Traded.venue {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    {inst prior final : Dg} (h : Traded H Q C mem inst (chain H ns) prior final) :
    ∃ (l : List Dg) (S : Nat → Word) (mid tx market terms pre post : Dg) (a d0 d1 nonce slot : Word),
      let claim := legOf tx market post d0 a d1 pre (provenKey H (chain H l) terms a) inst nonce slot
      ChainIn H Q Dg.zero claim ∧ Q mid (chain H claim) ∧ final = H mid (chain H claim) ∧
      ∀ A, (∀ name ∈ l, ∀ st, Says name st → VenueSays A st) →
        TradedVenue H Q Says A l S inst tx market prior mid terms pre post a d0 d1 ∧
        ∃ os, SignedTakers H Q inst tx market prior mid a os ∧ (∀ k ∈ os.map takerSlip, k.Canon) ∧
          ChainIn H Q Dg.zero (flat (os.map takerSlip)) ∧
          A pre terms post (w64 os.length :: d0 :: d1 :: (chain H (flat (os.map takerSlip))).words) := by
  obtain ⟨ns', name, base, mid, y, tx, market, a, nonce, slot, count, slips, S,
    en, hns', member, checked, orders, leg, hc, hs, asked, last⟩ := h
  obtain rfl : ns' = ns := chain_eq nb hns' hns en
  have said := signed name member _ (sound base name checked)
  unfold OrdersSay at said
  rw [orders.inst, orders.acc, orders.mid] at said
  obtain ⟨post, d0, d1, pre, l, terms, base', name', rfl, hashed, key, names, hn, proof, rfl, gains⟩ := leg
  refine ⟨l, outOf mem base', mid, tx, market, terms, pre, post, a, d0, d1, nonce, slot,
    hashed, asked, last, ?_⟩
  intro A books
  have venue : TradedVenue H Q Says A l (outOf mem base') inst tx market prior mid terms pre post a d0 d1 := by
    refine ⟨names, key, books, ⟨l, terms, name', rfl, key, names, hn, sound base' name' proof, gains⟩, ?_⟩
    rw [hc, hs, ← orders.count, ← orders.tx, ← orders.market, ← orders.asset, ← orders.slips]
    exact said
  exact ⟨venue, venue.takers nb⟩

#assert_std_axioms Traded.venue

end PanZk.Zkvm.SolanaSquared.Closing
