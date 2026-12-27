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

/-- Read the two checked records of lane 16 together when the orders book
certifies signed takers (`OrdersSaid`). The venue interpretation can be chosen
once the actual list of descriptors is known. Its pre-state, post-state, terms
and gains come from the same statement as the count and slip digest matched
against the signed orders. The signed takers account for the stretch up to
`mid`, followed by exactly the market claim. -/
theorem Traded.venue {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S →
      OrdersSaid H Q (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt))
        (dgS S (nameWords + settledAt)) ((List.range 14).map fun i => S (nameWords + (outsAt + i))))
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

/-- General lane-16 bridge for the full signed-orders book (`OrdersSay`, covering
both signed takers `OrdersSaid` and co-signed payment groups `PaymentsSaid`
anchored at asset `0`). -/
theorem Traded.authorizedVenue {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    {inst prior final : Dg} (h : Traded H Q C mem inst (chain H ns) prior final) :
    ∃ (l : List Dg) (S : Nat → Word) (mid tx market terms pre post : Dg) (a d0 d1 nonce slot : Word),
      let claim := legOf tx market post d0 a d1 pre (provenKey H (chain H l) terms a) inst nonce slot
      ChainIn H Q Dg.zero claim ∧ Q mid (chain H claim) ∧ final = H mid (chain H claim) ∧
      ((∀ A, (∀ name ∈ l, ∀ st, Says name st → VenueSays A st) →
          TradedVenue H Q Says A l S inst tx market prior mid terms pre post a d0 d1 ∧
          ∃ os, SignedTakers H Q inst tx market prior mid a os ∧ (∀ k ∈ os.map takerSlip, k.Canon) ∧
            ChainIn H Q Dg.zero (flat (os.map takerSlip)) ∧
            A pre terms post (w64 os.length :: d0 :: d1 :: (chain H (flat (os.map takerSlip))).words)) ∨
        (a = 0#64 ∧
          ∀ A, (∀ name ∈ l, ∀ st, Says name st → VenueSays A st) →
            ProvenBy H Q Says S (provenKey H (chain H l) terms 0#64) pre post d0 0#64 d1 ∧
            PaymentsSaid H Q inst prior mid
              (S (nameWords + outsAt) :: (tx.words ++ (market.words ++ (0#64 :: (dgS S (nameWords + (outsAt + 3))).words)))) ∧
            ∃ os : List Payment, os ≠ [] ∧
              (∀ o ∈ os, o.Good H Q inst market tx (dgS S (nameWords + (outsAt + 3)))
                (chain H (os.map fun p => chain H (p.leg inst)))) ∧
              mid = chainFrom H prior (os.map fun o => chain H (o.leg inst)) ∧
              ChainIn H Q Dg.zero (os.map fun o => chain H (o.leg inst)) ∧
              A pre terms post (w64 os.length :: d0 :: d1 :: (dgS S (nameWords + (outsAt + 3))).words))) := by
  obtain ⟨ns', name, base, mid, y, tx, market, a, nonce, slot, count, slips, S,
    en, hns', member, checked, orders, leg, hc, hs, asked, last⟩ := h
  obtain rfl : ns' = ns := chain_eq nb hns' hns en
  have said := signed name member _ (sound base name checked)
  unfold OrdersSay Authorizations at said
  rw [orders.inst, orders.acc, orders.mid] at said
  obtain ⟨post, d0, d1, pre, l, terms, base', name', rfl, hashed, key, names, hn, proof, rfl, gains⟩ := leg
  refine ⟨l, outOf mem base', mid, tx, market, terms, pre, post, a, d0, d1, nonce, slot,
    hashed, asked, last, ?_⟩
  rcases said with conventional | payments
  · left
    intro A books
    have venue : TradedVenue H Q Says A l (outOf mem base') inst tx market prior mid terms pre post a d0 d1 := by
      refine ⟨names, key, books, ⟨l, terms, name', rfl, key, names, hn, sound base' name' proof, gains⟩, ?_⟩
      rw [hc, hs, ← orders.count, ← orders.tx, ← orders.market, ← orders.asset, ← orders.slips]
      exact conventional
    exact ⟨venue, venue.takers nb⟩
  · right
    have payOut := payments
    obtain ⟨tx', market', receipt, os, ne, good, _, _, emid, hchain, outs⟩ := payments
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at outs
    obtain ⟨o0, t0, t1, t2, t3, m0, m1, m2, m3, az, s0, s1, s2, s3⟩ := outs
    obtain rfl : tx' = tx := (Dg.ext t0 t1 t2 t3).symm.trans orders.tx
    obtain rfl : market' = market := (Dg.ext m0 m1 m2 m3).symm.trans orders.market
    obtain rfl : a = 0#64 := orders.asset.symm.trans az
    have erec : dgS (outOf mem base') (nameWords + (outsAt + 3)) = receipt :=
      hs.trans (orders.slips.symm.trans (Dg.ext s0 s1 s2 s3))
    have ecnt : outOf mem base' (nameWords + outsAt) = w64 os.length :=
      hc.trans (orders.count.symm.trans o0)
    refine ⟨rfl, ?_⟩
    intro A books
    refine ⟨⟨l, terms, name', rfl, key, names, hn, sound base' name' proof, gains⟩, ?_, os, ne, ?_, emid, hchain, ?_⟩
    · rw [hc, hs, ← orders.count, ← orders.tx, ← orders.market, ← orders.asset, ← orders.slips]
      exact payOut
    · rw [erec]
      exact good
    · rw [← ecnt, ← gains.lamports, ← gains.amount, ← gains.before, ← gains.after, ← gains.terms]
      exact books name' hn (outOf mem base') (sound base' name' proof)

/-- Read the two checked records of lane 16 together when the orders book
certifies an atomic co-signed payment group (`PaymentsSaid`) anchored on a
48×3 public clearing receipt. Its pre-state, post-state, terms and zero gains
come from the same statement as the payment count and receipt digest matched
against the signed-orders book. -/
theorem Traded.clearedRoot {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S →
      PaymentsSaid H Q (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt))
        (dgS S (nameWords + settledAt)) ((List.range 14).map fun i => S (nameWords + (outsAt + i))))
    {inst prior final : Dg} (h : Traded H Q C mem inst (chain H ns) prior final) :
    ∃ (l : List Dg) (S : Nat → Word) (mid tx market terms pre post : Dg) (d0 d1 nonce slot : Word),
      let claim := legOf tx market post d0 0#64 d1 pre (provenKey H (chain H l) terms 0#64) inst nonce slot
      ChainIn H Q Dg.zero claim ∧ Q mid (chain H claim) ∧ final = H mid (chain H claim) ∧
      ((∀ name ∈ l, ∀ st, Says name st → VenueSays (BlindCombinatorialClearing.AccountBook.RootClearingAccepted H Q) st) →
        ClearedRootVenue H Q Says l S inst tx market prior mid terms pre post d0 d1 ∧
        ∃ os, SignedPayments H Q inst tx market (dgS S (nameWords + (outsAt + 3))) prior mid os ∧
          ChainIn H Q Dg.zero (os.map fun o => chain H (o.leg inst)) ∧
          BlindCombinatorialClearing.AccountBook.RootClearingAccepted H Q pre terms post
            (w64 os.length :: d0 :: d1 :: (dgS S (nameWords + (outsAt + 3))).words)) := by
  obtain ⟨ns', name, base, mid, y, tx, market, a, nonce, slot, count, slips, S,
    en, hns', member, checked, orders, leg, hc, hs, asked, last⟩ := h
  obtain rfl : ns' = ns := chain_eq nb hns' hns en
  have said := signed name member _ (sound base name checked)
  rw [orders.inst, orders.acc, orders.mid] at said
  obtain ⟨post, d0, d1, pre, l, terms, base', name', rfl, hashed, key, names, hn, proof, rfl, gains⟩ := leg
  have payOut := said
  obtain ⟨tx', market', receipt, os, ne, good, _, _, emid, hchain, outs⟩ := said
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at outs
  obtain ⟨o0, t0, t1, t2, t3, m0, m1, m2, m3, az, s0, s1, s2, s3⟩ := outs
  have etx : tx' = tx := (Dg.ext t0 t1 t2 t3).symm.trans orders.tx
  have emkt : market' = market := (Dg.ext m0 m1 m2 m3).symm.trans orders.market
  subst tx' market'
  obtain rfl : a = 0#64 := orders.asset.symm.trans az
  refine ⟨l, outOf mem base', mid, tx, market, terms, pre, post, d0, d1, nonce, slot,
    hashed, asked, last, ?_⟩
  intro books
  have venue : ClearedRootVenue H Q Says l (outOf mem base') inst tx market prior mid terms pre post d0 d1 := by
    refine ⟨names, key, books, ⟨l, terms, name', rfl, key, names, hn, sound base' name' proof, gains⟩, ?_⟩
    rw [hc, hs, ← orders.count, ← orders.tx, ← orders.market, ← orders.asset, ← orders.slips]
    exact payOut
  exact ⟨venue, venue.payments nb⟩

#assert_std_axioms Traded.venue Traded.authorizedVenue Traded.clearedRoot

end PanZk.Zkvm.SolanaSquared.Closing
