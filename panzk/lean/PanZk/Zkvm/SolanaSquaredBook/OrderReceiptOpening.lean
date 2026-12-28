-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OrderReceiptTrace

/-!
# Matching a public opening without disclosing the signed records

`opening` models the digest comparisons in `order_receipt::Opening` once
the receiver has read owner keys and claim digests from the tape. It takes
neither signatures nor the heap. It has meaning only **with** a statement
of this particular program, here furnished by `checked_statement`. Neither
the old orders key nor a sidecar supplies that premise.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.OrderReceipt

open Fold (dgS nameWords instAt preAt settledAt outsAt)
open PanZk.Zkvm.SemVmRefine (BookSem)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child)
open GiftDelivery (arena)
open Pool5FlowClear (compress)
open PanZk.Zkvm.SemVmLinks (Trace)

set_option autoImplicit false

def Statement (H : Comp) (Q : Asked) (s : Nat → Word) : Prop :=
  ∃ seq salt tx market asset os,
    Receipt H Q (dgS s (nameWords + instAt)) (dgS s (nameWords + preAt))
      (dgS s (nameWords + settledAt)) (publicOutputs s) seq salt tx market asset os

/-- The proof of the predicate must come from the separately checked
program. A verifier that only knows `Closing.OrdersSay` lacks this fact. -/
theorem checked_statement {t : Trace} {s : Nat → Word} {x : Expected} (ok : check x t s = true) :
    Statement compress (queries t) s := by
  obtain ⟨inst, r, _⟩ := check_sound ok
  rw [inst] at r
  exact ⟨_, _, _, _, _, _, r⟩

/-- Header constants and the caller's expected public data. The return
pointer and remaining fuel belong to the verified statement itself and
are compared to the entry by `matchesEntry`. -/
def opening (H : Comp) (x : Expected) (pre slips : Dg) (s : Nat → Word) : Bool :=
  decide (s nameWords = 0 ∧ s (nameWords + 1) = 0 ∧ s (nameWords + 2) = 0 ∧
    s (nameWords + 3) = 4294967296 ∧ s (nameWords + 10) = 0 ∧
    x.inst = dgS s (nameWords + instAt) ∧ pre = dgS s (nameWords + preAt) ∧
    x.asset ≠ 0 ∧ 0 < x.signed.length ∧ x.signed.length ≤ 8 ∧
    x.owners.length = x.signed.length ∧ x.legs.length = x.signed.length ∧
    x.salt = chain H (saltBlocks x.seq x.signed) ∧
    x.tx = chain H (txBlocks H x.salt x.market x.owners) ∧
    dgS s (nameWords + settledAt) = chainFrom H pre x.legs ∧
    publicOutputs s = w64 x.signed.length ::
      (x.tx.words ++ (x.market.words ++ (x.asset :: slips.words))))

/-- Add only the receiver's three folds and the salt/empty-exits seed
to the queries covered by the accepted execution. -/
def extra (H : Comp) (x : Expected) (pre : Dg) : Queries :=
  [(x.salt, owed H [])] ++ chainInputs H Dg.zero (saltBlocks x.seq x.signed) ++
    chainInputs H Dg.zero (txBlocks H x.salt x.market x.owners) ++ chainInputs H pre x.legs

def joint (H : Comp) (Q : Asked) (x : Expected) (pre : Dg) : Asked :=
  fun a b => Q a b ∨ (a,b) ∈ extra H x pre

variable {H : Comp} {Q : Asked} {x : Expected} {pre slips : Dg} {s : Nat → Word}

private theorem includeChain : ∀ {a : Dg} {l : List Dg},
    ChainIn H Q a l → ChainIn H (joint H Q x pre) a l
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨.inl h.1, includeChain h.2⟩

/-- With an accepted candidate statement, matching the public data
recovers the actual ordered messages and corresponding claim digests,
even though the slips alone omit the owners, fees and nonces. -/
theorem opening_sound (st : Statement H Q s) (ok : opening H x pre slips s = true)
    (nb : ¬ Broken H (joint H Q x pre)) :
    ∃ os, Receipt H Q x.inst pre (dgS s (nameWords + settledAt)) (publicOutputs s)
        x.seq x.salt x.tx x.market x.asset os ∧
      x.signed = ids H x.inst x.market x.asset os ∧ x.owners = os.map Filled.key ∧
      x.legs = claims H x.tx x.inst x.asset os ∧ slips = chain H (os.flatMap Filled.slips) := by
  obtain ⟨seq, salt, tx, market, asset, os, r⟩ := st
  unfold opening at ok
  obtain ⟨_, _, _, _, _, inst, before, _, _, bound, _, num, hs, ht, post, pub⟩ := of_decide_eq_true ok
  rw [← inst, ← before] at r
  have eq := pub.symm.trans r.words
  simp only [outputs, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at eq
  obtain ⟨count, a, b, c, d, e, f, g, h, assetEq, i, j, k, m⟩ := eq
  have txEq : x.tx = tx := Dg.ext a b c d
  have marketEq : x.market = market := Dg.ext e f g h
  have lengths : x.legs.length = os.length := by
    have q := congrArg BitVec.toNat count
    rw [w64_toNat (by omega), w64_toNat (by have := r.size; omega)] at q
    exact num.trans q
  have q : Covers (joint H Q x pre) (extra H x pre) := fun _ _ hit => .inr hit
  unfold extra at q
  obtain ⟨q, qc⟩ := q.split
  obtain ⟨q, qt⟩ := q.split
  obtain ⟨qs, qi⟩ := q.split
  rw [← txEq, ← marketEq, ← assetEq] at r
  have keys := chain_eq nb qt.chain (includeChain r.keyQueries) (ht.symm.trans r.transaction)
  obtain ⟨seed, owners⟩ := List.cons.inj keys
  have saltEq := (block_inj nb (qs _ _ List.mem_cons_self) (.inl r.seed) seed).1
  have msgs := chain_eq nb qi.chain (includeChain r.idQueries) (hs.symm.trans (saltEq.trans r.counted))
  obtain ⟨head, signed⟩ := List.cons.inj msgs
  have seqEq : x.seq = seq := congrArg Dg.a head
  have same := (chainFrom_inj nb (l := x.legs) (m := claims H x.tx x.inst x.asset os)
    (by simpa only [claims, List.length_map] using lengths) qc.chain (includeChain r.claimQueries)
    (post.symm.trans r.after)).2
  rw [← seqEq, ← saltEq] at r
  exact ⟨os, r, signed, List.append_cancel_right owners, same, Dg.ext i j k m⟩

/-- Reconstruct the precise record consumed in lane 16. -/
theorem ordersOf (ok : opening H x pre slips s = true) :
    Closing.OrdersOf s x.inst pre (chainFrom H pre x.legs) (w64 x.signed.length)
      x.tx x.market x.asset slips := by
  unfold opening at ok
  obtain ⟨_, _, _, _, _, inst, before, _, _, _, _, _, _, _, post, pub⟩ := of_decide_eq_true ok
  simp only [publicOutputs, List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words,
    List.cons_append, List.nil_append, List.cons.injEq, and_true] at pub
  obtain ⟨count, a, b, c, d, e, f, g, h, asset, i, j, k, m⟩ := pub
  exact ⟨before.symm, post, inst.symm, count, Dg.ext a b c d, Dg.ext e f g h, asset, Dg.ext i j k m⟩

/-- Join to the actual closing predicate using its checked venue leg.
This constructs a stretch for the supplied key list. Its inclusion in
a batch under an authenticated root remains the enclosing proof's job. -/
theorem traded {c t : Trace} {base : Word} {keys : List Dg} {name y : Dg}
    {ds : List Word} {child : Child} {nonce slot : Word} {venue : Nat → Word}
    (parent : GiftDelivery.StateTrace Closing.closingBook c GiftDelivery.closingAbi Closing.entryId)
    (selected : atCall x t c base keys name ds child = true)
    (pub : opening compress x pre slips (Closing.outOf (arena c) base) = true)
    (keysIn : ChainIn compress Q Dg.zero keys)
    (market : Closing.ShownLeg compress Q
      (BookSem Closing.closingBook (arena c) (realSponge 12 0x1f)) (arena c)
      18#64 x.inst y x.tx x.market x.asset nonce slot venue)
    (count : venue (nameWords + outsAt) = w64 x.signed.length)
    (paid : dgS venue (nameWords + (outsAt + 3)) = slips)
    (last : Q (chainFrom compress pre x.legs) y) :
    Closing.Traded compress Q (BookSem Closing.closingBook (arena c) (realSponge 12 0x1f))
      (arena c) x.inst (chain compress keys) pre (compress (chainFrom compress pre x.legs) y) ∧
    Statement compress (queries t) (Closing.outOf (arena c) base) := by
  obtain ⟨key, call, _⟩ := atCall_sound parent selected
  refine ⟨⟨keys, name, base, _, y, _, _, _, nonce, slot, _, _, venue, rfl, keysIn, key,
    call, ordersOf pub, market, count, paid, last, rfl⟩, ?_⟩
  simp only [atCall, Bool.and_eq_true] at selected
  exact checked_statement selected.2

#assert_std_axioms checked_statement opening_sound ordersOf traded

end PanZk.Zkvm.SolanaSquared.Book.OrderReceipt
