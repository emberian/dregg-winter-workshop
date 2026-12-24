-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.ProofFission.Sound

/-!
# The account of a market in a closed batch

* `provenKey_is_not_one`: a key that names programs is no key of one-time signatures, whoever made it and whatever it put in the list.
* `provenKey_inj`: such a key is of one list of names, one block of terms and one asset.
* `pool_leg`: a constant-product pool's account under the key of its book's proofs moves as its orders make it: a leg that is shown under that key takes the
  pool under the commitment before to the pool that the filled orders leave, and moves the difference of what the two hold.
* `orders_are_filled`: the orders that a closed batch shows beside that leg are the ones the pool took, and each was paid what the pool's formula pays it.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt settledAt instAt outsAt)
open PanZk.Zkvm.ProofFission.Book (Accepted Took poolOf termsOf poolTag orderOf)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- **A key that names programs is no key of one.** A one-time signature under it shows a block that was asked whose digest is one of three blocks that
nothing is the digest of but by chance: the block its chain starts at, the block of its tail, or the number of a generation. -/
theorem provenKey_is_not_one (nb : ¬ Book.Broken H Q) {names terms : Dg} {asset : Word} (hq : ChainIn H Q (provenHead asset) (provenBlocks names terms))
    {j : Nat} {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (provenKey H names terms asset) j m s path) :
    ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = provenHead asset ∨ H a b = genOf j) := by
  obtain ⟨len, plen, _, _, _, hin, up⟩ := h
  have hE : (ends H s.shown (salted H m s.salt)).length = sigChains := by rw [ends_length, len]
  generalize ends H s.shown (salted H m s.salt) = E at hin up hE
  obtain ⟨hk, ht⟩ := ChainIn.append.1 hq
  rw [provenKey, provenBlocks, chainFrom_append, ← plen] at up
  rw [← plen] at ht
  rcases path_in_tail nb path ht up with e | e | ⟨a, b, q, e⟩
  · rcases comb_inj nb E.length (Nat.le_refl _) hin hk e with ⟨z, _⟩ | ⟨a, b, q, e | e⟩
    · have z' : (0#64 : Word) = 18#64 := congrArg Dg.a z
      exact absurd z' (by decide)
    · exact ⟨a, b, q, .inr (.inr e)⟩
    · exact ⟨a, b, q, .inr (.inl e)⟩
  · rcases List.eq_nil_or_concat E with rfl | ⟨E', x, rfl⟩
    · exact absurd hE (by decide)
    · rw [List.concat_eq_append] at hin e
      simp only [chainFrom_append] at e
      exact ⟨_, _, (ChainIn.append.1 hin).2.1, .inl e⟩
  · exact ⟨a, b, q, .inl e⟩

/-- Two chains of one length with one digest have one start and the same blocks. -/
theorem chainFrom_inj (nb : ¬ Book.Broken H Q) : ∀ {l m : List Dg} {x y : Dg}, l.length = m.length → ChainIn H Q x l → ChainIn H Q y m →
    chainFrom H x l = chainFrom H y m → x = y ∧ l = m
  | [], [], _, _, _, _, _, e => ⟨e, rfl⟩
  | a :: l, b :: m, x, y, len, hl, hm, e => by
    obtain ⟨h, rfl⟩ := chainFrom_inj nb (by simpa using len) hl.2 hm.2 e
    obtain ⟨rfl, rfl⟩ := block_inj nb hl.1 hm.1 h
    exact ⟨rfl, rfl⟩

/-- A key that names programs is of one list, one block of terms and one asset. -/
theorem provenKey_inj (nb : ¬ Book.Broken H Q) {l l' : List Dg} {terms terms' : Dg} {a a' : Word} (hl : ChainIn H Q Dg.zero l) (hl' : ChainIn H Q Dg.zero l')
    (h : ChainIn H Q (provenHead a) (provenBlocks (chain H l) terms)) (h' : ChainIn H Q (provenHead a') (provenBlocks (chain H l') terms'))
    (e : provenKey H (chain H l) terms a = provenKey H (chain H l') terms' a') : l = l' ∧ terms = terms' ∧ a = a' := by
  unfold provenKey at e
  obtain ⟨e₁, e₂⟩ := chainFrom_inj nb (by simp [provenBlocks]) h h' e
  simp only [provenBlocks, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e₂
  simp only [provenHead, Dg.mk.injEq, and_true, true_and] at e₁
  exact ⟨chain_eq nb hl hl' e₂.1, e₂.2, e₁⟩

/-- What a proof of the constant-product pool's book states, by the words of its out record: the book took the orders its outputs name (`cpmmFissionBook_sound`). -/
def PoolSays (H : Comp) (Q : Asked) (S : Nat → Word) : Prop :=
  Accepted H Q (dgS S (nameWords + preAt)) (dgS S (nameWords + instAt)) (dgS S (nameWords + settledAt))
    ((List.range 7).map fun i => S (nameWords + (outsAt + i)))

/-- **A pool's account moves as its orders make it.** Its key names the shapes `l`, each of proofs of the pool's book, the pool's terms and its asset. A leg that a statement `S` makes
under that key goes from a pool's commitment to that of the pool some orders `ks` leave, one lane an order, and moves the difference of what the two hold, of lamports and of
that asset; and `S` has the orders' number and the digest of them with what each was paid. -/
theorem pool_leg (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {l : List Dg} {terms : Dg} {asset : Word} (hl : ChainIn H Q Dg.zero l)
    (hk : ChainIn H Q (provenHead asset) (provenBlocks (chain H l) terms)) (pools : ∀ name ∈ l, ∀ S, Says name S → PoolSays H Q S)
    {S : Nat → Word} {before com : Dg} {d0 a d1 : Word} (h : ProvenBy H Q Says S (provenKey H (chain H l) terms asset) before com d0 a d1) :
    a = asset ∧ (termsOf terms).Ok ∧ ∃ (p q : Dg) (ks : List Dg), ks ≠ [] ∧ before = H p poolTag ∧ com = H q poolTag ∧ (poolOf p).Ok ∧
      ProofFission.fills (termsOf terms) (poolOf p) (ks.map orderOf) = (poolOf q, ks.map fun k => (orderOf k, k.d.toNat)) ∧
      d0 = q.a + q.c - (p.a + p.c) ∧ d1 = q.b + q.d - (p.b + p.d) ∧
      S (nameWords + outsAt) = w64 ks.length ∧ dgS S (nameWords + (outsAt + 3)) = chain H ks ∧ ChainIn H Q Dg.zero ks := by
  obtain ⟨l', terms', name, ek, hk', hl', m, says, g⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := provenKey_inj nb hl hl' hk hk' ek
  obtain ⟨p, ks, q, _, e, okp, okt, ne, took, hin, _, e', outs⟩ := pools name m S says
  rw [g.before] at e
  rw [g.terms] at okt took
  rw [g.after] at e'
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons.injEq, and_true] at outs
  obtain ⟨c, o₀, o₁, s0, s1, s2, s3⟩ := outs
  exact ⟨rfl, okt, p, q, ks, ne, e.symm, e'.symm, okp, took.fills, g.lamports.symm.trans o₀, g.amount.symm.trans o₁, c, Dg.ext s0 s1 s2 s3, hin⟩

/-- **An owner is paid what the pool's formula pays its order.** `all` are the orders of a transaction on a pool, whose digest the proof of the pool's leg has: then the pool took exactly
those, in their order, and each was paid what `ProofFission.fills` pays it. With `Filled.Good.takes`: the least the owner takes or more, or nothing and only the fee is gone. -/
theorem orders_are_filled (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {l : List Dg} {terms : Dg} {asset : Word} (hl : ChainIn H Q Dg.zero l)
    (hk : ChainIn H Q (provenHead asset) (provenBlocks (chain H l) terms)) (pools : ∀ name ∈ l, ∀ S, Says name S → PoolSays H Q S)
    {S : Nat → Word} {before com : Dg} {d0 a d1 : Word} (h : ProvenBy H Q Says S (provenKey H (chain H l) terms asset) before com d0 a d1) {all : List Filled}
    (digest : dgS S (nameWords + (outsAt + 3)) = chain H (all.map Filled.slip)) (hashed : ChainIn H Q Dg.zero (all.map Filled.slip)) :
    ∃ p q : ProofFission.Pool, p.Ok ∧ ProofFission.fills (termsOf terms) p (all.map fun o => ⟨o.sell.getLsbD 0, o.amount.toNat, o.least.toNat⟩) =
      (q, all.map fun o => (⟨o.sell.getLsbD 0, o.amount.toNat, o.least.toNat⟩, o.paid.toNat)) := by
  obtain ⟨_, _, p, q, ks, _, _, _, okp, f, _, _, _, dg, hin⟩ := pool_leg nb hl hk pools h
  obtain rfl : ks = all.map Filled.slip := chain_eq nb hin hashed (dg.symm.trans digest)
  refine ⟨poolOf p, poolOf q, okp, ?_⟩
  simp only [List.map_map] at f
  exact f

#assert_std_axioms provenKey_is_not_one chainFrom_inj provenKey_inj pool_leg orders_are_filled

end PanZk.Zkvm.SolanaSquared.Closing
