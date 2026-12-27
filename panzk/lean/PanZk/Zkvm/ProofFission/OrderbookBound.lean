-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookSound
import PanZk.Zkvm.SolanaSquaredBook.ClosedStep

/-!
# A personal maker book in the bound closing lane

A personal listing has one maker, whose full account address is hashed with
both roots. A taker can trade with it, but a quote, including a cancellation
or collection, requires the maker as the other account in this transaction.
The transaction has no exits. Its salt commits to the order, the answer and
a per-act word `once` (cell 53, first word), so equal trades or reposted
offers under distinct `once` values produce distinct transaction digests.
The step book checks the other account's leg and conservation. The closing
checks the instance, slot, nonce, transaction and market against the claim.

The regular four regions remain unchanged. Region 4 calls their entry and
checks one two-block receipt. A taker supplies a limit. Cell 38 begins the
additional opening, before the operation and walk addressed by cell 36.
-/

namespace PanZk.Zkvm.ProofFission.Lob.Personal

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

def program : SemM (W .u64) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let before ← readD (← constW 38#64)
  let owner ← readD (← constW 40#64)
  let market ← readD (← constW 42#64)
  let actor ← readD (← constW 44#64)
  let inst ← readD (← constW 46#64)
  let x ← readD (← constW 48#64)
  let y ← readD (← constW 50#64)
  let time ← consReadW (← constW 52#64).toConsPtr
  let once ← consReadW (← constW 53#64).toConsPtr
  sameD (← hashD owner before) (dwAt 2)
  let two ← bit0W (← shrW x.a 1)
  requireW two
  let quote ← bit0W (← shrW x.a 2)
  sameD (← muxD quote owner actor) actor
  let salt ← hashD (← hashD z x) y
  let inner ← callW zero zero zero (before.wires ++ (dwAt 6).wires)
  let head ← consReadW inner.toConsPtr
  let after ← readD head.1
  let count ← consReadW head.2.toConsPtr
  let d0 ← consReadW count.2.toConsPtr
  let d1 ← consReadW d0.2.toConsPtr
  let a ← consReadW d1.2.toConsPtr
  let b ← consReadW a.2.toConsPtr
  let c ← consReadW b.2.toConsPtr
  let d ← consReadW c.2.toConsPtr
  sameD ⟨a.1, b.1, c.1, d.1⟩ salt
  let uniq ← hashD salt ⟨once.1, zero, zero, zero⟩
  let tx ← chainM z [← hashD uniq z, market, actor]
  let post ← allocD (← hashD owner after)
  let c16 ← consAllocW inst.d zero
  let c15 ← consAllocW inst.c c16.fromConsPtr
  let c14 ← consAllocW inst.b c15.fromConsPtr
  let c13 ← consAllocW inst.a c14.fromConsPtr
  let c12 ← consAllocW market.d c13.fromConsPtr
  let c11 ← consAllocW market.c c12.fromConsPtr
  let c10 ← consAllocW market.b c11.fromConsPtr
  let c9 ← consAllocW market.a c10.fromConsPtr
  let c8 ← consAllocW time.2 c9.fromConsPtr
  let c7 ← consAllocW time.1 c8.fromConsPtr
  let c6 ← consAllocW tx.d c7.fromConsPtr
  let c5 ← consAllocW tx.c c6.fromConsPtr
  let c4 ← consAllocW tx.b c5.fromConsPtr
  let c3 ← consAllocW tx.a c4.fromConsPtr
  let c2 ← consAllocW d1.1 c3.fromConsPtr
  let c1 ← consAllocW d0.1 c2.fromConsPtr
  let c0 ← consAllocW count.1 c1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

def src := SemM.regionC 4 "lob_personal" 1 8 program

def book : SemBook := { lobFissionBook with
  name := "lob_personal_v1"
  srcs := [entrySrc, endSrc, makeSrc, takeSrc, src] }

def abi : StateAbi := ⟨4, 17⟩

def stateBook : ByteArray := encodeStateBook book abi

def bookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List stateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

def txBlocks (H : Comp) (market actor : Dg) (k : Slip) (once : Word) : List Dg :=
  [H (H (chain H k.blocks) ⟨once, 0#64, 0#64, 0#64⟩) Dg.zero, market, actor]

def Said (H : Comp) (Q : Asked) (pre t post : Dg) (outs : List Word) : Prop :=
  ∃ (owner market actor inst before after : Dg) (k : Slip) (nonce slot once count d0 d1 : Word),
    pre = H owner before ∧ Q owner before ∧ post = H owner after ∧ Q owner after ∧
    k.two = true ∧ (isQuote k.x.a = true → owner = actor) ∧
    ChainIn H Q Dg.zero k.blocks ∧ Q (chain H k.blocks) ⟨once, 0#64, 0#64, 0#64⟩ ∧
    Q (H (chain H k.blocks) ⟨once, 0#64, 0#64, 0#64⟩) Dg.zero ∧
    ChainIn H Q Dg.zero (txBlocks H market actor k once) ∧
    Accepted H Q before t after (count :: d0 :: d1 :: (chain H k.blocks).words) ∧
    outs = count :: d0 :: d1 :: ((chain H (txBlocks H market actor k once)).words ++
      (nonce :: slot :: (market.words ++ inst.words)))

def contracts (H : Comp) (Q : Asked) : BookContracts book :=
  fun i mem a b cs r => if i = 4 then cs.length = 8 ∧
    Said H Q (dgAt cs 0) (dgAt cs 4) (recAt mem (mem r).1) ((List.range 17).map (spineWord mem (mem r).2))
    else lobContracts H Q i mem a b cs r

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- Calls in the original book carry 74 wires, so they cannot call the
eight-wire wrapper, even if the step selects another region number. -/
private theorem old_region (hs : IsComp H Q sponge) {s : SemSrc} (m : s ∈ lobFissionBook.srcs)
    (ne : s.regionId ≠ 4) (calls : s.ops.all (callsOf (· == 74)) = true) :
    RegionSatisfiesContract book sponge (contracts H Q) s := by
  intro mem a b fuel cs rs hc st log
  rw [contracts, ite_eq_right ne]
  apply lobFissionBook_regions hs s m mem a b fuel cs rs hc st
  intro qr h
  refine ⟨(log qr h).1, fun c e ok => ?_⟩
  have many : c.carry.length = 74 := by simpa using evalSrc_calls s calls a b fuel cs rs qr h c e
  have v := (log qr h).2 c e ok
  unfold contracts at v
  split at v
  · have := v.1; omega
  · exact v

private theorem unpack {mem : Heap} {before t : Dg} {ret : Word}
    (batch : Batch H Q mem before t ret) :
    Accepted H Q before t (recAt mem (mem ret).1) ((List.range 7).map (spineWord mem (mem ret).2)) := by
  obtain ⟨r, n, s, ks, r', n', s', a, b, c, d, e, f, g, h, i⟩ := batch
  exact ⟨r, n, s, ks, r', n', s', a, b, c, d, e, f, g, h.symm, i⟩

theorem personal_region (hs : IsComp H Q sponge) : RegionSatisfiesContract book sponge (contracts H Q) src := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ program (fun r _ _ => cs.length = 8 ∧
    Said H Q (dgAt cs 0) (dgAt cs 4) (recAt mem (mem (V r.id)).1) ((List.range 17).map (spineWord mem (mem (V r.id)).2)))
  rw [← hp, ← ht]
  unfold program
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  bstep zero h0
  bstep p0 f0
  refine (readD_bwp (by wlt)).step ?_
  intro before _ _ _ ⟨_, ⟨_, _, _, _⟩, vb⟩
  bstep p1 f1
  bfrag readD_bwp (by wlt) with owner vo
  bstep p2 f2
  refine (readD_bwp (by wlt)).step ?_
  intro market _ _ _ ⟨_, ⟨_, _, _, _⟩, vm⟩
  bstep p3 f3
  bfrag readD_bwp (by wlt) with actor va
  bstep p4 f4
  refine (readD_bwp (by wlt)).step ?_
  intro inst _ _ _ ⟨_, ⟨_, _, _, _⟩, vi⟩
  bstep p5 f5
  refine (readD_bwp (by wlt)).step ?_
  intro x _ _ _ ⟨_, ⟨_, _, _, _⟩, vx⟩
  bstep p6 f6
  bfrag readD_bwp (by wlt) with y vy
  bstep p7 f7
  bstep time ti
  bstep p8 f8
  bstep once ho
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre rp
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, eqp⟩
  bstep bit1 l1
  bstep two l2
  bstep u lt
  bstep bit2 l3
  bstep quote l4
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with who l5
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, eqw⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with first firstH
  bfrag hashD_bwp hs (by dlt) (by dlt) with salt saltH
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro w hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> wlt
  intro inner _ _ _ ⟨_, _, call, _⟩
  have call := call rfl rfl
  dsimp only at call
  rw [h0] at call
  have batch : Batch H Q mem (before.v V) (DW.v V (dwAt 6)) (V inner.id) := call
  bstep head eh
  bfrag readD_bwp (by wlt) with after ea
  bstep count ec
  bstep d0 ed0
  bstep d1 ed1
  bstep a ha
  bstep b hb
  bstep c hc
  bstep d hd
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, eqs⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with uniq uniqH
  bfrag hashD_bwp hs (by dlt) (by dlt) with salted saltedH
  refine (chainM_bwp hs _ (by dlt) ?_).step ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dlt
  intro tx _ _ _ ⟨_, htx, hh⟩
  have ⟨_, _, _, _⟩ := htx
  bfrag hashD_bwp hs (by dlt) (by dlt) with post rpost
  bfrag allocD_bwp (by dlt) with root rootEq
  bstep c16 k16
  bstep c15 k15
  bstep c14 k14
  bstep c13 k13
  bstep c12 k12
  bstep c11 k11
  bstep c10 k10
  bstep c9 k9
  bstep c8 k8
  bstep c7 k7
  bstep c6 k6
  bstep c5 k5
  bstep c4 k4
  bstep c3 k3
  bstep c2 k2
  bstep c1 k1
  bstep c0 k0
  bstep ret kr
  let k : Slip := ⟨x.v V, y.v V⟩
  have kt : k.two = true := by
    rw [l2, l1, maskOf_getLsbD_zero] at lt
    exact lt
  have auth : isQuote k.x.a = true → owner.v V = actor.v V := by
    intro q
    have same := eqw rfl
    have yes : (V x.a.id >>> (2 : UInt8).toNat).getLsbD 0 = true := q
    rw [l5, l4, l3, maskOf_getLsbD_zero, ite_eq_left yes] at same
    exact same
  have z := dw0 h0
  rw [z] at firstH saltedH
  rw [firstH.1] at saltH
  have blocks : k.blocks = [x.v V, y.v V] := by rw [Slip.blocks, kt]; rfl
  have digest : salt.v V = chain H k.blocks := by rw [blocks]; exact saltH.1
  have inside : ChainIn H Q Dg.zero k.blocks := by rw [blocks]; exact ⟨firstH.2, saltH.2, trivial⟩
  have vo1 : DW.v V ⟨once.1, zero, zero, zero⟩ = ⟨V once.1.id, 0#64, 0#64, 0#64⟩ := by simp [DW.v, h0]
  rw [digest, vo1] at uniqH
  rw [uniqH.1] at saltedH
  have txH := hh rfl
  simp only [List.map_cons, List.map_nil, z, saltedH.1] at txH
  have st := unpack batch
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, ← eh.1, ← eh.2,
    ← ec.1, ← ec.2, ← ed0.1, ← ed0.2, ← ed1.1, ← ed1.2, ← ha.1, ← ha.2, ← hb.1, ← hb.2, ← hc.1, ← hc.2, ← hd.1] at st
  rw [← ea] at st
  have matchSalt := (eqs rfl).trans digest
  refine .pure fun _ _ _ => ⟨hcs, owner.v V, market.v V, actor.v V, inst.v V, before.v V, after.v V, k,
    V time.1.id, V time.2.id, V once.1.id, V count.1.id, V d0.1.id, V d1.1.id, (eqp rfl).symm.trans rp.1, rp.2, ?_, rpost.2,
    kt, auth, inside, uniqH.2, saltedH.2, txH.2, ?_, ?_⟩
  · rw [kr]; exact rootEq.trans rpost.1
  · rw [← matchSalt]; exact st
  · rw [kr, ← show tx.v V = chain H (txBlocks H (market.v V) (actor.v V) k (V once.1.id)) from txH.1]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16]
    rfl

theorem anchors : checkBookAnchors book 4 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem regions (hs : IsComp H Q sponge) : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H Q) s := by
  intro s h
  simp only [book, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact old_region hs (by simp [lobFissionBook]) (by decide) (by decide +kernel)
  · exact personal_region hs

theorem semantics (hs : IsComp H Q sponge) (mem : Heap) (r : SRec) (run : BookSem book mem sponge r)
    (entry : r.region = 4#64) (ok : r.status = 0#64) :
    Said H Q (dgAt r.carry 0) (dgAt r.carry 4) (recAt mem (mem r.ret).1) ((List.range 17).map (spineWord mem (mem r.ret).2)) := by
  exact (prove_sembook_sound book 4 anchors sponge (contracts H Q) (regions hs) mem r run entry ok).2

/-- A personal listing that opens to a well-formed book executes one
operation and preserves its owner. The transaction names that owner for
every maker operation, including a zero-quantity withdrawal. -/
theorem single_fill (nb : ¬ Broken H Q) {owner t post : Dg} {b : Orderbook} {outs : List Word}
    (okb : b.Ok) (named : Named b) (opened : ChainIn H Q Dg.zero (ownBlocks b))
    (made : Q owner (chain H (ownBlocks b))) (h : Said H Q (H owner (chain H (ownBlocks b))) t post outs) :
    ∃ (market actor inst after : Dg) (k : Slip) (nonce slot once d0 d1 : Word) (q : Orderbook) (ht : (termsOf t).Ok),
      (isQuote k.x.a = true → owner = actor) ∧ q.Ok ∧ post = H owner after ∧ wide after = commitOf H q ∧
      (lob (termsOf t) ht).runs b [opOf k] = (q, [(opOf k, answerOf k)]) ∧
      (∀ asset, legMoves asset d0 d1 = movesTo asset b.reserves q.reserves) ∧
      outs = 1#64 :: d0 :: d1 :: ((chain H (txBlocks H market actor k once)).words ++
        (nonce :: slot :: (market.words ++ inst.words))) := by
  obtain ⟨owner', market, actor, inst, before, after, k, nonce, slot, once, count, d0, d1,
    pre, used, p, _, two, auth, hashed, _, _, _, accepted, output⟩ := h
  obtain ⟨rfl, rfl⟩ := block_inj nb made used pre
  have canon : ∀ x ∈ [k], x.Canon := by simp [Slip.Canon, two]
  have single : flat [k] = k.blocks := by simp [flat]
  rw [← single] at hashed accepted
  obtain ⟨q, ht, okq, afterEq, n, runs, gain⟩ := lob_batch_fills nb okb named opened canon hashed accepted
  rw [n] at output
  exact ⟨market, actor, inst, after, k, nonce, slot, once, d0, d1, q, ht, auth, okq, p, afterEq, runs, gain, output⟩

#assert_std_axioms personal_region anchors regions semantics single_fill

end PanZk.Zkvm.ProofFission.Lob.Personal
