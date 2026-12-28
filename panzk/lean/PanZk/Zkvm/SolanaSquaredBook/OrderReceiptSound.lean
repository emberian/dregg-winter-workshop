-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OrderReceipt

/-!
# What the receipt book checks

Recover the list at the actual pointers, including each leg's payment and
the optional limit. This lets a receiver compare a wallet's signed digest
at a specific position even if two orders could have made the same leg.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.OrderReceipt

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

def readOrder (mem : Heap) (p : Word) : Filled :=
  ⟨recAt mem p, recAt mem (p + 2#64), recAt mem (p + 4#64),
    (mem (p + 6#64)).1, (mem (p + 6#64)).2, (mem (p + 7#64)).1, (mem (p + 7#64)).2,
    (mem (p + 8#64)).1, (mem (p + 8#64)).2, (mem (p + 9#64)).1, (mem (p + 9#64)).2,
    decide ((mem (p + 11#64)).2 ≠ 0#64), (mem (p + 12#64)).1, (mem (p + 12#64)).2⟩

def records (mem : Heap) (p : Word) : Nat → List Filled
  | 0 => []
  | n + 1 => readOrder mem p :: records mem (p + 14#64) n

/-- Never allocate an unbounded list from an untrusted count. -/
def ordersAt (mem : Heap) := records mem 8#64 (min (mem 5#64).2.toNat 8)

def claims (H : Comp) (tx inst : Dg) (asset : Word) (os : List Filled) :=
  os.map fun o => chain H (o.leg tx inst asset)

def outputs (H : Comp) (tx pool : Dg) (asset : Word) (os : List Filled) :=
  w64 os.length :: (tx.words ++ (pool.words ++ (asset :: (chain H (os.flatMap Filled.slips)).words)))

structure Receipt (H : Comp) (Q : Asked) (inst pre post : Dg) (outs : List Word)
    (seq : Word) (salt tx pool : Dg) (asset : Word) (os : List Filled) : Prop where
  ordinary : asset ≠ 0#64
  nonempty : os ≠ []
  size : os.length ≤ 8
  good : ∀ o ∈ os, o.Good H Q inst pool asset
  legs : ∀ o ∈ os, ChainIn H Q Dg.zero (o.leg tx inst asset)
  claimQueries : ChainIn H Q pre (claims H tx inst asset os)
  after : post = chainFrom H pre (claims H tx inst asset os)
  slips : ChainIn H Q Dg.zero (os.flatMap Filled.slips)
  words : outs = outputs H tx pool asset os
  idQueries : ChainIn H Q Dg.zero (saltBlocks seq (ids H inst pool asset os))
  counted : salt = chain H (saltBlocks seq (ids H inst pool asset os))
  seed : Q salt (owed H [])
  keyQueries : ChainIn H Q Dg.zero (txBlocks H salt pool (os.map Filled.key))
  transaction : tx = chain H (txBlocks H salt pool (os.map Filled.key))

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}
  {inst pre post salt tx pool : Dg} {seq asset : Word} {os : List Filled} {outs : List Word}

/-- Forgetting the extra checks gives precisely the ordinary signed-order
statement that the closing consumes, on the original 4/14 ABI. -/
theorem Receipt.orders (r : Receipt H Q inst pre post outs seq salt tx pool asset os) :
    OrdersSaid H Q inst pre post outs :=
  ⟨tx, pool, asset, os, r.nonempty, Nat.le_trans r.size (by decide), r.good, r.legs,
    r.claimQueries, r.after, r.slips, r.words⟩

/-- Even without the arena, two accepted openings at one transaction
agree on the sequence, signed IDs, owner order and venue, unless a hash
fails on the queried inputs. No uniqueness of an owner's devices is needed. -/
theorem Receipt.agree {pre' post' salt' pool' : Dg} {outs' : List Word} {seq' asset' : Word}
    {os' : List Filled}
    (a : Receipt H Q inst pre post outs seq salt tx pool asset os)
    (b : Receipt H Q inst pre' post' outs' seq' salt' tx pool' asset' os') (nb : ¬ Broken H Q) :
    seq = seq' ∧ ids H inst pool asset os = ids H inst pool' asset' os' ∧
    os.map Filled.key = os'.map Filled.key ∧ pool = pool' := by
  have eq := chain_eq nb a.keyQueries b.keyQueries (a.transaction.symm.trans b.transaction)
  obtain ⟨seed, ks⟩ := List.cons.inj eq
  have same := (block_inj nb a.seed b.seed seed).1
  have msgs := chain_eq nb a.idQueries b.idQueries (a.counted.symm.trans (same.trans b.counted))
  obtain ⟨head, tail⟩ := List.cons.inj msgs
  have last : pool = pool' := by
    have := congrArg List.reverse ks
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  rw [last] at ks
  exact ⟨congrArg Dg.a head, tail, List.append_cancel_right ks, last⟩

def From (H : Comp) (Q : Asked) (mem : Heap) (p n : Word) (inst acc fills : Dg)
    (cnt : Word) (msgs keys : Dg) (ret : Word) : Prop :=
  ∃ l : List Filled, l ≠ [] ∧ cnt.toNat + l.length ≤ lim ∧ n = w64 l.length ∧
    l = records mem p l.length ∧
    (∀ o ∈ l, o.Good H Q inst (poolAt mem) (assetAt mem)) ∧
    (∀ o ∈ l, ChainIn H Q Dg.zero (o.leg (txAt mem) inst (assetAt mem))) ∧
    ChainIn H Q acc (claims H (txAt mem) inst (assetAt mem) l) ∧
    ChainIn H Q fills (l.flatMap Filled.slips) ∧
    ChainIn H Q msgs (ids H inst (poolAt mem) (assetAt mem) l) ∧
    saltAt mem = chainFrom H msgs (ids H inst (poolAt mem) (assetAt mem) l) ∧
    ChainIn H Q keys (l.map Filled.key ++ [poolAt mem]) ∧
    txAt mem = chainFrom H keys (l.map Filled.key ++ [poolAt mem]) ∧
    OrdersEnd mem (chainFrom H acc (claims H (txAt mem) inst (assetAt mem) l))
      (chainFrom H fills (l.flatMap Filled.slips)) (cnt + w64 l.length) ret

def AtEntry (H : Comp) (Q : Asked) (mem : Heap) (inst pre : Dg) (ret : Word) : Prop :=
  Receipt H Q inst pre (recAt mem (mem ret).1) ((List.range 14).map (spineWord mem (mem ret).2))
    (seqAt mem) (saltAt mem) (txAt mem) (poolAt mem) (assetAt mem) (ordersAt mem)

def contracts (H : Comp) (Q : Asked) : BookContracts book
  | 0, mem, _, _, cs, ret => cs.length = 8 ∧ AtEntry H Q mem (dgAt cs 4) (dgAt cs 0) ret
  | 1, mem, a0, a1, cs, ret => stepContracts H Q 1 mem a0 a1 cs ret
  | 2, mem, a0, a1, cs, ret => stepContracts H Q 2 mem a0 a1 cs ret
  | 3, mem, p, n, cs, ret => cs.length = 21 ∧ From H Q mem p n (dgAt cs 4) (dgAt cs 0)
      (dgAt cs 8) (cs.getD 12 0#64) (dgAt cs 13) (dgAt cs 17) ret
  | _ + 4, mem, _, _, cs, ret => cs.length = 13 ∧ OrdersEnd mem (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) ret

private theorem shared {src : SemSrc} (id : src.regionId = 1 ∨ src.regionId = 2 ∨ src.regionId = 4)
    (calls : src.ops.all (callsOf (· == 9)) = true)
    (h : RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) src) :
    RegionSatisfiesContract book sponge (contracts H Q) src := by
  intro mem a0 a1 fuel cs rs hcs st log
  have key := h mem a0 a1 fuel cs rs hcs st fun qr m => ⟨(log qr m).1, fun c e ok => by
    have nine : c.carry.length = 9 := by simpa using evalSrc_calls src calls a0 a1 fuel cs rs qr m c e
    have h := (log qr m).2 c e ok
    generalize c.region.toNat = k at h ⊢
    match k, h with
    | 0, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 1, h => exact h
    | 2, h => exact h
    | 3, h => exact absurd (nine.symm.trans h.1) (by decide)
    | _ + 4, h => exact absurd (nine.symm.trans h.1) (by decide)⟩
  rcases id with id | id | id <;> rw [id] at key ⊢ <;> exact key

set_option maxHeartbeats 6500000 in
/-- **A lane of an order.** -/
theorem order_region (hs : IsComp H Q sponge) : RegionSatisfiesContract book sponge (contracts H Q) orderSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ va0 va1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hf : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  have hm : DW.v V (dwAt 15) = dgAt cs 13 := Dg.ext (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide)) (hvc 16 (by decide))
  have hk : DW.v V (dwAt 19) = dgAt cs 17 := Dg.ext (hvc 17 (by decide)) (hvc 18 (by decide)) (hvc 19 (by decide)) (hvc 20 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ orderProg (fun r _ _ => cs.length = 21 ∧ From H Q mem a0 a1 (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) (dgAt cs 13) (dgAt cs 17) (V r.id))
  rw [← ha, ← hi, ← hf, ← hc, ← hm, ← hk]
  unfold orderProg
  dsimp only
  bstep p hp
  obtain ⟨_, hp⟩ := hp
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, hn⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, hcnt⟩
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep four h4
  bfrag readD_bwp (by wlt) with tx i1
  bfrag readD_bwp (by wlt) with pool i2
  bstep a i3
  bfrag readD_bwp (by wlt) with key i4
  bstep p₁ i5
  bfrag readD_bwp (by wlt) with com i6
  bstep p₂ i7
  bfrag readD_bwp (by wlt) with vk i8
  bstep p₃ i9
  bstep u i10
  bstep p₄ i11
  bstep o i12
  bstep p₅ i13
  bstep w i14
  bstep p₆ i15
  bstep f i16
  bstep p₇ i17
  bstep g i18
  bstep p₈ i19
  bstep k i20
  bstep p₉ i21
  bstep price i22
  bstep limited hlim
  bstep tagged htag
  bstep how hhow
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, small⟩
  have small := small rfl
  bstep u1 r1
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, r2⟩
  have r2 := r2 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, r3⟩
  have r3 := r3 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, r4⟩
  have r4 := r4 rfl
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, r5⟩
  have r5 := r5 rfl
  bstep some_ m1
  bstep lo m2
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, r6⟩
  have r6 := r6 rfl
  bstep s m3
  bstep out m4
  bstep i₀ m5
  bstep i₁ m6
  bstep g₀ m7
  bstep d1 m8
  bstep d0 m9
  bstep tag m10
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with base q1
  bfrag hashD_bwp hs (by dlt) (by dlt) with bound qbound
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m qm
  refine SemBWP.step (signedM_bwp (C := contracts H Q) rfl rfl hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)) ?_
  intro _ _ _ _ ⟨_, q2⟩
  obtain ⟨place, sg, path, sok⟩ := q2 rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y q3
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' q4
  bfrag hashD_bwp hs (by dlt) (by dlt) with first q5
  bfrag hashD_bwp hs (by dlt) (by dlt) with both qboth
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with fills' qfills
  bfrag hashD_bwp hs (by dlt) (by dlt) with msgs' qm'
  bfrag hashD_bwp hs (by dlt) (by dlt) with keys' qk'
  bstep cnt' q6
  bstep n' q7
  bstep more q8
  have hcar : ∀ {N : Nat}, cnt'.id < N → acc'.Lt N → fills'.Lt N → 10 ≤ N → ∀ x ∈ acc'.wires ++ DW.wires (dwAt 6) ++ fills'.wires ++ [cnt'], x.id < N := by
    intro N h₁ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ x hx
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep three t1
  bstep p' t2
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hcar (by wlt) (by dlt) (by dlt) (by omega) x hx
      · exact wires_lt (x := msgs') (by dlt) x hx
    · exact wires_lt (x := keys') (by dlt) x hx
  intro r _ _ _ ⟨_, _, t3, _⟩
  bstep done t4
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep six h6
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro hint _ _ _ ⟨_, ⟨_, _, _, _⟩, ihint⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, matchSalt⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro digest _ _ _ ⟨_, ⟨_, _, _, _⟩, hdigest⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, matchTx⟩
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (hcar (by wlt) (by dlt) (by dlt) (by omega))).weaken ?_
  intro e _ _ _ ⟨_, _, t5, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, t6⟩
  refine ⟨hcs, ?_⟩
  -- The order.
  have tx' : tx.v V = txAt mem := by rw [i1, h0]; rfl
  have pool' : pool.v V = poolAt mem := by rw [i2, h2]; rfl
  have asset' : V a.1.id = assetAt mem := by rw [i3.1]; show (mem (V four.id)).1 = _; rw [h4]; rfl
  let F : Filled := ⟨key.v V, com.v V, vk.v V, V u.1.id, V u.2.id, V o.1.id, V o.2.id, V w.1.id, V w.2.id, V f.1.id, V f.2.id, (V limited.id).getLsbD 0, V price.1.id, V price.2.id⟩
  have fromHeap : F = readOrder mem a0 := by
    unfold F
    have pos : V p.id = a0 := hp.trans va0
    rw [i4, i6, i8, i10.1, i10.2, i12.1, i12.2, i14.1, i14.2, i16.1, i16.2, hlim,
      maskOf_getLsbD_zero, i20.2, i22.1, i22.2]
    simp only [W.toConsPtr, i5, i7, i9, i11, i13, i15, i19, i21, pos]
    rfl
  have way : V how.id = F.how := by rw [hhow, htag, h2]; rfl
  simp only [List.map_cons, List.map_nil, vz, dwv, tx', pool', asset', m10, h0, h1, way] at q1 q3
  rw [m1, maskOf_getLsbD_zero] at m2 m7 m8
  rw [m3, maskOf_getLsbD_zero] at m5 m6
  rw [h0] at m2 m4 m7 m8
  have sw : ∀ {α : Type} (x y : α), (if decide (V w.2.id ≠ 0#64) = true then x else y) = if V w.2.id = 0#64 then y else x := fun x y => by
    by_cases h : V w.2.id = 0#64 <;> simp [h]
  have e0 : V d0.id = F.lamports := by rw [m9, m7, sw, m5, m4]; rfl
  have e1 : V d1.id = F.tokens := by rw [m8, sw, m6, m4]; rfl
  rw [e0, e1] at q3
  have enc : DW.v V ⟨price.1, price.2, zero, zero⟩ = ⟨F.lo, F.hi, 0#64, 0#64⟩ := by rw [dwv, h0]
  have em : m.v V = chain H (F.blocks (DW.v V (dwAt 6)) (poolAt mem) (assetAt mem)) ∧
      ChainIn H Q Dg.zero (F.blocks (DW.v V (dwAt 6)) (poolAt mem) (assetAt mem)) := by
    rw [qm, qbound.1, enc, q1.1]
    rw [enc, q1.1] at qbound
    unfold Filled.blocks chain
    rw [ChainIn.append, chainFrom_append]
    refine ⟨?_, q1.2, ?_⟩
    · change (if F.limited then _ else _) = _
      cases e : F.limited <;> simp only [Filled.extra, e, Bool.false_eq_true, ite_false, ite_true] <;> rfl
    · unfold Filled.extra
      split
      · exact ⟨qbound.2, trivial⟩
      · trivial
  have ey : y.v V = chain H (F.leg (txAt mem) (DW.v V (dwAt 6)) (assetAt mem)) := q3.1
  have good : F.Good H Q (DW.v V (dwAt 6)) (poolAt mem) (assetAt mem) := by
    refine ⟨by rw [h2] at r1; exact r1, r2, r3, r4, fun nz => ?_, r5, place, em.2, ⟨sg, path, by rw [← em.1]; exact sok⟩⟩
    have nz' : V w.2.id ≠ 0#64 := nz
    rw [m2, sw, ite_eq_right nz'] at r6
    exact r6
  have hq : ChainIn H Q Dg.zero (F.leg (txAt mem) (DW.v V (dwAt 6)) (assetAt mem)) := q3.2
  rw [ey] at q4
  have slip : DW.v V ⟨how, o.2, w.1, w.2⟩ = F.slip := by rw [dwv, way] <;> rfl
  rw [slip] at q5
  rw [q5.1, enc] at qboth
  have sf : fills'.v V = chainFrom H (DW.v V (dwAt 10)) F.slips ∧ ChainIn H Q (DW.v V (dwAt 10)) F.slips := by
    rw [qfills, qboth.1, q5.1]
    refine ⟨?_, q5.2, ?_⟩
    · change (if F.limited then _ else _) = _
      cases e : F.limited <;> simp only [Filled.slips, Filled.extra, e, Bool.false_eq_true, ite_false, ite_true] <;> rfl
    · unfold Filled.extra
      split
      · exact ⟨qboth.2, trivial⟩
      · trivial
  rw [q8, maskOf_getLsbD_zero] at t6
  have hcnt' : V cnt.id = V 14 := by assumption
  rw [hcnt'] at small
  have inc : (V cnt'.id).toNat = (V 14).toNat + 1 := by
    rw [q6, h1, hcnt', BitVec.toNat_add]
    unfold lim at small
    exact Nat.mod_eq_of_lt (by change (V 14).toNat + 1 < 2 ^ 64; omega)
  rw [em.1] at qm'
  have down : a1 = V n'.id + 1#64 := by
    rw [q7, hn, va1, h1]
    exact (BitVec.sub_add_cancel _ _).symm
  by_cases last : V n'.id = 0#64
  · have off : (V done.id).getLsbD 0 = true := by rw [t4, q8, maskOf_not_eq, maskOf_getLsbD_zero]; simp [last]
    have t5 := t5 (by rw [off]; rfl) rfl
    dsimp only at t5
    rw [h4] at t5
    have fin : OrdersEnd mem (acc'.v V) (fills'.v V) (V cnt'.id) (V e.id) := t5.2
    have er : V ret.id = V e.id := by rw [t6]; simp [last]
    rw [er]
    have endSalt := matchSalt (by rw [off]; rfl)
    have endTx := matchTx (by rw [off]; rfl)
    have lastKey := hdigest (by rw [off]; rfl)
    rw [qm'.1, ihint (by rw [off]; rfl), h6] at endSalt
    rw [lastKey.1, tx', pool', qk'.1] at endTx
    rw [pool', qk'.1] at lastKey
    refine ⟨[F], by simp, by simp only [List.length_singleton]; omega, by rw [down, last]; rfl,
      by rw [fromHeap]; rfl, fun x m => by rw [List.mem_singleton.1 m]; exact good,
      fun x m => by rw [List.mem_singleton.1 m]; exact hq, ⟨q4.2, trivial⟩,
      by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using sf.2,
      ⟨qm'.2, trivial⟩, endSalt.symm, ⟨qk'.2, lastKey.2, trivial⟩, endTx.symm, ?_⟩
    rw [q4.1, sf.1, q6, h1, hcnt'] at fin
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact fin
  · have on_ : (V more.id).getLsbD 0 = true := by rw [q8, maskOf_getLsbD_zero]; simp [last]
    have t3 := t3 (by rw [on_]; rfl) rfl
    dsimp only at t3
    rw [t1] at t3
    have rest : From H Q mem (V p'.id) (V n'.id) (DW.v V (dwAt 6)) (acc'.v V)
        (fills'.v V) (V cnt'.id) (msgs'.v V) (keys'.v V) (V r.id) := t3.2
    have er : V ret.id = V r.id := by rw [t6]; simp [last]
    rw [er]
    obtain ⟨l, _, size, tail, fromRows, all, legs, c1, c2, c3, saltEq, c4, txEq, fin⟩ := rest
    rw [q4.1] at c1 fin
    rw [sf.1] at c2 fin
    rw [qm'.1] at c3 saltEq
    rw [qk'.1] at c4 txEq
    refine ⟨F :: l, by simp, by rw [List.length_cons]; omega, ?_, ?_,
      List.forall_mem_cons.2 ⟨good, all⟩, List.forall_mem_cons.2 ⟨hq, legs⟩,
      ⟨q4.2, c1⟩, ChainIn.append.2 ⟨sf.2, c2⟩, ⟨qm'.2, c3⟩, saltEq,
      ⟨qk'.2, c4⟩, txEq, ?_⟩
    · rw [down, tail, List.length_cons, w64, w64, BitVec.ofNat_add]
    · rw [t2, hp, va0] at fromRows
      rw [List.length_cons, records]
      rw [fromHeap, ← fromRows]
    rw [List.flatMap_cons, chainFrom_append]
    have count : V 14 + w64 (F :: l).length = V cnt'.id + w64 l.length := by
      rw [q6, h1, hcnt', List.length_cons, Nat.add_comm l.length 1]
      simp only [w64, BitVec.ofNat_add, BitVec.add_assoc]
    rw [count]
    exact fin

set_option maxHeartbeats 1200000 in
theorem entry_region (hs : IsComp H Q sponge) : RegionSatisfiesContract book sponge (contracts H Q) entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ entryProg (fun r _ _ => cs.length = 8 ∧ AtEntry H Q mem (dgAt cs 4) (dgAt cs 0) (V r.id))
  rw [← ha, ← hi]
  unfold entryProg
  dsimp only
  bstep zero h0
  bstep three h3
  bstep four h4
  bstep five h5
  bstep six h6
  bstep eight h8
  bstep tag ht
  bstep a va
  bstep pn vp
  bstep _nz nz
  bstep _ptr ptr
  bstep _pos pos
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, bound⟩
  have bound := bound rfl
  bfrag readD_bwp (by wlt) with hint vhin
  bfrag hashD_bwp hs (by dlt) (by dlt) with msgs vm
  bfrag hashD_bwp hs (by dlt) (by dlt) with seed vs
  bfrag hashD_bwp hs (by dlt) (by dlt) with keys vk
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((((h|h)|h)|rfl)|h)|h
    · exact wires_lt (x := dwAt 2) (by dlt) w h
    · exact wires_lt (x := dwAt 6) (by dlt) w h
    · exact wires_lt (x := ⟨zero, zero, zero, zero⟩) (by dlt) w h
    · wlt
    · exact wires_lt (x := msgs) (by dlt) w h
    · exact wires_lt (x := keys) (by dlt) w h
  intro r _ _ _ ⟨_, _, c, _⟩
  have c := c rfl rfl
  dsimp only at c
  rw [h3] at c
  have z := dw0 h0
  have run : From H Q mem (V pn.1.id) (V pn.2.id) (DW.v V (dwAt 6)) (DW.v V (dwAt 2))
      (DW.v V ⟨zero, zero, zero, zero⟩) (V zero.id) (msgs.v V) (keys.v V) (V r.id) := c.2
  have assetEq : V a.1.id = assetAt mem := by rw [va.1]; show (mem (V four.id)).1 = _; rw [h4]; rfl
  have seqEq : V a.2.id = seqAt mem := by rw [va.2]; show (mem (V four.id)).2 = _; rw [h4]; rfl
  have numEq : V pn.2.id = (mem 5#64).2 := by rw [vp.2]; show (mem (V five.id)).2 = _; rw [h5]
  have saltEq : hint.v V = saltAt mem := by rw [vhin, h6]; rfl
  rw [h0, assetEq] at nz
  rw [h8] at ptr bound
  rw [z, h0, ptr] at run
  obtain ⟨l, ne, size, count, rows, good, legs, c1, c2, c3, salt, c4, tx, after, words⟩ := run
  have small : l.length < 2^64 := by unfold lim at size; omega
  rw [count, w64_toNat small] at bound
  have le : l.length ≤ 8 := bound
  have at_ : ordersAt mem = l := by
    unfold ordersAt
    rw [← numEq, count, w64_toNat small, Nat.min_eq_left le]
    exact rows.symm
  have headEq : DW.v V ⟨a.2, tag, pn.2, zero⟩ = header (seqAt mem) (w64 l.length) := by
    rw [dwv, seqEq, ht, count, h0]; rfl
  rw [z, headEq] at vm
  rw [saltEq, z] at vs
  rw [z, vs.1] at vk
  rw [vm.1] at c3 salt
  rw [vk.1] at c4 tx
  rw [BitVec.zero_add] at words
  refine ⟨hcs, ?_⟩
  unfold AtEntry
  rw [at_]
  refine ⟨fun e => by rw [e] at nz; exact Nat.lt_irrefl _ nz, ne, le, good, legs, c1, after,
    c2, words, ?_, ?_, vs.2, ⟨vk.2, c4⟩, tx⟩
  · simp only [saltBlocks, ids, List.length_map]
    exact ⟨vm.2, c3⟩
  · simp only [saltBlocks, ids, List.length_map]
    exact salt

theorem anchors : checkBookAnchors book 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem regions (hs : IsComp H Q sponge) :
    ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H Q) s := by
  intro s m
  simp only [book, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact entry_region hs
  · exact shared (.inl (by decide +kernel)) (by decide +kernel)
      (step_region_here (.inl (by decide +kernel)) (by decide +kernel) (climb_region hs))
  · exact shared (.inr (.inl (by decide +kernel))) (by decide +kernel)
      (step_region_here (.inr (by decide +kernel)) (by decide +kernel) (sig_region hs))
  · exact order_region hs
  · exact shared (.inr (.inr (by decide +kernel))) (by decide +kernel) signedEnd_region

theorem semantics (hs : IsComp H Q sponge) {mem : Heap} {rec : SRec}
    (sem : BookSem book mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    AtEntry H Q mem (dgAt rec.carry 4) (dgAt rec.carry 0) rec.ret :=
  (prove_sembook_sound book 0 anchors sponge (contracts H Q) (regions hs) mem rec sem entry ok).2

#assert_std_axioms Receipt.orders Receipt.agree order_region entry_region regions semantics

end PanZk.Zkvm.SolanaSquared.Book.OrderReceipt
