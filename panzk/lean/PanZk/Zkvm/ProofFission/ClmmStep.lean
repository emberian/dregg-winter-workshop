-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmLane

/-! # A lane of the pool's book is a step of its walk -/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

/-- What a lane leaves of an order that ends in it: the reserves `pool'` and the place `spot'`, which are the ones before unless `ok`. -/
theorem ended {t : Terms} (ht : t.Ok) {p sp pool' sp' cur : Dg} {ts : List Dg} {o : ClmmOrder} {used gross g : Nat} {paid : Word}
    {new : Spot} {fin ok : Bool} (hp : (clmmOf p sp ts).Ok)
    (w : walk (ticksOf ts) o.sell o.limit (room (ticksOf ts).length o.sell (spotOf cur).tick) (spotOf cur) (netOf t o - used) gross =
      if fin then some (new, g) else none)
    (hn : fin = true → Placed (ticksOf ts) new)
    (eok : ok = (fin && decide ((swapped t (poolOf p) o.sell o.amount g o.least).2 ≠ 0)))
    (epool : poolOf pool' = if ok then (swapped t (poolOf p) o.sell o.amount g o.least).1 else poolOf p)
    (espot : spotOf sp' = if ok then new else spotOf sp)
    (epaid : paid.toNat = if ok then (swapped t (poolOf p) o.sell o.amount g o.least).2 else 0) :
    resumed t (clmmOf p sp ts) o (spotOf cur) used gross = (clmmOf pool' sp' ts, paid.toNat) ∧ (clmmOf pool' sp' ts).Ok := by
  have w : walk (clmmOf p sp ts).ticks o.sell o.limit (room (clmmOf p sp ts).ticks.length o.sell (spotOf cur).tick) (spotOf cur)
      (netOf t o - used) gross = if fin then some (new, g) else none := w
  unfold resumed
  rw [w]
  cases fin with
  | false =>
    simp only [Bool.false_and] at eok
    subst eok
    simp only [Bool.false_eq_true, ite_false] at epool espot epaid ⊢
    have e : clmmOf pool' sp' ts = clmmOf p sp ts := by unfold clmmOf; rw [epool, espot]
    rw [e, epaid]
    exact ⟨rfl, hp⟩
  | true =>
    simp only [Bool.true_and] at eok
    simp only [ite_true, finish]
    have hr : (clmmOf p sp ts).reserves = poolOf p := rfl
    rw [hr]
    generalize hs : swapped t (poolOf p) o.sell o.amount g o.least = r at *
    by_cases z : r.2 = 0
    · simp only [z, ne_eq, not_true_eq_false, decide_false] at eok
      subst eok
      simp only [Bool.false_eq_true, ite_false] at epool espot epaid
      have e : clmmOf pool' sp' ts = clmmOf p sp ts := by unfold clmmOf; rw [epool, espot]
      rw [ite_eq_left z, e, epaid]
      exact ⟨rfl, hp⟩
    · simp only [z, ne_eq, not_false_eq_true, decide_true] at eok
      subst eok
      simp only [ite_true] at epool espot epaid
      rw [ite_eq_right z, epaid]
      have e : clmmOf pool' sp' ts = ⟨r.1, new, ticksOf ts⟩ := by unfold clmmOf; rw [epool, espot]
      rw [e]
      refine ⟨rfl, ?_, hp.rise, hn rfl⟩
      have := (swapped_spec ht (poolOf p) o.sell o.amount g o.least).2.2.1 hp.reserves
      rwa [hs] at this

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- An order on its way past a tick is the order still. -/
theorem goes_on {mem : Heap} {t : Terms} {p sp cur cur' : Dg} {ts : List Dg} {op : Word} {used gross used' gross' : Nat}
    (w : walk (ticksOf ts) (orderAt mem op).sell (orderAt mem op).limit (room (ticksOf ts).length (orderAt mem op).sell (spotOf cur).tick)
        (spotOf cur) (netOf t (orderAt mem op) - used) gross =
      walk (ticksOf ts) (orderAt mem op).sell (orderAt mem op).limit (room (ticksOf ts).length (orderAt mem op).sell (spotOf cur').tick)
        (spotOf cur') (netOf t (orderAt mem op) - used') gross') :
    resumed t (clmmOf p sp ts) (orderAt mem op) (spotOf cur) used gross = resumed t (clmmOf p sp ts) (orderAt mem op) (spotOf cur') used' gross' := by
  unfold resumed
  exact congrArg _ w

set_option maxHeartbeats 2000000 in
/-- **`clmm_step` meets its contract**: a lane's checks have one solution, which is the walk's next step, with the pool's fees and the
drop of an order that is not filled. -/
theorem clmm_fission_step_sound (hs : IsComp H Q sponge) :
    RegionSatisfiesContract clmmFissionBook sponge (clmmContracts H Q) stepSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have c0 : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have c1 : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have c2 : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have c3 : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  have c4 : DW.v V (dwAt 18) = dgAt cs 16 := Dg.ext (hvc 16 (by decide)) (hvc 17 (by decide)) (hvc 18 (by decide)) (hvc 19 (by decide))
  have c5 : DW.v V (dwAt 22) = dgAt cs 20 := Dg.ext (hvc 20 (by decide)) (hvc 21 (by decide)) (hvc 22 (by decide)) (hvc 23 (by decide))
  have k24 : V 26 = cs.getD 24 0#64 := hvc 24 (by decide)
  have k25 : V 27 = cs.getD 25 0#64 := hvc 25 (by decide)
  have k26 : V 28 = cs.getD 26 0#64 := hvc 26 (by decide)
  have k27 : V 29 = cs.getD 27 0#64 := hvc 27 (by decide)
  have k28 : V 30 = cs.getD 28 0#64 := hvc 28 (by decide)
  have k29 : V 31 = cs.getD 29 0#64 := hvc 29 (by decide)
  have k30 : V 32 = cs.getD 30 0#64 := hvc 30 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ stepProg (fun r _ _ =>
    Orders H Q mem (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (dgAt cs 12) (dgAt cs 16) (dgAt cs 20) (cs.getD 24 0#64)
      (cs.getD 25 0#64) (cs.getD 26 0#64) (cs.getD 27 0#64) (cs.getD 28 0#64) (cs.getD 29 0#64) (cs.getD 30 0#64) (V r.id))
  rw [← c0, ← c1, ← c2, ← c3, ← c4, ← c5, ← k24, ← k25, ← k26, ← k27, ← k28, ← k29, ← k30]
  clear c0 c1 c2 c3 c4 c5 k24 k25 k26 k27 k28 k29 k30
  refine ⟨fun hlen hg hgv hAg hSt hLog => ?_⟩
  intro ts hrd hlast hlen_ okp okt pl hused hgross
  revert hlen hg hgv hAg hSt hLog
  suffices h : SemBWP mem sponge (ContractCallOk (clmmContracts H Q) mem) V ⟨2 + 31⟩ true (3 + 31) es₁ stepProg (fun r _ _ =>
      ∃ (k : Slip) (ks : List Slip) (q sq : Dg), k.Canon ∧ orderOf k = orderAt mem (V 31) ∧
      (resumed (termsOf (DW.v V (dwAt 14))) (clmmOf (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) ts) (orderAt mem (V 31)) (spotOf (DW.v V (dwAt 10)))
        (V 26).toNat (V 27).toNat).2 = paidOf k ∧
      (∀ ht : (termsOf (DW.v V (dwAt 14))).Ok, (clmm (termsOf (DW.v V (dwAt 14))) ht).Took orderOf paidOf
        (resumed (termsOf (DW.v V (dwAt 14))) (clmmOf (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) ts) (orderAt mem (V 31)) (spotOf (DW.v V (dwAt 10)))
          (V 26).toNat (V 27).toNat).1 ks (clmmOf q sq ts)) ∧
      ChainIn H Q (DW.v V (dwAt 18)) (flat (k :: ks)) ∧ End H Q mem q sq (DW.v V (dwAt 22)) (chainFrom H (DW.v V (dwAt 18)) (flat (k :: ks)))
        (V 28) (V 29) (V 30 + w64 (k :: ks).length) (V r.id)) from
    fun a b c d e f => h.hold a b c d e f
  unfold stepProg
  dsimp only
  bstep s g0
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, _⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro used _ _ _ ⟨_, _, _, _, v26⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro gross _ _ _ ⟨_, _, _, _, v27⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s0 _ _ _ ⟨_, _, _, _, v28⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s1 _ _ _ ⟨_, _, _, _, v29⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, v30⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro op _ _ _ ⟨_, _, _, _, v31⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro last _ _ _ ⟨_, _, _, _, v32⟩
  have v26 : V used.id = V 26 := v26
  have v27 : V gross.id = V 27 := v27
  have v28 : V s0.id = V 28 := v28
  have v29 : V s1.id = V 29 := v29
  have v30 : V cnt.id = V 30 := v30
  have v31 : V op.id = V 31 := v31
  have v32 : V last.id = V 32 := v32
  bstep zero k0
  bstep one k1
  bstep d k2
  bstep limit k3
  refine (orderM_bwp (V := V) k3 (by wlt) (by wlt)).step ?_
  intro w _ _ _ ⟨_, ⟨ho, ⟨_, _⟩, _, _⟩, small, e0, e2, oat⟩
  try dsimp only
  have ⟨_, _, _, _⟩ := ho
  rw [v31] at oat
  generalize hsb : (V w.1.a.id).getLsbD 0 = sb at *
  generalize hlb : (V w.1.a.id >>> 1).getLsbD 0 = lb at *
  refine (feeInM_bwp k2 e0 (by wlt) (by wlt) (by dlt) (by wlt) (by wlt) okt).step ?_
  intro i _ _ _ ⟨_, ⟨_, _⟩, i1, i2, i3⟩
  bstep rem e3
  have net_ : netOf (termsOf (DW.v V (dwAt 14))) (orderAt mem (V 31)) = (V i.2.id).toNat := by
    rw [oat, i2, i1]; rfl
  rw [net_] at hused
  have rem_ : (V rem.id).toNat = (V i.2.id).toNat - (V 26).toNat := by rw [e3, v26]; exact sub_word hused
  refine (reachM_bwp (V := V) (ts := ts) k0 k1 k3 e0 e2 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) hrd hlen_ (by rw [v32]; exact hlast) okp.rise pl).step ?_
  intro mv _ _ _ ⟨_, ⟨_, _, _, hnew, _⟩, lv, new, p1, p2, W⟩
  bstep used₁ e8
  bstep gross₁ e9
  bstep u₃ glim
  bstep rz e10
  bstep dead e13
  bstep fin e14
  bstep done e15
  have fit := W.fits
  have amlt : (V w.1.b.id).toNat < 4611686018427387904 := small
  have outlt : (V mv.2.1.id).toNat < 4611686018427387904 := W.out
  have grlt : (V 27).toNat < 4611686018427387904 := hgross
  have used_ : (V used₁.id).toNat = (V 26).toNat + (V mv.1.id).toNat := by rw [e8, v26]; exact add_word (by omega)
  have gross_ : (V gross₁.id).toNat = (V 27).toNat + (V mv.2.1.id).toNat := by rw [e9, v27]; exact add_word (by omega)
  rw [k3] at glim
  have glim : (V gross₁.id).toNat < lim := glim
  rw [p1, mask_not] at e13
  rw [e10, p1, maskOf_and_val'] at e14
  rw [e10, e13, maskOf_or_val] at e15
  have rz_ : decide (V mv.1.id = V rem.id) = decide ((V mv.1.id).toNat = (V rem.id).toNat) := by rw [decide_eq_decide, BitVec.toNat_inj]
  rw [rz_] at e14 e15
  generalize hrb : decide ((V mv.1.id).toNat = (V rem.id).toNat) = rb at *
  refine (settleM_bwp (V := V) (m := w.1.b) k0 k2 k3 e0 e14 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) okt okp.reserves small i1 i2 i3).step ?_
  intro r _ _ _ ⟨_, ⟨hr, _, _⟩, r1, r2, r3⟩
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro spot' _ _ _ ⟨_, hsp, e16⟩
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro cur' _ _ _ ⟨_, hcu, e17⟩
  bstep used' e18
  bstep gross' e19
  refine (slipM_bwp hs e15 e2 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)).step ?_
  intro acc' _ _ _ ⟨_, hac, a1, a2⟩
  bstep k e20
  bstep cnt' e21
  bstep n' e22
  bstep op₂ e23
  bstep op' e24
  bstep onWay e25
  bstep left e26
  bstep more e27
  rw [e25, e26, e15, mask_not, maskOf_or_val] at e27
  rw [e15, maskOf_getLsbD_zero] at e17 e18 e19 e20 e24
  rw [r1, maskOf_getLsbD_zero] at e16
  have ⟨_, _, _, _⟩ := hr
  have ⟨_, _, _, _⟩ := hsp
  have ⟨_, _, _, _⟩ := hcu
  have ⟨_, _, _, _⟩ := hac
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep two_ e28
  bstep s' e29
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro next _ _ _ ⟨_, _, e30, _⟩
  bstep ends e31
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep three e32
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try dsimp only) <;> omega
  intro last_ _ _ _ ⟨_, _, e33, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, e34⟩
  rw [e27, maskOf_getLsbD_zero] at e34
  rw [Bool.true_and, e27, maskOf_getLsbD_zero] at e30
  rw [Bool.true_and, e31, e27, mask_not, maskOf_getLsbD_zero] at e33
  rw [e34]
  rw [k0] at e18 e19
  rw [k0, k1] at e20
  rw [show V cnt.id = V 30 by assumption] at e21
  -- What the next lane's contract says, and the last region's.
  have next_ : (!(rb || !lv) || decide (V n'.id ≠ 0#64)) = true → Orders H Q mem (r.1.v V) (spot'.v V) (cur'.v V) (DW.v V (dwAt 14)) (acc'.v V)
      (DW.v V (dwAt 22)) (V used'.id) (V gross'.id) (V 28) (V 29) (V cnt'.id) (V op'.id) (V 32) (V next.id) := by
    intro h
    have c := e30 h rfl
    dsimp only at c
    rw [e28] at c
    rw [← v28, ← v29, ← v32]
    exact c
  have fin_ : (!(!(rb || !lv) || decide (V n'.id ≠ 0#64))) = true → End H Q mem (r.1.v V) (spot'.v V) (DW.v V (dwAt 22)) (acc'.v V)
      (V 28) (V 29) (V cnt'.id) (V last_.id) := by
    intro h
    have c := e33 h rfl
    dsimp only at c
    rw [e32] at c
    rw [← v28, ← v29]
    exact c
  clear e30 e33
  have W' : walk (ticksOf ts) (orderAt mem (V 31)).sell (orderAt mem (V 31)).limit
      (room (ticksOf ts).length (orderAt mem (V 31)).sell (spotOf (DW.v V (dwAt 10))).tick) (spotOf (DW.v V (dwAt 10)))
      (netOf (termsOf (DW.v V (dwAt 14))) (orderAt mem (V 31)) - (V 26).toNat) (V 27).toNat =
      if lv then
        if (V mv.1.id).toNat = (V rem.id).toNat then some (new, (V gross₁.id).toNat)
        else walk (ticksOf ts) sb (if lb then some (two (V w.2.1.1.id) (V w.2.1.2.id)) else none) (room (ticksOf ts).length sb new.tick) new
          ((V rem.id).toNat - (V mv.1.id).toNat) (V gross₁.id).toNat
      else none := by
    rw [net_, ← rem_, oat, gross_]; exact W.walks _
  by_cases hd : (rb || !lv) = true
  · -- The order ends here.
    rw [hd] at next_ fin_ a2 a1
    have a2 := a2 rfl
    rw [hd, ite_eq_left rfl] at e17 e18 e19 e20 e24
    have key := ended (cur := DW.v V (dwAt 10)) (sp := DW.v V (dwAt 6)) (pool' := r.1.v V) (sp' := spot'.v V) (paid := V r.2.1.id)
      (o := orderAt mem (V 31)) (used := (V 26).toNat) (gross := (V 27).toNat) (g := (V gross₁.id).toNat) (fin := rb && lv)
      (ok := rb && lv && decide ((swapped (termsOf (DW.v V (dwAt 14))) (poolOf (DW.v V (dwAt 2))) sb (V w.1.b.id).toNat (V gross₁.id).toNat
        (V w.1.c.id).toNat).2 ≠ 0))
      (new := new) okt okp
      (by
        rw [W']
        cases rb <;> cases lv <;> simp at hd hrb ⊢
        simp [hrb])
      (fun h => W.placed (by cases rb <;> cases lv <;> simp at h ⊢))
      (by rw [oat]) (by rw [oat]; exact r2)
      (by
        rw [e16]
        split
        · rename_i h
          exact p2 (by cases rb <;> cases lv <;> simp at h ⊢)
        · rfl)
      (by rw [oat]; exact r3)
    obtain ⟨res, okq⟩ := key
    rw [res]
    have cn : V cnt'.id = V 30 + 1#64 := by rw [e21, e20]
    let sl : Slip := ⟨⟨V w.1.a.id, V w.1.b.id, V w.1.c.id, V r.2.1.id⟩, if lb then ⟨V w.2.1.1.id, V w.2.1.2.id, V zero.id, V zero.id⟩ else Dg.zero⟩
    have twos : sl.two = lb := hlb
    have canon : sl.Canon := fun h => by rw [twos] at h; show (if lb = true then _ else _) = _; rw [h]; rfl
    have osl : orderOf sl = orderAt mem (V 31) := by
      rw [oat]
      show (⟨(V w.1.a.id).getLsbD 0, _, _, if sl.two then some (two sl.y.a sl.y.b) else none⟩ : ClmmOrder) = _
      rw [hsb, twos]
      cases lb <;> rfl
    have blk : sl.blocks = if lb then [⟨V w.1.a.id, V w.1.b.id, V w.1.c.id, V r.2.1.id⟩, ⟨V w.2.1.1.id, V w.2.1.2.id, V zero.id, V zero.id⟩]
        else [⟨V w.1.a.id, V w.1.b.id, V w.1.c.id, V r.2.1.id⟩] := by
      unfold Slip.blocks; rw [twos]; cases lb <;> rfl
    have a2 : acc'.v V = chainFrom H (DW.v V (dwAt 18)) sl.blocks ∧ ChainIn H Q (DW.v V (dwAt 18)) sl.blocks := by rw [blk]; exact a2
    by_cases z : V n'.id = 0#64
    · have f := fin_ (by simp [z])
      rw [a2.1, cn] at f
      refine ⟨sl, [], _, _, canon, osl, rfl, fun _ => rfl, ?_, ?_⟩
      · rw [flat_cons]; exact ChainIn.append.2 ⟨a2.2, trivial⟩
      · rw [flat_cons, chainFrom_append]
        simp only [hd, z, ne_eq, not_true_eq_false, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
        exact f
    · have c := next_ (by simp [z]) ts hrd hlast hlen_ okq okt (by rw [e17]; exact okq.placed) (by rw [e18]; exact Nat.zero_le _)
        (by rw [e19]; decide)
      obtain ⟨k', ks, q, sq, ck, ok_, pk, tk_, ch, en⟩ := c
      rw [e17, e18, e19] at pk tk_
      have idle : resumed (termsOf (DW.v V (dwAt 14))) (clmmOf (r.1.v V) (spot'.v V) ts) (orderAt mem (V op'.id)) (spotOf (spot'.v V))
          (0#64 : Word).toNat (0#64 : Word).toNat = fill (termsOf (DW.v V (dwAt 14))) (clmmOf (r.1.v V) (spot'.v V) ts) (orderAt mem (V op'.id)) :=
        resumed_idle _ (clmmOf (r.1.v V) (spot'.v V) ts) _
      rw [idle, ← ok_] at pk tk_
      refine ⟨sl, k' :: ks, q, sq, canon, osl, rfl, fun ht => ⟨ck, pk, tk_ ht⟩, ?_, ?_⟩
      · rw [flat_cons]
        refine ChainIn.append.2 ⟨a2.2, ?_⟩
        rw [← a2.1]; exact ch
      · rw [flat_cons, chainFrom_append, ← a2.1]
        simp only [z, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.or_true, ite_true]
        have : V 30 + 1#64 + w64 (k' :: ks).length = V 30 + w64 (sl :: k' :: ks).length := by
          rw [show (sl :: k' :: ks).length = (k' :: ks).length + 1 from rfl, w64, w64, BitVec.ofNat_add, BitVec.add_assoc,
            BitVec.add_comm (1#64)]
        rw [cn, this] at en
        exact en
  · -- It goes on past a tick.
    have hd : (rb || !lv) = false := by simpa using hd
    obtain ⟨hr0, hl1⟩ : rb = false ∧ lv = true := by cases rb <;> cases lv <;> simp at hd ⊢
    subst hr0 hl1
    have a1 := a1 rfl
    simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ite_false] at e17 e18 e19 e20 e24
    simp only [Bool.false_and, Bool.false_eq_true, ite_false] at r2 e16
    have new_ : spotOf (cur'.v V) = new := by rw [e17]; exact p2 rfl
    have ne : ¬ (V mv.1.id).toNat = (V rem.id).toNat := of_decide_eq_false hrb
    have pool_ : clmmOf (r.1.v V) (spot'.v V) ts = clmmOf (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) ts := by unfold clmmOf; rw [r2, e16]
    have c := next_ rfl ts hrd hlast hlen_ (by rw [pool_]; exact okp) okt (by rw [new_]; exact W.placed rfl)
      (by rw [e18, e24, v31, net_, used_]; omega) (by rw [e19]; exact glim)
    have cn : V cnt'.id = V 30 := by rw [e21, e20]; exact BitVec.add_zero _
    rw [pool_, e18, e19, e24, v31, a1, cn] at c
    have same := goes_on (p := DW.v V (dwAt 2)) (sp := DW.v V (dwAt 6)) (cur := DW.v V (dwAt 10)) (cur' := cur'.v V) (ts := ts) (mem := mem)
      (op := V 31) (t := termsOf (DW.v V (dwAt 14))) (used := (V 26).toNat) (gross := (V 27).toNat) (used' := (V used₁.id).toNat)
      (gross' := (V gross₁.id).toNat) (by
        rw [W']
        simp only [ne, ite_true, ite_false]
        rw [net_, used_, new_, oat, rem_, Nat.sub_sub])
    rw [same]
    simp only [Bool.false_or, Bool.not_true, Bool.not_false, Bool.true_or, ite_true]
    exact c

#assert_std_axioms ended goes_on clmm_fission_step_sound

end PanZk.Zkvm.ProofFission.Clmm
