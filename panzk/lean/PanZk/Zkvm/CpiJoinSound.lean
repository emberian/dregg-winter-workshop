-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CpiJoin
import PanZk.Zkvm.SolanaSquaredFoldSound

/-! # What the two child calls of an accepted CPI join establish

This is about a successful entry record of the actual emitted book, with
the call records in the same book and heap. As for the fold, extracting
executions from the child proofs is separate from the book semantics. -/
namespace PanZk.Zkvm.SolanaSquared.CpiJoin
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream)

set_option autoImplicit false
set_option maxRecDepth 1500
set_option maxHeartbeats 3000000
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem blocksM_bwp (k : Nat) {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge C V g true n es (blocksM p k) (fun ds m _ =>
      n ≤ m ∧ (∀ d ∈ ds, d.Lt m) ∧ ds.map (DW.v V) = blocksAt mem (V p.id) k) := by
  induction k generalizing n es p with
  | zero => exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simp, rfl⟩
  | succ k ih =>
    unfold blocksM
    bfrag readD_bwp hp with d hd
    bstep q hq
    refine SemBWP.step (ih (by wlt)) ?_
    intro ds m _ l ⟨_, hds, e⟩
    exact .pure fun _ _ _ => ⟨by omega, List.forall_mem_cons.mpr ⟨by dlt, hds⟩,
      by simp only [List.map_cons, blocksAt, e, hq, hd]⟩

theorem spine_succ (mem : Heap) (p : Word) (i : Nat) :
    spinePtr mem p (i + 1) = spinePtr mem (mem p).2 i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun q => (mem q).2) ih

theorem copyM_bwp (k i : Nat) {rv hid z : W .u64} (hr : rv.id < n) (hh : hid.id < n) (hz : z.id < n) :
    SemBWP mem sponge C V g true n es (copyM rv hid z i k) (fun ret m _ =>
      n ≤ m ∧ ret.id < m ∧ ∀ j < k,
        spineWord mem (V ret.id) j = heapStream mem (V rv.id) (nameWords + outsAt + (i + j)) ∧
        spineWord mem (V ret.id) j = heapStream mem (V hid.id) (nameWords + 8 + (i + j))) := by
  induction k generalizing i n es with
  | zero => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hz, by simp⟩
  | succ k ih =>
    unfold copyM
    bfrag wordM_bwp hr _ with w hw
    bfrag wordM_bwp (by omega) _ with u hu
    bstep check he
    bfrag ih _ (by omega) (by omega) (by omega) with tail ht
    bstep cell hc
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun j hj => ?_⟩
    cases j with
    | zero => simp only [W.fromConsPtr, spineWord, spinePtr, hc, Nat.add_zero]; exact ⟨hw, he.trans hu⟩
    | succ j =>
      simp only [W.fromConsPtr, spineWord, spine_succ, hc]
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact ht j (by omega)

def Routed (H : Comp) (Q : Asked) (route : Word) (peer salt key tx : Dg) (left right : List Dg) : Prop :=
  route.toNat < 3 ∧ (route ≠ 0#64 →
    let pair := if route = 1#64 then [key, peer] else [peer, key]
    let blocks := H salt Dg.zero :: (left ++ pair ++ right)
    key ≠ peer ∧ Q salt Dg.zero ∧ chain H blocks = tx ∧ ChainIn H Q Dg.zero blocks)

theorem routeM_bwp (hs : IsComp H Q sponge) {zero route : W .u64} {peer salt key tx : DW} {left right : List DW}
    (hz : zero.id < n) (zv : V zero.id = 0#64) (hr : route.id < n) (hp : peer.Lt n) (hsalt : salt.Lt n)
    (hk : key.Lt n) (ht : tx.Lt n) (hl : ∀ d ∈ left, d.Lt n) (hu : ∀ d ∈ right, d.Lt n) :
    SemBWP mem sponge C V g true n es (routeM zero route peer salt key tx left right)
      (fun _ m _ => n ≤ m ∧ Routed H Q (V route.id) (peer.v V) (salt.v V) (key.v V) (tx.v V)
        (left.map (DW.v V)) (right.map (DW.v V))) := by
  unfold routeM
  bstep three h3
  bstep check hlt
  bstep active ha
  bfrag eqDM_bwp (by dlt) (by dlt) with eq he
  bstep both hb
  bstep neq hn
  bstep guard hg
  bstep one h1
  bstep first hf
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with a hA
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with b hB
  bfrag hashD_bwp hs (by dlt) (by dlt) with init hi
  refine SemBWP.step (chainM_bwp hs _ (by dlt) ?_) ?_
  · refine List.forall_mem_cons.mpr ⟨by dlt, ?_⟩
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact (hl d h).mono (by omega)
    rcases List.mem_cons.mp h with rfl | h
    · exact by dlt
    rcases List.mem_cons.mp h with rfl | h
    · exact by dlt
    exact (hu d h).mono (by omega)
  intro computed _ _ _ ⟨_, _, h⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with expected hx
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, heq⟩
  rw [h3] at hlt
  refine ⟨by omega, hlt, fun activeRoute => ?_⟩
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, zv]; rfl
  rw [hn, hb, ha, he, SemVmRefine.maskOf_and, maskOf_not_eq, maskOf_getLsbD_zero] at hg
  have diff : key.v V ≠ peer.v V := by simpa [activeRoute] using hg
  have ee := heq rfl
  rw [hx, ha, maskOf_getLsbD_zero, decide_eq_true activeRoute, ite_eq_left rfl] at ee
  obtain ⟨hc, hq⟩ := h rfl
  rw [hf, h1, maskOf_getLsbD_zero] at hA hB
  rw [z] at hi
  simp only [z, List.map_cons, List.map_append, hi.1, hA, hB] at hc hq
  refine ⟨diff, hi.2, ?_, ?_⟩ <;> by_cases e : V route.id = 1#64
  · simpa [chain, e] using hc.symm.trans ee
  · simpa [chain, e] using hc.symm.trans ee
  · simpa [e] using hq
  · simpa [e] using hq


def Paid (H : Comp) (Q : Asked) (others : Nat) (seed : Dg) (route asset cash amount : Word) (salt : Dg) : Prop :=
  if others = 0 then
    let d : Dg := ⟨0x5353515041593031#64, asset, if route = 1#64 then cash else 0#64 - cash,
      if route = 1#64 then amount else 0#64 - amount⟩
    salt = H seed d ∧ Q seed d
  else cash = 0#64 ∧ salt = seed

/-- Two complementary, two-leg invocations for the same transaction
cannot divert the caller's debit to a fee. Either both participants and
the asset agree and both gains are opposite, or the ledger hash broke. -/
theorem routed_pair_payment (nb : ¬ Book.Broken H Q)
    {u v seed₁ seed₂ salt₁ salt₂ tx k₁ k₂ : Dg} {a b cash₁ cash₂ amount₁ amount₂ : Word}
    (p : Paid H Q 0 seed₁ 1#64 a cash₁ amount₁ salt₁)
    (q : Paid H Q 0 seed₂ 2#64 b cash₂ amount₂ salt₂)
    (ca : Routed H Q 1#64 u salt₁ k₁ tx [] [])
    (cb : Routed H Q 2#64 v salt₂ k₂ tx [] []) :
    k₁ = v ∧ u = k₂ ∧ a = b ∧ cash₁ = 0#64 - cash₂ ∧ amount₁ = 0#64 - amount₂ := by
  have x := ca.2 (by decide)
  have y := cb.2 (by decide)
  simp only [show (2#64 : Word) ≠ 1#64 by decide, ↓reduceIte, List.nil_append, List.append_nil] at x y
  obtain ⟨_, qs, ex, ix⟩ := x
  obtain ⟨_, qt, ey, iy⟩ := y
  have eq := chain_inj nb 3 (by exact Nat.le_refl 3) ix iy (ex.trans ey.symm)
  simp only [List.cons.injEq] at eq
  have same := (block_inj nb qs qt eq.1).1
  simp only [Paid, show (2#64 : Word) ≠ 1#64 by decide, ↓reduceIte] at p q
  have d := (block_inj nb p.2 q.2 (p.1.symm.trans (same.trans q.1))).2
  exact ⟨eq.2.1, eq.2.2.1, congrArg Dg.b d, congrArg Dg.c d, congrArg Dg.d d⟩

theorem paymentM_bwp (hs : IsComp H Q sponge) (others : Nat) {seed : DW} {zero route asset cash amount : W .u64}
    (hseed : seed.Lt n) (hz : zero.id < n) (zv : V zero.id = 0#64) (hr : route.id < n) (ha : asset.id < n)
    (hc : cash.id < n) (hm : amount.id < n) :
    SemBWP mem sponge C V g true n es (paymentM others seed zero route asset cash amount) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ Paid H Q others (seed.v V) (V route.id) (V asset.id) (V cash.id) (V amount.id) (o.v V)) := by
  unfold paymentM
  split
  next h =>
    bstep tag htag
    bstep one h1
    bstep first hf
    bstep nc hnc
    bstep na hna
    bstep c hC
    bstep a hA
    refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, hv⟩
    refine ⟨by omega, ho, ?_⟩
    simpa only [Paid, h, ↓reduceIte, DW.v, htag, hC, hA, hnc, hna, hf, h1, zv, maskOf_getLsbD_zero,
      decide_eq_true_eq] using hv rfl
  next h =>
    bstep check e
    exact .pure fun _ _ _ => ⟨by omega, by dlt, by unfold Paid; rw [ite_eq_right h]; exact ⟨e.trans zv, rfl⟩⟩

structure Checked (C : SRec → Prop) (mem : Heap) (base : Word) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  run : ∃ f f', C ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩

def stated (mem : Heap) (base : Word) :=
  heapStream mem (base + (mem (base + 4#64)).2)

def joinedTerms (mem : Heap) (left right : List Dg) (rv hid : Nat → Word) : List Dg :=
  ⟨0x5353514350493031#64, (mem 1#64).1, (mem 1#64).2, 0#64⟩ :: recAt mem 2#64 ::
    dgS rv 0 :: dgS rv (nameWords + instAt) :: dgS hid 0 :: (left ++ right)

structure Joined (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (before after : Nat) (pre terms : Dg) (ret : Word) : Prop where
  guest : Checked C mem (mem 0#64).1
  policy : Checked C mem (mem 0#64).2
  agrees :
    let rv := stated mem (mem 0#64).1
    let hid := stated mem (mem 0#64).2
    let post := recAt mem (mem ret).1
    let left := blocksAt mem 6#64 before
    let right := blocksAt mem (BitVec.ofNat 64 (6 + 2 * before)) after
    let blocks := joinedTerms mem left right rv hid
    chain H blocks = terms ∧ ChainIn H Q Dg.zero blocks ∧
    rv (nameWords + 10) = 0#64 ∧
    dgS rv (nameWords + preAt) = pre ∧ dgS rv (nameWords + settledAt) = post ∧
    dgS hid nameWords = pre ∧ dgS hid (nameWords + 4) = post ∧ dgS hid (nameWords + 25) = terms ∧
    (∃ salt, Paid H Q (before + after) (recAt mem 4#64) (mem 1#64).2 (mem 1#64).1
      (rv (nameWords + outsAt + 1)) (rv (nameWords + outsAt + 2)) salt ∧
      Routed H Q (mem 1#64).2 (recAt mem 2#64) salt
        (dgS rv (nameWords + (outsAt + 9))) (dgS rv (nameWords + (outsAt + 3))) left right) ∧
    ∀ j < 17, spineWord mem (mem ret).2 j = rv (nameWords + outsAt + j) ∧
      spineWord mem (mem ret).2 j = hid (nameWords + 8 + j)

theorem entry_bwp (hs : IsComp H Q sponge) (before after : Nat) :
    SemBWP mem sponge C V ⟨10⟩ true 11 es (entry before after) (fun r _ _ =>
      Joined H Q C mem before after ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entry
  bstep zero hz
  bstep bases hb
  bstep one h1
  bstep params hp
  bstep two h2
  bfrag readD_bwp (by omega) with peer hpeer
  bstep four h4
  bfrag readD_bwp (by omega) with salt hsalt
  bstep six h6
  refine SemBWP.step (blocksM_bwp _ (by omega)) ?_
  intro left _ _ _ ⟨_, hllt, hl⟩
  bstep start hs0
  refine SemBWP.step (blocksM_bwp _ (by omega)) ?_
  intro right _ _ _ ⟨_, hrlt, hr⟩
  refine SemBWP.step (childM_bwp (by omega)) ?_
  intro guest _ _ _ ⟨_, _, ge, gl, gc, gv⟩
  refine SemBWP.step (childM_bwp (by omega)) ?_
  intro policy _ _ _ ⟨_, _, pe, pl, pc, pv⟩
  bfrag fourM_bwp (by omega) _ _ with shape hshape
  bfrag fourM_bwp (by omega) _ _ with gate hgate
  bfrag fourM_bwp (by omega) _ _ with args hargs
  bstep tag htag
  refine SemBWP.step (chainM_bwp hs _ (by dlt) ?_) ?_
  · refine List.forall_mem_cons.mpr ⟨by dlt, List.forall_mem_cons.mpr ⟨by dlt,
      List.forall_mem_cons.mpr ⟨by dlt, List.forall_mem_cons.mpr ⟨by dlt, List.forall_mem_cons.mpr ⟨by dlt, ?_⟩⟩⟩⟩⟩
    intro d h
    rcases List.mem_append.mp h with hd | hd
    · exact DW.Lt.mono (hllt d hd) (by omega)
    · exact DW.Lt.mono (hrlt d hd) (by omega)
  intro terms _ _ _ ⟨_, _, ht⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, et⟩
  bfrag wordM_bwp (by omega) _ with status hv
  bstep ok hok
  bfrag fourM_bwp (by omega) _ _ with pre hpre
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epre⟩
  bfrag fourM_bwp (by omega) _ _ with post hpost
  bfrag fourM_bwp (by omega) _ _ with pin hpin
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epin⟩
  bfrag fourM_bwp (by omega) _ _ with pout hpout
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epout⟩
  bfrag fourM_bwp (by omega) _ _ with ctx hctx
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, ectx⟩
  bfrag fourM_bwp (by omega) _ _ with key hk
  bfrag fourM_bwp (by omega) _ _ with tx hx
  bfrag wordM_bwp (by omega) _ with cash hcash
  bfrag wordM_bwp (by omega) _ with amount hamt
  bfrag paymentM_bwp hs _ (by dlt) (by omega) hz (by omega) (by omega) (by omega) (by omega) with paid hpaid
  refine SemBWP.step (routeM_bwp hs (by omega) hz (by omega) (by dlt) (by dlt) (by dlt) (by dlt)
    (fun d hd => DW.Lt.mono (hllt d hd) (by omega))
    (fun d hd => DW.Lt.mono (hrlt d hd) (by omega))) ?_
  intro _ _ _ _ ⟨_, routed⟩
  bfrag allocD_bwp (by dlt) with root hroot
  bfrag copyM_bwp _ _ (by omega) (by omega) (by omega) with outs hout
  bstep ret er
  refine .pure fun _ _ _ => ?_
  have hbase : V bases.1.id = (mem 0#64).1 ∧ V bases.2.id = (mem 0#64).2 := by
    simpa only [W.toConsPtr, hz] using hb
  have hparam : V params.1.id = (mem 1#64).1 ∧ V params.2.id = (mem 1#64).2 := by
    simpa only [W.toConsPtr, h1] using hp
  rw [hbase.1] at ge gl gc gv
  rw [hbase.2] at pe pl pc pv
  rw [h2] at hpeer
  rw [h4] at hsalt
  rw [h6] at hl
  rw [hs0] at hr
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, hz]; rfl
  have head : DW.v V ⟨tag, params.1, params.2, zero⟩ =
      ⟨0x5353514350493031#64, (mem 1#64).1, (mem 1#64).2, 0#64⟩ := Dg.ext htag hparam.1 hparam.2 hz
  obtain ⟨termsEq, termsIn⟩ := ht rfl
  simp only [z, List.map_cons, List.map_append, head, hpeer, hshape, hargs, hgate, hl, hr, gv, pv] at termsEq termsIn
  rw [hparam.2, hpeer, hk, hx, hl, hr, gv] at routed
  rw [hsalt, hparam.2, hparam.1, hcash, hamt, gv] at hpaid
  rw [gv] at hv hpre hpost
  rw [pv] at hpin hpout hctx
  simp only [gv, pv, Nat.zero_add] at hout
  refine ⟨⟨ge, gl, gc⟩, ⟨pe, pl, pc⟩, ?_⟩
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  rw [er]
  exact ⟨termsEq.symm.trans (et rfl), termsIn, hv.symm.trans (hok.trans hz), hpre.symm.trans (epre rfl),
    hpost.symm.trans hroot.symm, hpin.symm.trans ((epin rfl).trans (epre rfl)),
    hpout.symm.trans ((epout rfl).trans hroot.symm), hctx.symm.trans ((ectx rfl).trans (et rfl)), ⟨_, hpaid, routed⟩, hout⟩

open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine)

theorem book_ids (l r : Nat) : (bookFor l r).srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots 9 "cpi_join" 1 8 (entry l r)
  simp only [List.map_cons, List.map_nil, e]
  rfl

theorem installed (l r : Nat) : IsMachine (bookFor l r) := by
  have h := has_of (bookFor l r) 10 (by decide) (book_ids l r)
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

private theorem run_of_entry (l r id : Nat) (book : SemBook) (prog : SemM (W .u64))
    (hentry : TransparentMachine.Has book id (SemM.regionC id "cpi_join" 1 8 prog))
    (rule : ∀ {V : Nat → Word} {es : ESt} {C : SRec → Prop},
        SemBWP mem sponge C V ⟨10⟩ true 11 es prog (fun w _ _ =>
          Joined H Q C mem l r ((dwAt 2).v V) ((dwAt 6).v V) (V w.id)))
    (s : SRec) (run : BookSem book mem sponge s) (region : s.region = BitVec.ofNat 64 id) (ok : s.status = 0#64) :
    Joined H Q (BookSem book mem sponge) mem l r (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  cases run with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have he := hentry src hsrc (hid.trans region)
    subst he
    obtain ⟨hc, _, _, _⟩ := semRegionC_no_slots id "cpi_join" 1 8 prog
    have hnc : (SemM.regionC id "cpi_join" 1 8 prog).ncarry = 8 := by rw [hc]
    rw [hnc] at hclen
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC id "cpi_join" 1 8 prog) s.arg0 s.arg1 s.fuelIn s.carry rs).log,
        EnvLogOk mem sponge (BookSem book mem sponge) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c h => hcalls c ?_⟩
      rw [← hfilt]
      exact List.mem_filterMap.mpr ⟨qr, hqr, h⟩
    have key := (SemM.evalSrcC_wp id "cpi_join" 1 8 prog s.arg0 s.arg1 s.fuelIn s.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge (BookSem book mem sponge) qr) →
        Joined H Q (BookSem book mem sponge) mem l r (dgAt s.carry 0) (dgAt s.carry 4) ret)
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hd : ∀ j (_ : j + 3 < 8), DW.v V (dwAt (2 + j)) = dgAt s.carry j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        exact ((rule (V := V) (es := es₁) (C := BookSem book mem sponge)).weaken
          (Q := fun w _ _ => Joined H Q (BookSem book mem sponge) mem l r (dgAt s.carry 0) (dgAt s.carry 4) (V w.id))
          (fun _ _ _ _ h => by
            have a : DW.v V (dwAt 2) = dgAt s.carry 0 := hd 0 (by decide)
            have b : DW.v V (dwAt 6) = dgAt s.carry 4 := hd 4 (by decide)
            rwa [a, b] at h)).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
      (hstatus.trans ok)).2 hlog
    rw [hret] at key
    exact key

/-- Both child calls derive in this same book. Their statements agree on
pre, post and all outputs. The context is the registration chain. Nonzero
routes also bind the ordered transaction, including all surrounding keys. -/
theorem cpi_join_book_sound (hs : IsComp H Q sponge) (l r : Nat) (s : SRec)
    (run : BookSem (bookFor l r) mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    Joined H Q (BookSem (bookFor l r) mem sponge) mem l r (dgAt s.carry 0) (dgAt s.carry 4) s.ret := by
  have hinst := has_of (bookFor l r) 10 (by decide) (book_ids l r) 9
    (SemM.regionC 9 "cpi_join" 1 8 (entry l r)) rfl
  exact run_of_entry l r 9 (bookFor l r) (entry l r) hinst.unique
    (fun {_ _ _} => entry_bwp hs l r) s run region ok

open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)

/-- Apply to either child of the run. Its output stream comes from a
proof under the pinned descriptor, or there is a descriptor collision. -/
theorem Checked.proof {l r : Nat} {dom : UInt8} {base : Word} {D : List Word}
    (h : Checked (BookSem (bookFor l r) mem (realSponge 12 dom)) mem base)
    (name : dgS (stated mem base) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (c : Child) (hD : describes D c = true) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → stated mem base (nameWords + j) = S 0 w :=
  called_proof (installed l r) h.even h.low h.run name c hD

#assert_std_axioms blocksM_bwp copyM_bwp routeM_bwp paymentM_bwp routed_pair_payment entry_bwp installed cpi_join_book_sound Checked.proof
end PanZk.Zkvm.SolanaSquared.CpiJoin
