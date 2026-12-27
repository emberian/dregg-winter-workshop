-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Lane

/-! # The book's regions meet their contracts -/

namespace PanZk.Zkvm.ProofFission.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## What the words stand for -/

def poolOf (x : Dg) : Pool := ⟨x.a.toNat, x.b.toNat, x.c.toNat, x.d.toNat⟩
def termsOf (x : Dg) : Terms := ⟨⟨x.a.toNat, x.b.toNat⟩, ⟨x.c.toNat, x.d.toNat⟩⟩
/-- An order's block: direction, amount, least; and last what it was paid. -/
def orderOf (x : Dg) : Order := ⟨x.a.getLsbD 0, x.b.toNat, x.c.toNat⟩

/-- The orders `ks`, each with what it was paid, take the pool `p` to `q`. -/
def Took (t : Terms) : Pool → List Dg → Pool → Prop
  | p, [], q => p = q
  | p, k :: ks, q => (orderOf k).amount < lim ∧ (fill t p (orderOf k)).2 = k.d.toNat ∧ Took t (fill t p (orderOf k)).1 ks q

theorem Took.fills {t : Terms} : ∀ {ks : List Dg} {p q : Pool}, Took t p ks q →
    fills t p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, k.d.toNat))
  | [], _, _, h => by rw [show _ = _ from h]; rfl
  | k :: ks, p, q, ⟨_, e, h⟩ => by
    have ih := Took.fills h
    simp only [List.map_cons, ProofFission.fills, ih, e]

/-- Converse of `Took.fills`: bounded order blocks whose answers match `fills` take `p` to `q`. -/
theorem took_of_fills {t : Terms} : ∀ {ks : List Dg} {p q : Pool},
    (∀ k ∈ ks, (orderOf k).amount < lim) →
    fills t p (ks.map orderOf) = (q, ks.map fun k => (orderOf k, k.d.toNat)) →
    Took t p ks q
  | [], _, _, _, h => by
    simp only [List.map_nil, ProofFission.fills, Prod.mk.injEq] at h
    exact h.1
  | k :: ks, p, q, hb, h => by
    simp only [List.map_cons, ProofFission.fills, Prod.mk.injEq, List.cons.injEq] at h
    obtain ⟨h1, ⟨_, h2⟩, h3⟩ := h
    exact ⟨hb k List.mem_cons_self, h2,
      took_of_fills (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (Prod.ext h1 h3)⟩

variable (H : Comp) (Q : Asked)

/-- What the last region returns: the pool's commitment, and the outputs. -/
def End (mem : Heap) (q acc : Dg) (s0 s1 cnt ret : Word) : Prop :=
  Q q poolTag ∧ recAt mem (mem ret).1 = H q poolTag ∧
    (List.range 7).map (spineWord mem (mem ret).2) = cnt :: (q.a + q.c - s0) :: (q.b + q.d - s1) :: acc.words

def Orders (mem : Heap) (p t acc : Dg) (s0 s1 cnt ret : Word) : Prop :=
  (poolOf p).Ok → (termsOf t).Ok → ∃ (ks : List Dg) (q : Dg), ks ≠ [] ∧ Took (termsOf t) (poolOf p) ks (poolOf q) ∧
    ChainIn H Q acc ks ∧ End H Q mem q (chainFrom H acc ks) s0 s1 (cnt + w64 ks.length) ret

/-- **What a run says**: a pool under `pre`, orders that take it to another, and the outputs. -/
def Batch (mem : Heap) (pre t : Dg) (ret : Word) : Prop :=
  ∃ (p : Dg) (ks : List Dg) (q : Dg), Q p poolTag ∧ H p poolTag = pre ∧ (poolOf p).Ok ∧ (termsOf t).Ok ∧ ks ≠ [] ∧
    Took (termsOf t) (poolOf p) ks (poolOf q) ∧ ChainIn H Q Dg.zero ks ∧
    End H Q mem q (chain H ks) (p.a + p.c) (p.b + p.d) (w64 ks.length) ret

def cpmmContracts : BookContracts cpmmFissionBook
  | 0, mem, _, _, cs, ret => Batch H Q mem (dgAt cs 0) (dgAt cs 4) ret
  | 1, mem, _, _, cs, ret => Orders H Q mem (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (cs.getD 12 0#64) (cs.getD 13 0#64) (cs.getD 14 0#64) ret
  | 2, mem, _, _, cs, ret => End H Q mem (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (cs.getD 9 0#64) (cs.getD 10 0#64) ret
  | _, _, _, _, _, _ => True

variable {H Q} {sponge : SpongeRel}

theorem end_region (hs : IsComp H Q sponge) : RegionSatisfiesContract cpmmFissionBook sponge (cpmmContracts H Q) endSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ha : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have h8 : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  have h9 : V 11 = cs.getD 9 0#64 := hvc 9 (by decide)
  have h10 : V 12 = cs.getD 10 0#64 := hvc 10 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ endProg (fun r _ _ => End H Q mem (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (cs.getD 9 0#64) (cs.getD 10 0#64) (V r.id))
  rw [← hp, ← ha, ← h8, ← h9, ← h10]
  unfold endProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s0 _ _ _ ⟨_, _, _, _, c0⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s1 _ _ _ ⟨_, _, _, _, c1⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, c2⟩
  bstep zero h0
  bstep tag h1
  bfrag hashD_bwp hs (by dlt) (by dlt) with r h2
  bfrag allocD_bwp (by dlt) with root h3
  bstep x h4
  bstep y h5
  bstep d0 h6
  bstep d1 h7
  bstep c6 e6
  bstep c5 e5
  bstep c4 e4
  bstep c3 e3
  bstep c2 e2
  bstep c1 e1
  bstep c0 e0
  bstep ret er
  refine .pure fun _ _ _ => ?_
  simp only [dwv, h0, h1] at h2
  have root_ : r.v V = H (DW.v V (dwAt 2)) poolTag := h2.1
  refine ⟨h2.2, ?_, ?_⟩
  · rw [er, ← root_]; exact h3
  · rw [er]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1, e2, e3, e4, e5, e6, h7, h6, h5, h4]
    rw [show V s0.id = V 10 by assumption, show V s1.id = V 11 by assumption, show V cnt.id = V 12 by assumption]
    rfl

/-- The lane's words, taken in the direction of its order, are `fill`. -/
theorem lane_fill {p t : Dg} {how amount least u i net a₁ q v f out ea₁ all : Word} {ok : Bool} (hp : (poolOf p).Ok) (ht : (termsOf t).Ok)
    (hn : amount.toNat < lim)
    (w : Worked (if how.getLsbD 0 then p.b else p.a) (if how.getLsbD 0 then p.d else p.c) (if how.getLsbD 0 then p.a else p.b)
      (if how.getLsbD 0 then p.c else p.d) (if how.getLsbD 0 then t.c else t.a) (if how.getLsbD 0 then t.d else t.b)
      (if how.getLsbD 0 then t.a else t.c) (if how.getLsbD 0 then t.b else t.d) amount least u i net a₁ q v f out ea₁ all ok)
    {a' ea' b' eb' : Word} (h₁ : a' = if ok then a₁ else if how.getLsbD 0 then p.b else p.a)
    (h₂ : ea' = if ok then ea₁ else if how.getLsbD 0 then p.d else p.c)
    (h₃ : b' = if ok then (if how.getLsbD 0 then p.a else p.b) - q else if how.getLsbD 0 then p.a else p.b)
    (h₄ : eb' = if ok then (if how.getLsbD 0 then p.c else p.d) + f else if how.getLsbD 0 then p.c else p.d) :
    fill (termsOf t) (poolOf p) (orderOf ⟨how, amount, least, if ok then out else 0#64⟩) =
      (poolOf ⟨if how.getLsbD 0 then b' else a', if how.getLsbD 0 then a' else b', if how.getLsbD 0 then eb' else ea',
        if how.getLsbD 0 then ea' else eb'⟩, (if ok then out else 0#64).toNat) := by
  obtain ⟨hs, hk⟩ := hp
  obtain ⟨t₁, t₂⟩ := ht
  subst h₁ h₂ h₃ h₄
  unfold fill
  cases h : how.getLsbD 0 with
  | true =>
    simp only [h, ite_true] at w ⊢
    have := lane_trade w t₂ t₁ hk hs hn
    simp only [orderOf, h, ite_true]
    simp only [termsOf, Pool.token, Pool.sol, poolOf]
    rw [this]; rfl
  | false =>
    simp only [h, Bool.false_eq_true, ite_false] at w ⊢
    have := lane_trade w t₁ t₂ hs hk hn
    simp only [orderOf, h, Bool.false_eq_true, ite_false]
    simp only [termsOf, Pool.token, Pool.sol, poolOf]
    rw [this]; rfl

set_option maxHeartbeats 1000000 in
theorem lane_region (hs : IsComp H Q sponge) : RegionSatisfiesContract cpmmFissionBook sponge (cpmmContracts H Q) laneSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hc : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have h12 : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  have h13 : V 15 = cs.getD 13 0#64 := hvc 13 (by decide)
  have h14 : V 16 = cs.getD 14 0#64 := hvc 14 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ laneProg (fun r _ _ =>
    Orders H Q mem (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (cs.getD 12 0#64) (cs.getD 13 0#64) (cs.getD 14 0#64) (V r.id))
  rw [← hp, ← ht, ← hc, ← h12, ← h13, ← h14]
  unfold laneProg
  dsimp only
  bstep p g0
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, _⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s0 _ _ _ ⟨_, _, _, _, c0⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s1 _ _ _ ⟨_, _, _, _, c1⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, c2⟩
  bstep zero k0
  bstep one k1
  bstep d k2
  bstep limit k3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, ho, _⟩
  have ⟨_, _, _, _⟩ := ho
  bstep p₁ g1
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro q _ _ _ ⟨_, hq, _⟩
  have ⟨_, _, _, _⟩ := hq
  bstep u₀ small
  bstep sell e0
  bstep a e1
  bstep ea e2
  bstep b e3
  bstep eb e4
  bstep ri e5
  bstep ci e6
  bstep ro e7
  bstep co e8
  bfrag restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with w₁ r1
  bfrag minM_bwp (by wlt) (by wlt) with i e9
  bstep net e10
  bstep a₁ e11
  bfrag restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with w₂ r2
  bfrag restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with w₃ r3
  bfrag minM_bwp (by wlt) (by wlt) with f e12
  bstep out e13
  bstep ea₁ e14
  bstep all e15
  bone (wp_ltW (by wlt) (by wlt)) with fits e16
  bone (wp_leW (by wlt) (by wlt)) with enough e17
  bstep some_ e18
  bstep ok₁ e19
  bstep ok e20
  bstep b₁ e21
  bstep eb₁ e22
  bstep a' e23
  bstep ea' e24
  bstep b' e25
  bstep eb' e26
  bstep paid e27
  bstep x e28
  bstep y e29
  bstep fx e30
  bstep fy e31
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro acc _ _ _ ⟨_, hacc, e32⟩
  have ⟨_, _, _, _⟩ := hacc
  bstep cnt' e33
  bstep n' e34
  bstep more e35
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep p' e36
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro next _ _ _ ⟨_, _, e37, _⟩
  bstep last e38
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep two e39
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro fin _ _ _ ⟨_, _, e40, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, e41⟩
  intro okp okt
  -- The order is filled as the pool fills it.
  have e32 := e32 rfl
  rw [e0, maskOf_getLsbD_zero] at e1 e2 e3 e4 e5 e6 e7 e8 e28 e29 e30 e31
  have okv : V ok.id = maskOf (decide (((V all.id).toNat < lim ∧ (V o.c.id).toNat ≤ (V out.id).toNat) ∧ V out.id ≠ 0#64)) := by
    rw [e20, e19, e18, e17, e16, k3]
    have join : ∀ x y : Bool, maskOf x &&& maskOf y = maskOf (x && y) := by decide
    rw [join, join]
    congr 1
  rw [okv, maskOf_getLsbD_zero] at e23 e24 e25 e26 e27
  rw [k3] at small
  rw [k0] at e27
  rw [k2] at r1 r3
  have worked : Worked (V a.id) (V ea.id) (V b.id) (V eb.id) (V ri.id) (V ci.id) (V ro.id) (V co.id) (V o.b.id) (V o.c.id) (V o.d.id) (V i.id) (V net.id) (V a₁.id) (V q.a.id) (V q.b.id) (V f.id)
      (V out.id) (V ea₁.id) (V all.id) _ := ⟨r1, e9, e10, e11, r2, r3, e12, e13, e14, e15, rfl⟩
  rw [e21] at e25
  rw [e22] at e26
  rw [e1, e2, e3, e4, e5, e6, e7, e8] at worked
  rw [e1] at e23
  rw [e2] at e24
  rw [e3] at e25
  rw [e4] at e26
  have key := lane_fill (p := DW.v V (dwAt 2)) (t := DW.v V (dwAt 6)) (how := V o.a.id) okp okt small worked e23 e24 e25 e26
  rw [← e27, ← e28, ← e29, ← e30, ← e31] at key
  have okq := fill_ok okt okp (orderOf ⟨V o.a.id, V o.b.id, V o.c.id, V paid.id⟩)
  have took : Took (termsOf (DW.v V (dwAt 6))) (poolOf (DW.v V (dwAt 2))) [⟨V o.a.id, V o.b.id, V o.c.id, V paid.id⟩]
      (poolOf ⟨V x.id, V y.id, V fx.id, V fy.id⟩) := ⟨small, by rw [key], by rw [key]; rfl⟩
  rw [key] at okq
  rw [show V cnt.id = V 16 by assumption, k1] at e33
  have s0v : V s0.id = V 14 := by assumption
  have s1v : V s1.id = V 15 := by assumption
  rw [e35, maskOf_getLsbD_zero] at e41
  rw [e41]
  by_cases z : V n'.id = 0#64
  · have on : (true && (V last.id).getLsbD 0) = true := by rw [e38, e35, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have c := e40 on rfl
    dsimp only at c
    rw [e39] at c
    change End H Q mem ⟨V x.id, V y.id, V fx.id, V fy.id⟩ (acc.v V) (V s0.id) (V s1.id) (V cnt'.id) _ at c
    rw [e32.1, s0v, s1v, e33] at c
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨_, _, List.cons_ne_nil _ _, took, ⟨e32.2, trivial⟩, c⟩
  · have on : (true && (V more.id).getLsbD 0) = true := by rw [e35, maskOf_getLsbD_zero]; simp [z]
    have c := e37 on rfl
    dsimp only at c
    rw [k1] at c
    change Orders H Q mem ⟨V x.id, V y.id, V fx.id, V fy.id⟩ (DW.v V (dwAt 6)) (acc.v V) (V s0.id) (V s1.id) (V cnt'.id) _ at c
    obtain ⟨ks, q', _, more_, chain_, end_⟩ := c okq okt
    rw [e32.1] at chain_ end_
    rw [s0v, s1v, e33] at end_
    simp only [z, ne_eq, not_false_eq_true, decide_true, ite_true]
    refine ⟨⟨V o.a.id, V o.b.id, V o.c.id, V paid.id⟩ :: ks, q', List.cons_ne_nil _ _, ⟨took.1, took.2.1, ?_⟩, ⟨e32.2, chain_⟩, ?_⟩
    · rw [show (fill _ _ _).1 = _ from took.2.2]; exact more_
    · have : V 16 + 1#64 + w64 ks.length = V 16 + w64 (ks.length + 1) := by
        rw [w64, w64, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
      rw [this] at end_
      exact end_

theorem entry_region (hs : IsComp H Q sponge) : RegionSatisfiesContract cpmmFissionBook sponge (cpmmContracts H Q) entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ entryProg (fun r _ _ => Batch H Q mem (dgAt cs 0) (dgAt cs 4) (V r.id))
  rw [← hp, ← ht]
  unfold entryProg
  dsimp only
  bstep zero k0
  bstep one k1
  bstep d k2
  bstep limit k3
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro p _ _ _ ⟨_, hp', _⟩
  have ⟨_, _, _, _⟩ := hp'
  bstep two g1
  bstep n g2
  bstep tag k4
  bfrag hashD_bwp hs (by dlt) (by dlt) with r h1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h2⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, t1⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, t2⟩
  bstep u l1
  bstep u l2
  bstep u l3
  bstep u l4
  bstep s0 h3
  bstep s1 h4
  bstep u l5
  bstep u l6
  bstep at_ g3
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro ret _ _ _ ⟨_, _, h5, _⟩
  have c := h5 rfl rfl
  dsimp only at c
  rw [k1] at c
  change Orders H Q mem (p.v V) (DW.v V (dwAt 6)) ⟨V zero.id, V zero.id, V zero.id, V zero.id⟩ (V s0.id) (V s1.id) (V zero.id) _ at c
  rw [k3] at l1 l2 l3 l4 l5 l6
  have l1 : (V p.a.id).toNat < 4611686018427387904 := l1
  have l2 : (V p.b.id).toNat < 4611686018427387904 := l2
  have l3 : (V p.c.id).toNat < 4611686018427387904 := l3
  have l4 : (V p.d.id).toNat < 4611686018427387904 := l4
  rw [h3, add_word (by omega)] at l5
  rw [h4, add_word (by omega)] at l6
  have t1 := t1 rfl
  have t2 := t2 rfl
  rw [k2] at t1 t2
  simp only [dwv, k0, k4] at h1
  have okp : (poolOf (p.v V)).Ok := ⟨l5, l6⟩
  have okt : (termsOf (DW.v V (dwAt 6))).Ok := ⟨t1, t2⟩
  obtain ⟨ks, q, ne, took, hin, fin⟩ := c okp okt
  rw [k0] at hin fin
  rw [h3, h4, BitVec.zero_add] at fin
  exact ⟨p.v V, ks, q, h1.2, h1.1.symm.trans (h2 rfl), okp, okt, ne, took, hin, fin⟩

#assert_std_axioms end_region lane_fill lane_region entry_region Took.fills took_of_fills

end PanZk.Zkvm.ProofFission.Book
