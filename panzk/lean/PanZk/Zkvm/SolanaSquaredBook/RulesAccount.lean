-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # Rules for the fragments on Solana accounts, mints and deposits -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

theorem kind_of {x : Word} {b : Bool} (h : (decide (x = 1#64) || decide (x = 2#64) || decide (x = 3#64) || b) = true) :
    b = true ∨ x = 1#64 ∨ x = 2#64 ∨ x = 3#64 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl h

theorem left_of {x c d : Word} (h : ((decide (x = 1#64) && decide (c = 0#64) && decide (d = 0#64)) ||
      ((decide (x = 2#64) || decide (x = 3#64)) && decide (c ≠ 0#64))) = true) :
    (x = 1#64 ∧ c = 0#64 ∧ d = 0#64) ∨ ((x = 2#64 ∨ x = 3#64) ∧ c ≠ 0#64) := by
  simpa [and_assoc] using h

variable {budget : Option Nat} {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem solM_bwp {t one two three : W .u64} {e : W .mask} {b : Bool} (ht : t.id < n) (h1 : one.id < n) (h2 : two.id < n) (h3 : three.id < n)
    (he : e.id < n) (v1 : V one.id = 1#64) (v2 : V two.id = 2#64) (v3 : V three.id = 3#64) (ve : V e.id = maskOf b) :
    SemBWP mem sponge CallOk V g true n es (solM t one two three e) (fun _ n' _ => n ≤ n' ∧
      (b = true ∨ V t.id = 1#64 ∨ V t.id = 2#64 ∨ V t.id = 3#64)) := by
  unfold solM
  bstep t1 e1
  bstep t2 e2
  bstep t3 e3
  bstep k1 e4
  bstep k2 e5
  bstep k3 e6
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, e7⟩
  refine ⟨by omega, ?_⟩
  have e7 := e7 rfl
  rw [e6, e5, e4, e3, e2, e1, v1, v2, v3, ve, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_getLsbD_zero] at e7
  exact kind_of e7

theorem leaveM_bwp {m : DW} {zero one two three : W .u64} (hm : m.Lt n) (h0 : zero.id < n) (h1 : one.id < n) (h2 : two.id < n)
    (h3 : three.id < n) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) (v2 : V two.id = 2#64) (v3 : V three.id = 3#64) :
    SemBWP mem sponge CallOk V g true n es (leaveM m zero one two three) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (WriteOk (m.v V) ∧ V o.id = maskOf (decide ((m.v V).a = 3#64)))) := by
  obtain ⟨_, _, _, _⟩ := hm
  unfold leaveM
  bstep u1 e1
  bstep u2 e2
  bstep u3 e3
  bstep c0 e4
  bstep d0 e5
  bstep pl1 e6
  bstep plain e7
  bstep tk1 e8
  bstep cn e9
  bstep tok e10
  bstep ok e11
  bstep u e12
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e13⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e14⟩
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ⟨e13 rfl, e14 rfl, ?_⟩, by rw [e3, v3]; rfl⟩
  rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, v0, v1, v2, v3, SemBookWP.maskOf_or_maskOf, SemVmRefine.maskOf_and,
    SemVmRefine.maskOf_and, SemVmRefine.maskOf_and, maskOf_or_maskOf, maskOf_getLsbD_zero] at e12
  exact left_of e12

theorem tokenM_bwp {m : DW} {zero three : W .u64} (hm : m.Lt n) (h0 : zero.id < n) (h3 : three.id < n) (v0 : V zero.id = 0#64)
    (v3 : V three.id = 3#64) :
    SemBWP mem sponge CallOk V g true n es (tokenM m zero three) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = tokenOf (m.v V)) := by
  obtain ⟨_, _, _, _⟩ := hm
  unfold tokenM
  bstep u e1
  bstep neg e2
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, e3⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [e3, e2, e1, v0, v3, maskOf_getLsbD_zero]
  by_cases w : V m.a.id = 3#64 <;> simp [tokenOf, DW.v, w]

theorem mintedM_bwp (hs : IsComp H Q sponge) {mint : W .mask} {rsib a zero : W .u64} {e r : DW} {b : Bool} (hm : mint.id < n) (hi : rsib.id < n) (ha : a.id < n)
    (h0 : zero.id < n) (he : e.Lt n) (hr : r.Lt n) (vm : V mint.id = maskOf b) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g true n es (mintedM mint rsib a zero e r) (fun _ n' _ => n ≤ n' ∧
      (b = true → (V a.id = (e.v V).a ∧ fromL1 (V a.id) = false) ∧ IsIn H Q (idKey (e.v V).a) (e.v V) (r.v V))) := by
  have ka := he.a
  unfold mintedM
  refine bwp_withGuard_tail (by wlt) fun g₁ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, e1⟩
  refine (SemBWP.of_semWP (wp_shrW (by wlt))).step ?_
  intro h _ _ _ ⟨_, _, _, h1⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l _ _ _ ⟨_, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_eqW (by wlt) (by wlt))).step ?_
  intro is _ _ _ ⟨_, _, _, h3⟩
  refine (SemBWP.of_semWP (wp_notW (by wlt))).step ?_
  intro own _ _ _ ⟨_, _, _, h4⟩
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h5⟩
  refine (memberM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, e2⟩
  rw [vm, maskOf_getLsbD_zero] at e1 h5 e2
  refine ⟨by omega, fun t => ⟨⟨e1 (by simpa using t), ?_⟩, ?_⟩⟩
  · have h5 := h5 (by simpa using t)
    rw [h4, h3, h2, h1, maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_true', decide_eq_false_iff_not] at h5
    exact beq_eq_false_iff_ne.2 h5
  have := e2 (by simpa using t)
  rwa [show DW.v V ⟨zero, e.a, zero, zero⟩ = idKey (e.v V).a by simp only [DW.v, v0]; rfl] at this

/-- What `tokenKindM` checks. -/
theorem tokenKindM_bwp {b : Bool} {kind : W .u64} (hk : kind.id < n) :
    SemBWP mem sponge CallOk V g b n es (tokenKindM kind) (fun _ n' _ => n ≤ n' ∧ (b = true → V kind.id &&& 0xff#64 = kToken ∧ (V kind.id).toNat < 2 ^ 16)) := by
  unfold tokenKindM
  bstep byte e1
  bstep low e2
  bstep five e3
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, e4⟩
  bstep top e5
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, e6⟩
  refine ⟨by omega, fun t => ?_⟩
  have e4 := e4 t
  have e6 := e6 t
  rw [e2, e1, e3] at e4
  rw [e5] at e6
  exact ⟨e4, e6⟩

/-- And under a condition. -/
theorem tokenKindM_guard {c : W .mask} {kind : W .u64} (hc : c.id < n) (hk : kind.id < n) :
    SemBWP mem sponge CallOk V g true n es (withGuard c (tokenKindM kind)) (fun _ n' _ => n ≤ n' ∧
      ((V c.id).getLsbD 0 = true → V kind.id &&& 0xff#64 = kToken ∧ (V kind.id).toNat < 2 ^ 16)) := by
  refine bwp_withGuard_tail hc fun g₁ n₀ _ l _ => ?_
  refine (tokenKindM_bwp (by omega)).weaken ?_
  intro _ _ _ _ ⟨a, b⟩
  exact ⟨by omega, fun t => b (by simpa using t)⟩

/-- What `bridgeM` makes. -/
theorem bridgeM_bwp (hs : IsComp H Q sponge) {mint : DW} {kind zero : W .u64} (hm : mint.Lt n) (hk : kind.id < n) (h0 : zero.id < n) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (bridgeM mint kind zero) (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.id < n') ∧
      o.1.v V = bridgeOf H (mint.v V) (V kind.id) ∧ V o.2.id = mintAsset H (V kind.id) (mint.v V) ∧ ChainIn H Q Dg.zero (bridgeOfL (mint.v V) (V kind.id))) := by
  unfold bridgeM
  bstep tag e7
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro e _ _ _ ⟨_, he, e8⟩
  have ⟨_, _, _, _⟩ := he
  bstep bits e9
  bstep l e10
  bstep l1 e11
  bstep a e12
  have e8 := e8 rfl
  simp only [List.map_cons, List.map_nil, dw0 v0, dwv, v0, e7] at e8
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, e8.1, ?_, e8.2⟩
  rw [e12, e11, e10, e9]
  show ((e.v V).a &&& _) ||| _ = _
  rw [e8.1]; rfl

theorem eqDM_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g true n es (eqDM x y) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (x.v V = y.v V))) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold eqDM
  bstep e1 h1
  bstep e2 h2
  bstep e3 h3
  bstep e4 h4
  bstep e5 h5
  bstep e6 h6
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, b, _, h7⟩
  refine ⟨by omega, b, ?_⟩
  rw [h7, h6, h5, h4, h3, h2, h1, SemVmRefine.maskOf_and, SemVmRefine.maskOf_and, SemVmRefine.maskOf_and]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, DW.v, Dg.mk.injEq, and_assoc]

theorem roomM_bwp {pt : DW} {a m : W .u64} (hp : pt.Lt n) (ha : a.id < n) (hm : m.id < n) :
    SemBWP mem sponge CallOk V g true n es (roomM pt a m) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (roomW (pt.v V) (V a.id) (V m.id))) := by
  obtain ⟨_, _, _, _⟩ := hp
  unfold roomM
  bstep one e1
  bstep two e2
  bstep k e3
  bstep r1 h1
  bstep r2 h2
  bstep r3 h3
  bstep r4 h4
  bstep r5 h5
  bstep s1 h6
  bstep d h7
  bstep s2 h8
  bstep s h9
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, b, _, h10⟩
  refine ⟨by omega, b, ?_⟩
  rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, e1, e2, e3, SemVmRefine.maskOf_and, SemBookWP.maskOf_or_maskOf, SemVmRefine.maskOf_and, SemVmRefine.maskOf_and]
  rfl

/-- What `takeM` checks and makes of an entry for `k`. -/
theorem takeM_bwp (hs : IsComp H Q sponge) {c : CW} {k data : DW} {a kind zero one : W .u64} (hc : c.Lt n) (hk : k.Lt n) (hd : data.Lt n)
    (ha : a.id < n) (hi : kind.id < n) (h0 : zero.id < n) (h1 : one.id < n) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (takeM c k data a kind zero one) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.Lt n' ∧ o.2.2.id < n') ∧
      (V c.inbox.id + 1#64 ≠ 0#64 ∧ V o.1.id = V c.inbox.id + 1#64 ∧ V o.2.2.id = V c.acts.id + 1#64) ∧
      o.2.1.v V = chainFrom H (c.deposits.v V) (inBlocks [⟨k.v V, V a.id, V kind.id, data.v V⟩]) ∧
      ChainIn H Q (c.deposits.v V) (inBlocks [⟨k.v V, V a.id, V kind.id, data.v V⟩])) := by
  have := hc.inbox
  have := hc.acts
  have := hc.deposits
  unfold takeM
  bstep inbox e1
  bstep ok e2
  bstep u e3
  bfrag chainM_bwp hs _ (by dlt) (by dall) with d e4
  bstep acts e6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by dlt, by wlt⟩, ⟨?_, by rw [e1, v1], by rw [e6, v1]⟩, ?_⟩
  · have ne := ne_of_mask e2 e3
    rwa [e1, v1] at ne
  · simp only [List.map_cons, List.map_nil, dwv, v0, v1] at e4
    exact e4

/-- What `queueM` checks and makes of an entry of `n` lamports for `k`. -/
theorem queueM_bwp (hs : IsComp H Q sponge) {c : CW} {k data : DW} {a kind zero one : W .u64} (hc : c.Lt n) (hk : k.Lt n) (hd : data.Lt n)
    (ha : a.id < n) (hi : kind.id < n) (h0 : zero.id < n) (h1 : one.id < n) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (queueM c k data a kind zero one) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.Lt n' ∧ o.2.2.id < n') ∧
      ((V a.id).toNat < lim ∧ V c.inbox.id + 1#64 ≠ 0#64 ∧ V o.1.id = V c.inbox.id + 1#64 ∧ V o.2.2.id = V c.acts.id + 1#64) ∧
      o.2.1.v V = chainFrom H (c.deposits.v V) (inBlocks [⟨k.v V, V a.id, V kind.id, data.v V⟩]) ∧
      ChainIn H Q (c.deposits.v V) (inBlocks [⟨k.v V, V a.id, V kind.id, data.v V⟩])) := by
  unfold queueM
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e0⟩
  refine (takeM_bwp hs (hc.mono (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) v0 v1).weaken ?_
  intro _ _ _ _ ⟨_, b, facts, d⟩
  exact ⟨by omega, b, ⟨e0 rfl, facts⟩, d⟩

/-- What `creditM` checks and makes: an account of a Solana program, or a new one, with `n` lamports more (`Step.credit`). -/
def Credited (H : Comp) (Q : Asked) (c : Cx) (k : DW) (n : Word) (acc' : Dg) (vault : Word) (V : Nat → Word) : Prop :=
  ∃ (x m : Dg) (there : Bool), c.op = 0#64 ∧ (m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) ∧
    (there = false → x = emptyData ∧ m = ⟨1#64, 0#64, 0#64, 0#64⟩) ∧ (m.b + n).toNat < lim ∧ vault = c.vault + n ∧ (c.vault + n).toNat < lim ∧
    ChainIn H Q Dg.zero (solRec (k.v V) x m) ∧ ChainIn H Q Dg.zero (solRec (k.v V) x ⟨m.a, m.b + n, m.c, m.d⟩) ∧
    Put H Q (slotOf (k.v V)) (if there then chain H (solRec (k.v V) x m) else Dg.zero) (chain H (solRec (k.v V) x ⟨m.a, m.b + n, m.c, m.d⟩)) c.acc acc'

set_option maxHeartbeats 1000000 in
theorem creditM_bwp (hs : IsComp H Q sponge) {c : CW} {p zero one : W .u64} (hc : c.Lt n) (hp : p.id < n) (h0 : zero.id < n) (h1 : one.id < n)
    (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g true n es (creditM c p zero one) (fun o n' _ => n ≤ n' ∧
      (o.1.Lt n' ∧ o.2.1.id < n' ∧ o.2.2.1.Lt n' ∧ o.2.2.2.id < n') ∧
      Credited H Q (c.cx V) o.1 (V o.2.1.id) (o.2.2.1.v V) (V o.2.2.2.id) V) := by
  have := hc.op
  have := hc.vault
  have := hc.acc
  unfold creditM
  (try dsimp only)
  bstep two h2
  bstep three h3
  bstep u h4
  bfrag readD_bwp (by wlt) with k h5
  bstep p1 h6
  bfrag readD_bwp (by wlt) with x₀ h7
  bstep p2 h8
  bfrag readD_bwp (by wlt) with m₀ h9
  bstep p3 h10
  bstep n h11
  bstep p4 h12
  bstep s h13
  bstep there h14
  bstep ea h15
  bstep eb h16
  bstep ec h17
  bstep ed h18
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with x h19
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro m _ _ _ ⟨_, hm, h20⟩
  have ⟨_, _, _, _⟩ := hm
  bstep no h21
  refine SemBWP.step (solM_bwp (b := false) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) v1 h2 h3 (by rw [h21, v0]; rfl)) ?_
  intro _ _ _ _ ⟨_, h22⟩
  bstep b h23
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h24⟩
  bfrag chainM_bwp hs _ (by dlt) (by dall) with head h25
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r₀ h26
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with old h27
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h28
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h29
  bstep vault h30
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h31⟩
  rw [v0] at h4
  have h24 := h24 rfl
  have h31 := h31 rfl
  rw [h23] at h24
  rw [h30] at h31
  simp only [List.map_cons, List.map_nil, dw0 v0, dwv, v0, v1, h15, h16, h17, h18, h23] at h19 h20 h25 h26 h27 h28
  rw [h14, maskOf_getLsbD_zero] at h19 h20 h27
  rw [h25.1] at h26 h28
  have old_ : ChainIn H Q Dg.zero (solRec (k.v V) (x.v V) (m.v V)) := ChainIn.append (l := [_, _]).2 ⟨h25.2, h26.2⟩
  have new_ : ChainIn H Q Dg.zero (solRec (k.v V) (x.v V) ⟨(m.v V).a, (m.v V).b + V n.1.id, (m.v V).c, (m.v V).d⟩) :=
    ChainIn.append (l := [_, _]).2 ⟨h25.2, h28.2⟩
  rw [h26.1] at h27
  rw [h27, h28.1] at h29
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt, by dlt, by wlt⟩, x.v V, m.v V, (V s.1.id).getLsbD 0, h4, h22.resolve_left (by decide),
    fun t => by rw [h19, h20, t]; exact ⟨rfl, rfl⟩, h24, h30, h31, old_, new_, h29⟩

/-- What `backM` checks and makes: the entry, and the exit that gives it back. -/
theorem backM_bwp (hs : IsComp H Q sponge) {c : CW} {k : DW} {p a kind zero one : W .u64} (hc : c.Lt n) (hk : k.Lt n) (hp : p.id < n)
    (ha : a.id < n) (hi : kind.id < n) (h0 : zero.id < n) (h1 : one.id < n) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (backM c p k a kind zero one) (fun o n' _ => n ≤ n' ∧
      (o.1.id < n' ∧ o.2.1.Lt n' ∧ o.2.2.1.Lt n' ∧ o.2.2.2.1.id < n' ∧ o.2.2.2.2.Lt n') ∧
      ((V a.id).toNat < lim ∧ V c.inbox.id + 1#64 ≠ 0#64 ∧ V o.1.id = V c.inbox.id + 1#64 ∧ V o.2.2.2.1.id = V c.acts.id + 1#64) ∧
      ∃ back what : Dg, o.2.2.2.2.v V = what ∧ Q back what ∧
        (o.2.1.v V = chainFrom H (c.deposits.v V) (inBlocks [⟨k.v V, V a.id, V kind.id, carried H back what⟩]) ∧
          ChainIn H Q (c.deposits.v V) (inBlocks [⟨k.v V, V a.id, V kind.id, carried H back what⟩])) ∧
        o.2.2.1.v V = chainFrom H (c.exits.v V) (outBlocks [givenBack back (V a.id) (V c.inbox.id)]) ∧
          ChainIn H Q (c.exits.v V) (outBlocks [givenBack back (V a.id) (V c.inbox.id)])) := by
  have := hc.inbox
  have := hc.exits
  unfold backM
  bstep two h2
  bstep three h3
  bfrag readD_bwp (by wlt) with back h4
  bstep p1 h5
  bfrag readD_bwp (by wlt) with what h6
  bfrag hashD_bwp hs (by dlt) (by dlt) with data h7
  refine SemBWP.step (queueM_bwp hs (hc.mono (by omega)) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) v0 v1) ?_
  intro ⟨inbox, deposits, acts⟩ _ _ _ ⟨_, ⟨_, _, _⟩, facts, h8, h9⟩
  dsimp only at *
  bfrag chainM_bwp hs _ (by dlt) (by dall) with exits h10
  simp only [List.map_cons, List.map_nil, dwv, v0, h2, h3] at h10
  rw [h7.1] at h8 h9
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by dlt, by dlt, by wlt, by dlt⟩, facts, back.v V, what.v V, rfl, h7.2, ⟨h8, h9⟩, h10⟩

#assert_std_axioms solM_bwp leaveM_bwp tokenM_bwp mintedM_bwp takeM_bwp queueM_bwp creditM_bwp backM_bwp bridgeM_bwp eqDM_bwp roomM_bwp

end PanZk.Zkvm.SolanaSquared.Book
