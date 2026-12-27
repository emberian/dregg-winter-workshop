-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContractRegions

/-!
# The lanes of a contract's gates

`measure_bwp` and `eval_bwp`: the regions `28` and `29` of `SolanaSquaredContract.contractBook` meet `MeasureC` and `EvalC`. So a run that was let through has the gates of the hash that it carries, and
evaluated or counted every one of them.
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean (Expr Level)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.KernelPrelude (k bitsE indexE)
open PanZk.ZkLean.RatchetFloorEnv (numE wireE gateE gatesE circuitE names iGatesNil iGatesCons iGateMul iGateAdd)
open PanZk.ZkLean.VaultFloor (bitsOf add_eq mul_eq)
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc wireVal gateSat gatesSat)
open PanZk.ZkLean.ParetoRatchetFloor (gateRows perRow)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-! ## Wires -/

/-- The wire that a cell `(a, i)` says. -/
def IsW (a i : Word) (t : Wire) : Prop := a = 0#64 ∧ t = .inp ∨ a = 1#64 ∧ t = .out ∨ a = 2#64 ∧ t = .wit i.toNat ∨ a = 3#64 ∧ t = .lit i.toNat

theorem upto3 {a : Word} (h : a.toNat ≤ 3) : a = 0#64 ∨ a = 1#64 ∨ a = 2#64 ∨ a = 3#64 := by
  have : a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3 := by omega
  rcases this with h | h | h | h
  · exact .inl (BitVec.eq_of_toNat_eq h)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq h)))

theorem nameM_bwp (hs : IsComp (comp H) (asked Q) sponge) {w : W .u64 × W .u64} (h₁ : w.1.id < n) (h₂ : w.2.id < n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (nameM w) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (Dict H Q mem → ∃ t : Wire, Nm H Q (o.v V) (wireE t) ∧ IsW (V w.1.id) (V w.2.id) t)) := by
  unfold nameM
  bstep one a1
  bstep two a2
  bstep three a3
  bfrag requireLeW_bwp (by wlt) (by wlt) with u le
  bfrag isZeroW_bwp (by wlt) with isIn b0
  bstep isOut b1
  bstep isWit b2
  bstep isLit b3
  refine SemBWP.step (withG_bwp (fun o n' => o.Lt n') (fun o => Dict H Q mem → Nm H Q (o.v V) (wireE (.wit (V w.2.id).toNat))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep zero e1
    bstep self e2
    refine SemBWP.step (call_bwp indexId (by decide) e2 (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
    intro r _ _ _ ⟨_, _, e3⟩
    bfrag readD_bwp (by wlt) with i e4
    bfrag constK_bwp (H := H) (Q := Q) .wit with f e5
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e6⟩
    refine ⟨by omega, ho, fun tr d => e6 tr _ _ (K.flat .wit) (flat_index _) (e5 tr d) ?_⟩
    rw [e4 tr]; exact e3 tr d
  intro hw _ _ _ ⟨_, _, hwe⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.Lt n') (fun o => Dict H Q mem → Nm H Q (o.v V) (wireE (.lit (V w.2.id).toNat))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bfrag numM_bwp hs (by wlt) with i e4
    bfrag constK_bwp (H := H) (Q := Q) .lit with f e5
    refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e6⟩
    exact ⟨by omega, ho, fun tr d => e6 tr _ _ (K.flat .lit) (flat_num _) (e5 tr d) (e4 tr d)⟩
  intro hl _ _ _ ⟨_, _, hle⟩
  bfrag constK_bwp (H := H) (Q := Q) .inp with hi hie
  bfrag constK_bwp (H := H) (Q := Q) .out with ho hoe
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with x xe
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with y ye
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, oL, oe⟩
  refine ⟨by omega, oL, fun d => ?_⟩
  rw [a3] at le
  rw [b2, a2, bit_mask] at hwe xe
  rw [b3, a3, bit_mask] at hle
  rw [b1, a1, bit_mask] at ye
  rw [b0, bit_mask] at oe
  have hwe := hwe rfl
  have hle := hle rfl
  rcases upto3 le with e | e | e | e <;> rw [e] at hwe hle xe ye oe
  · exact ⟨.inp, by rw [oe]; exact hie d, .inl ⟨e, rfl⟩⟩
  · refine ⟨.out, ?_, .inr (.inl ⟨e, rfl⟩)⟩
    rw [oe, ite_eq_right (by decide), ye, ite_eq_left (by decide)]; exact hoe d
  · refine ⟨.wit (V w.2.id).toNat, ?_, .inr (.inr (.inl ⟨e, rfl⟩))⟩
    rw [oe, ite_eq_right (by decide), ye, ite_eq_right (by decide), xe, ite_eq_left (by decide)]; exact hwe (by decide) d
  · refine ⟨.lit (V w.2.id).toNat, ?_, .inr (.inr (.inr ⟨e, rfl⟩))⟩
    rw [oe, ite_eq_right (by decide), ye, ite_eq_right (by decide), xe, ite_eq_right (by decide)]; exact hle (by decide) d

theorem argM_bwp (hs : IsComp (comp H) (asked Q) sponge) {p : W .u64} {x : DW} (hp : p.id < n) (hx : x.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (argM p x) (fun w n' _ => n ≤ n' ∧ (w.1.id < n' ∧ w.2.id < n') ∧
      (Dict H Q mem → ∃ t : Wire, Nm H Q (x.v V) (wireE t) ∧ IsW (V w.1.id) (V w.2.id) t)) := by
  unfold argM
  bstep w h1
  bfrag nameM_bwp hs (by wlt) (by wlt) with y h2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e⟩
  have e := e rfl
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fun d => by rw [e]; exact h2 d⟩

theorem valueM_bwp {w : W .u64 × W .u64} {before after ws : W .u64} (h₁ : w.1.id < n) (h₂ : w.2.id < n) (hb : before.id < n) (ha : after.id < n) (hw : ws.id < n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (valueM w before after ws) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      ∀ t : Wire, IsW (V w.1.id) (V w.2.id) t → (V o.id).toNat = wireVal (V before.id).toNat (V after.id).toNat (wits mem (V ws.id)) t) := by
  unfold valueM
  bstep one a1
  bstep two a2
  bfrag isZeroW_bwp (by wlt) with isIn b0
  bstep isOut b1
  bstep isWit b2
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => V o.id = (mem (V ws.id + V w.2.id)).1) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep q e1
    refine SemBWP.step (bwp_consReadW (by wlt)) ?_
    intro c _ _ _ ⟨_, _, _, e2, _⟩
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun tr => ?_⟩
    have e2 := (e2 tr).1
    rw [e2]; show (mem (V q.id)).1 = _
    rw [e1]
  intro v _ _ _ ⟨_, _, ve⟩
  bstep x xe
  bstep y ye
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, oe⟩
  refine ⟨by omega, by omega, fun t ht => ?_⟩
  have ve := ve rfl
  rw [b2, a2, bit_mask] at ve xe
  rw [b1, a1, bit_mask] at ye
  rw [b0, bit_mask] at oe
  rcases ht with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e] at ve xe ye oe
  · rw [oe]; rfl
  · rw [oe, ite_eq_right (by decide), ye]; rfl
  · rw [oe, ite_eq_right (by decide), ye, ite_eq_right (by decide), xe, ite_eq_left (by decide), ve (by decide)]
    show _ = wits mem (V ws.id) (V w.2.id).toNat
    unfold wits
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [oe, ite_eq_right (by decide), ye, ite_eq_right (by decide), xe, ite_eq_right (by decide)]; rfl

/-! ## One gate -/

structure GateW.Lt (o : GateW) (n : Nat) : Prop where
  product : o.product.id < n
  more : o.more.id < n
  a : o.a.Lt n
  b : o.b.Lt n
  c : o.c.Lt n
  rest : o.rest.Lt n

/-- The gate with the wires `x`, `y` and `z`: a product or a sum. -/
def gateOf (prod : Bool) (x y z : Wire) : PanZk.ZkLean.VkRefinement.Gate := if prod then .mul x y z else .add x y z

theorem gateM_bwp (hs : IsComp (comp H) (asked Q) sponge) {p : W .u64} {gs : DW} (hp : p.id < n) (hg : gs.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (gateM p gs) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      ∃ prod more : Bool, V o.product.id = maskOf prod ∧ V o.more.id = maskOf more ∧
        (Dict H Q mem → (∀ (x y z : Wire) (l : Gates), Nm H Q (o.a.v V) (wireE x) → Nm H Q (o.b.v V) (wireE y) → Nm H Q (o.c.v V) (wireE z) → Nm H Q (o.rest.v V) (gatesE l) →
            Nm H Q (gs.v V) (gatesE (.cons (gateOf prod x y z) l))) ∧
          (more = false → Nm H Q (o.rest.v V) (gatesE .nil)))) := by
  unfold gateM
  bstep h h1
  bstep one h2
  bfrag requireLeW_bwp (by wlt) (by wlt) with u1 _l1
  bfrag requireLeW_bwp (by wlt) (by wlt) with u2 _l2
  bstep product h3
  bstep more h4
  bstep p1 h5
  bfrag readD_bwp (by wlt) with a ea
  bstep p2 h6
  bfrag readD_bwp (by wlt) with b eb
  bstep p3 h7
  bfrag readD_bwp (by wlt) with c ec
  bstep p4 h8
  bfrag readD_bwp (by wlt) with rest er
  bfrag constK_bwp (H := H) (Q := Q) .mul with mul e1
  bfrag constK_bwp (H := H) (Q := Q) .add with add e2
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with f e3
  bfrag appM_bwp hs (by dlt) (by dlt) with g1 e4
  bfrag appM_bwp hs (by dlt) (by dlt) with g2 e5
  bfrag appM_bwp hs (by dlt) (by dlt) with g3 e6
  bfrag constK_bwp (H := H) (Q := Q) .gates with cons e7
  bfrag appM_bwp hs (by dlt) (by dlt) with g4 e8
  bfrag appM_bwp hs (by dlt) (by dlt) with g5 e9
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e10⟩
  have e10 := e10 rfl
  bstep last h9
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => Dict H Q mem → Nm H Q (rest.v V) (gatesE .nil)) (by wlt) ?_) ?_
  · intro g' b' n₀ es₀ _ _
    bfrag constK_bwp (H := H) (Q := Q) .noGates with nil e11
    refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, e12⟩
    exact ⟨by omega, trivial, fun tr d => by rw [e12 tr]; exact e11 tr d⟩
  intro _ _ _ _ ⟨_, _, hlast⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by dlt, by dlt, by dlt, by dlt⟩, _, _, h3, h4, fun d => ⟨fun x y z l hx hy hz hl => ?_, fun m => ?_⟩⟩
  · rw [e10]
    have hf : Nm H Q (f.v V) (if (V h.1.id).getLsbD 0 then K.mul else K.add).constE := by
      rw [e3, h3, bit_mask]
      split
      · exact e1 d
      · exact e2 d
    have hg : Nm H Q (g3.v V) (gateE (gateOf ((V h.1.id).getLsbD 0) x y z)) := by
      have e : gateE (gateOf ((V h.1.id).getLsbD 0) x y z) = .app (.app (.app (if (V h.1.id).getLsbD 0 then K.mul else K.add).constE (wireE x)) (wireE y)) (wireE z) := by
        unfold gateOf; split <;> rfl
      have f0 : Flat (if (V h.1.id).getLsbD 0 then K.mul else K.add).constE = true := by split <;> rfl
      have s1 := e4 _ _ f0 (flat_wire x) hf hx
      have f1 : Flat (.app (if (V h.1.id).getLsbD 0 then K.mul else K.add).constE (wireE x)) = true := by simp only [Flat, f0, flat_wire, Bool.and_self]
      have s2 := e5 _ _ f1 (flat_wire y) s1 hy
      rw [e]
      exact e6 _ _ (by simp only [Flat, f0, flat_wire, Bool.and_self]) (flat_wire z) s2 hz
    exact e9 _ _ (by show (true && Flat (gateE _)) = true; rw [flat_gate]; rfl) (flat_gates l) (e8 _ _ (K.flat .gates) (flat_gate _) (e7 d) hg) hl
  · refine hlast rfl ?_ d
    rw [h9, h4, mask_not, bit_mask, m]; rfl

/-! ## The rows of a circuit -/

theorem rows_of (prod : Bool) (x y z : Wire) (l : Gates) : perRow gateRows (.cons (gateOf prod x y z) l) = perRow gateRows l + (if prod then 1 else 2) := by
  show PanZk.ZkLean.VkRefinement.add (perRow gateRows l) (gateRows (gateOf prod x y z)) = _
  rw [add_eq]; cases prod <;> rfl

theorem dw_cs {cs : List Word} {m : Nat} (hv : ∀ j < m, V (2 + j) = cs.getD j 0#64) (i : Nat) (h : i + 3 < m) : (dwAt (2 + i)).v V = dgAt cs i :=
  Dg.ext (hv i (by omega)) (hv (i + 1) (by omega)) (hv (i + 2) (by omega)) (hv (i + 3) h)

theorem measure_bwp (hs : IsComp (comp H) (asked Q) sponge) {cs : List Word} (hv : ∀ i < 5, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨7⟩ true 8 es measureProg (fun o _ _ => MeasureC H Q mem (V 0) (V 1) cs (V o.id)) := by
  unfold measureProg
  bstep p h1
  bstep zero h2
  bstep one h3
  bstep two h4
  bfrag carryInW_bwp 4 (by wlt) with count h5
  bfrag gateM_bwp hs (by wlt) (by dlt) with o ho
  rename_i oL
  obtain ⟨_, _, _, _, _, _⟩ := oL
  obtain ⟨prod, more, hprod, hmore, ho⟩ := ho
  bstep p1 h6
  refine SemBWP.step (argM_bwp hs (by wlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, wa⟩
  bstep p2 h7
  refine SemBWP.step (argM_bwp hs (by wlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, wb⟩
  bstep p3 h8
  refine SemBWP.step (argM_bwp hs (by wlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, wc⟩
  bstep w h9
  bstep count' h10
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h11⟩
  have h11 := h11 rfl
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun r => MeasureC H Q mem 0#64 0#64 [V o.rest.a.id, V o.rest.b.id, V o.rest.c.id, V o.rest.d.id, V count'.id] (V r.id)) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep self e1
    bstep p4 e2
    refine (next_bwp measureId (by decide) e1 (by wlt) (by wlt) (by wlt) (by wall)).weaken ?_
    intro r _ _ _ ⟨_, hr, e3⟩
    exact ⟨by omega, hr, fun tr => e3 tr⟩
  intro r _ _ _ ⟨_, _, hr⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, ov⟩ d lt
  obtain ⟨x, hx, _⟩ := wa d
  obtain ⟨y, hy, _⟩ := wb d
  obtain ⟨z, hz, _⟩ := wc d
  obtain ⟨build, final⟩ := ho d
  have hc : V count.id = cs.getD 4 0#64 := h5.trans (hv 4 (by decide))
  have key : (dwAt 2).v V = dgAt cs 0 := dw_cs hv 0 (by decide)
  have cost : (V count'.id).toNat = (cs.getD 4 0#64).toNat + (if prod then 1 else 2) := by
    rw [h10, BitVec.toNat_add, hc, h9, hprod, bit_mask, h3, h4]
    have := lt_lim lt
    cases prod
    · show (_ + 2) % 2 ^ 64 = _ + 2; omega
    · show (_ + 1) % 2 ^ 64 = _ + 1; omega
  rw [ov, hmore, bit_mask]
  rw [hmore, bit_mask] at hr
  cases more with
  | false =>
    refine ⟨.cons (gateOf prod x y z) .nil, ?_, ?_⟩
    · rw [← key]; exact build x y z .nil hx hy hz (final rfl)
    · show (V count'.id).toNat = _
      rw [rows_of, cost]; show _ = _ + (0 + _); rw [Nat.zero_add]
  | true =>
    obtain ⟨l, hl, e⟩ := hr rfl rfl d h11
    refine ⟨.cons (gateOf prod x y z) l, ?_, ?_⟩
    · rw [← key]; exact build x y z l hx hy hz hl
    · have e : (V r.id).toNat = (V count'.id).toNat + perRow gateRows l := e
      show (V r.id).toNat = _
      rw [rows_of, e, cost, Nat.add_assoc, Nat.add_comm (perRow gateRows l)]

/-! ## The evaluation of rows -/

set_option maxHeartbeats 2000000 in
theorem eval_bwp (hs : IsComp (comp H) (asked Q) sponge) {cs : List Word} (hv : ∀ i < 14, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q sponge mem) V ⟨16⟩ true 17 es evalProg (fun o _ _ => EvalC H Q mem (V 0) (V 1) cs (V o.id)) := by
  unfold evalProg
  bstep p h1
  bfrag arg1W_bwp (by wlt) with q h1'
  bstep zero h2
  bstep one h3
  bfrag carryInW_bwp 8 (by wlt) with before c8
  bfrag carryInW_bwp 9 (by wlt) with after c9
  bfrag carryInW_bwp 10 (by wlt) with ws c10
  bfrag carryInW_bwp 11 (by wlt) with first c11
  bfrag carryInW_bwp 12 (by wlt) with rows c12
  bfrag carryInW_bwp 13 (by wlt) with target c13
  bfrag gateM_bwp hs (by wlt) (by dlt) with o ho
  rename_i oL
  obtain ⟨_, _, _, _, _, _⟩ := oL
  obtain ⟨prod, more, hprod, hmore, ho⟩ := ho
  bstep p1 h6
  refine SemBWP.step (argM_bwp hs (by wlt) (by dlt)) ?_
  intro wa _ _ _ ⟨_, _, ha⟩
  bfrag valueM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with a va
  bstep p2 h7
  refine SemBWP.step (argM_bwp hs (by wlt) (by dlt)) ?_
  intro wb _ _ _ ⟨_, _, hb⟩
  bfrag valueM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with b vb
  bstep p3 h8
  refine SemBWP.step (argM_bwp hs (by wlt) (by dlt)) ?_
  intro wc _ _ _ ⟨_, _, hc⟩
  bfrag valueM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with c vc
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => (V a.id).toNat * (V b.id).toNat = (V c.id).toNat) (by wlt) ?_) ?_
  · intro g' b' n₀ es₀ _ _
    refine SemBWP.step (mulW_bwp (by wlt) (by wlt)) ?_
    intro m _ _ _ ⟨_, ⟨_, _⟩, e1⟩
    bstep u1 e2
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_, _, e3⟩
    exact ⟨by omega, trivial, fun tr => by rw [← e3 tr]; rw [ite_eq_left ((e2 tr).trans h2)] at e1; exact e1.symm⟩
  intro _ _ _ _ ⟨_, _, hmul⟩
  bstep sum h9
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => (V a.id).toNat + (V b.id).toNat = (V c.id).toNat) (by wlt) ?_) ?_
  · intro g' b' n₀ es₀ _ _
    bstep s e1
    bfrag requireLeW_bwp (by wlt) (by wlt) with u2 e2
    refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
    intro _ _ _ _ ⟨_, _, e3⟩
    refine ⟨by omega, trivial, fun tr => ?_⟩
    have e2 := e2 tr
    rw [← e3 tr]
    rw [e1, BitVec.toNat_add] at *
    have := (V a.id).isLt; have := (V b.id).isLt
    omega
  intro _ _ _ _ ⟨_, _, hadd⟩
  bstep self h10
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun r => EvalC H Q mem 0#64 0#64 ([V o.rest.a.id, V o.rest.b.id, V o.rest.c.id, V o.rest.d.id] ++ [V 6, V 7, V 8, V 9] ++
      [V before.id, V after.id, V ws.id, V first.id, V rows.id, V target.id]) (V r.id)) (by wlt) ?_) ?_
  · intro g' b' n₀ es₀ _ _
    bstep p4 e2
    refine (next_bwp evalId (by decide) h10 (by wlt) (by wlt) (by wlt) (by wall)).weaken ?_
    intro r _ _ _ ⟨_, hr, e3⟩
    exact ⟨by omega, hr, fun tr => e3 tr⟩
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h11
  bstep left h12
  bstep again h13
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun _ => Dict H Q mem → Rows H Q ((dwAt 6).v V) (V left.id).toNat (V after.id).toNat (V target.id).toNat) (by wlt) ?_) ?_
  · intro g' b' n₀ es₀ _ _
    refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun r => ∃ n1 n2 : Word, EvalC H Q mem 0#64 0#64 ([V 6, V 7, V 8, V 9] ++ [V 6, V 7, V 8, V 9] ++
        [V after.id, n2, n1, V first.id, V left.id, V target.id]) (V r.id)) (by wlt) ?_) ?_
    · intro g'' b'' n₁ es₁ _ _
      refine SemBWP.step (bwp_consReadW (by wlt)) ?_
      intro w _ _ _ ⟨_, _, _, _, _⟩
      bstep q1 e1
      refine (call_bwp evalId (by decide) h10 (by wlt) (by wlt) (by wlt) (by wall)).weaken ?_
      intro r _ _ _ ⟨_, hr, e3⟩
      exact ⟨by omega, hr, fun tr => ⟨V w.1.id, V w.2.id, e3 tr⟩⟩
    intro r' _ _ _ ⟨_, _, e1⟩
    bstep done e2
    refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => V after.id = V target.id) (by wlt) ?_) ?_
    · intro g'' b'' n₁ es₁ _ _
      refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
      intro _ _ _ _ ⟨_, _, e⟩
      exact ⟨by omega, trivial, e⟩
    intro _ _ _ _ ⟨_, _, e3⟩
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun tr d => ?_⟩
    have e1 := e1 tr
    have e3 := e3 tr
    rw [h13, bit_mask] at e1
    rw [e2, h13, mask_not, bit_mask] at e3
    by_cases z : V left.id = 0#64
    · rw [z, e3 (by simp [z])]; exact .done _
    · obtain ⟨n1, n2, e⟩ := e1 (by simp [z])
      obtain ⟨gs, hash, sat, rest⟩ := e d z
      have pos : (V left.id).toNat = (V left.id).toNat - 1 + 1 := by
        have : (V left.id).toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
        omega
      rw [pos]
      exact .row gs _ hash sat rest
  intro r' _ _ _ ⟨_, _, hr'⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, _⟩ d nz
  obtain ⟨x, hx, ix⟩ := ha d
  obtain ⟨y, hy, iy⟩ := hb d
  obtain ⟨z, hz, iz⟩ := hc d
  obtain ⟨build, final⟩ := ho d
  have key : (dwAt 2).v V = dgAt cs 0 := dw_cs hv 0 (by decide)
  have all : (dwAt 6).v V = dgAt cs 4 := dw_cs hv 4 (by decide)
  have v8 : V before.id = cs.getD 8 0#64 := c8.trans (hv 8 (by decide))
  have v9 : V after.id = cs.getD 9 0#64 := c9.trans (hv 9 (by decide))
  have v10 : V ws.id = cs.getD 10 0#64 := c10.trans (hv 10 (by decide))
  have v12 : V rows.id = cs.getD 12 0#64 := c12.trans (hv 12 (by decide))
  have v13 : V target.id = cs.getD 13 0#64 := c13.trans (hv 13 (by decide))
  have va := va x ix
  have vb := vb y iy
  have vc := vc z iz
  have sat : gateSat (V before.id).toNat (V after.id).toNat (wits mem (V ws.id)) (gateOf prod x y z) := by
    have hmul := hmul rfl
    have hadd := hadd rfl
    rw [hprod, bit_mask] at hmul
    rw [h9, hprod, mask_not, bit_mask] at hadd
    cases prod with
    | true => show PanZk.ZkLean.VkRefinement.mul _ _ = _; rw [mul_eq, ← va, ← vb, ← vc]; exact hmul rfl
    | false => show PanZk.ZkLean.VkRefinement.add _ _ = _; rw [add_eq, ← va, ← vb, ← vc]; exact hadd rfl
  rw [hmore, bit_mask] at hr
  rw [h11, hmore, mask_not, bit_mask] at hr'
  rw [← v8, ← v9, ← v10, ← v12, ← v13, ← key, ← all]
  cases more with
  | false =>
    refine ⟨.cons (gateOf prod x y z) .nil, build x y z .nil hx hy hz (final rfl), ⟨sat, trivial⟩, ?_⟩
    have e : (V rows.id).toNat - 1 = (V left.id).toNat := by
      have := (V rows.id).isLt
      have : (V rows.id).toNat ≠ 0 := fun h => nz (v12 ▸ BitVec.eq_of_toNat_eq h)
      rw [h12, h3, BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64; omega
    rw [e]; exact hr' rfl rfl d
  | true =>
    obtain ⟨l, hl, sl, rest⟩ := hr rfl rfl d (fun e => nz (v12 ▸ e))
    exact ⟨.cons (gateOf prod x y z) l, build x y z l hx hy hz hl, ⟨sat, sl⟩, rest⟩

#assert_std_axioms measure_bwp eval_bwp

end PanZk.Zkvm.SolanaSquared.Contract
