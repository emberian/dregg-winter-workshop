-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmParts

/-! # The parts of a lane that read the order and take one step of its walk -/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem orderM_bwp {lim_ op : W .u64} (el : V lim_.id = 0x4000000000000000#64) (h0 : lim_.id < n) (h1 : op.id < n) :
    SemBWP mem sponge CallOk V g true n es (orderM lim_ op) (fun r n' _ => n ≤ n' ∧
      (r.1.Lt n' ∧ (r.2.1.1.id < n' ∧ r.2.1.2.id < n') ∧ r.2.2.1.id < n' ∧ r.2.2.2.id < n') ∧
      (V r.1.b.id).toNat < lim ∧ V r.2.2.1.id = maskOf ((V r.1.a.id).getLsbD 0) ∧ V r.2.2.2.id = maskOf ((V r.1.a.id >>> 1).getLsbD 0) ∧
      orderAt mem (V op.id) = ⟨(V r.1.a.id).getLsbD 0, (V r.1.b.id).toNat, (V r.1.c.id).toNat,
        if (V r.1.a.id >>> 1).getLsbD 0 then some (two (V r.2.1.1.id) (V r.2.1.2.id)) else none⟩) := by
  unfold orderM
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, ho, eo⟩
  have eo := eo rfl
  have ⟨_, _, _, _⟩ := ho
  bstep op₁ g1
  refine (bwp_consReadW (by wlt)).step ?_
  intro l _ _ _ ⟨_, _, _, el', _⟩
  have el' := el' rfl
  dsimp only [W.toConsPtr] at el' ⊢
  bstep u₀ small
  bstep sell e0
  bstep how e1
  bstep limited e2
  rw [el] at small
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, ⟨by wlt, by wlt⟩, by wlt, by wlt⟩, small, e0, by rw [e2, e1]; rfl, ?_⟩
  rw [g1] at el'
  unfold orderAt orderOf limitAt Slip.two
  simp only [← eo, DW.v]
  cases h : (V o.a.id >>> 1).getLsbD 0
  · simp
  · simp [el'.1, el'.2]

theorem below2 {a b : W .u64} {k : Nat} (h : a.id < k) (h' : b.id < k) : Below [a, b] k := .cons h (.cons h' .nil)

theorem aimM_bwp {zero one tick s : W .u64} {sell : W .mask} {sb : Bool} {ts : List Dg} (z : V zero.id = 0#64) (o : V one.id = 1#64)
    (e0 : V sell.id = maskOf sb) (h0 : zero.id < n) (h1 : one.id < n) (h2 : sell.id < n) (h3 : tick.id < n) (h4 : s.id < n)
    (hrd : Reads mem ticksAt ts) (hlen : ts.length < lim) (ht : (V tick.id).toNat + 1 < ts.length) :
    SemBWP mem sponge CallOk V g true n es (aimM zero one sell tick s) (fun r n' _ => n ≤ n' ∧
      (r.1.id < n' ∧ r.2.1.Lt n' ∧ r.2.2.1.Lt n' ∧ r.2.2.2.id < n') ∧ (V r.1.id).toNat = (V tick.id).toNat + 1 ∧
      tickAt (ticksOf ts) (nextTick sb (V tick.id).toNat) = tickOf (r.2.1.v V) ∧ (V r.2.2.1.b.id).toNat < 4294967296 ∧
      ∃ cb, V r.2.2.2.id = maskOf cb ∧
        (cb = true → two (V r.2.2.1.a.id) (V r.2.2.1.b.id) = two (V r.2.1.a.id) (V r.2.1.b.id)) ∧
        (cb = false → if sb then two (V r.2.1.a.id) (V r.2.1.b.id) < two (V r.2.2.1.a.id) (V r.2.2.1.b.id)
          else two (V r.2.2.1.a.id) (V r.2.2.1.b.id) < two (V r.2.1.a.id) (V r.2.1.b.id))) := by
  have bs : (V sell.id).getLsbD 0 = sb := by rw [e0, maskOf_getLsbD_zero]
  unfold lim at hlen
  unfold aimM
  bstep up e4
  bstep j e5
  bstep j₂ e6
  bstep tp e7
  have up_ : (V up.id).toNat = (V tick.id).toNat + 1 := by
    rw [e4, o]; exact add_word (by rw [toNat1]; omega)
  have j_ : (V j.id).toNat = nextTick sb (V tick.id).toNat := by
    rw [e5, bs]
    cases sb
    · exact up_
    · rfl
  have j_lt : nextTick sb (V tick.id).toNat < ts.length := by unfold nextTick; split <;> omega
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro tk _ _ _ ⟨_, htk, etk⟩
  have ⟨_, _, _, _⟩ := htk
  have etk : tk.v V = ts.getD (nextTick sb (V tick.id).toNat) Dg.zero := by
    rw [etk rfl, e7, e6, ← Reads.get hrd j_lt, BitVec.add_comm, ← j_]
    congr 2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro x _ _ _ ⟨_, hx, _⟩
  have ⟨_, _, _, _⟩ := hx
  bstep high_ k4
  bstep u₁ xhigh
  bstep e₀ q0
  bstep e₁ q1
  bstep cross q2
  rw [q0, q1, maskOf_and_val'] at q2
  refine (muxL_bwp [tk.a, tk.b] [x.a, x.b] (by omega) (below2 (by omega) (by omega)) (below2 (by omega) (by omega)) rfl).step ?_
  intro from_ _ _ _ ⟨_, hf, lf, ef⟩
  have ef := muxL_val bs ef
  refine (muxL_bwp [x.a, x.b] [tk.a, tk.b] (by omega) (below2 (by omega) (by omega)) (below2 (by omega) (by omega)) rfl).step ?_
  intro to_ _ _ _ ⟨_, hto, lto, eto⟩
  have eto := muxL_val bs eto
  refine (ltL_bwp z o (by omega) (by omega) (hf.mono (by omega)) hto (by rw [lf, lto]; rfl)).step ?_
  intro short _ _ _ ⟨_, _, esh⟩
  bstep ok₀ q3
  bstep u₂ q4
  rw [q3, q2, esh, maskOf_or_val, maskOf_getLsbD_zero, ef, eto, val_two, val_two] at q4
  rw [k4] at xhigh
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by dlt, by dlt, by wlt⟩, up_, by rw [ticksOf_get _ _ j_lt, etk], xhigh, _, q2, ?_, ?_⟩
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [h.1, h.2]
  · intro h
    rw [h, Bool.false_or, decide_eq_true_eq] at q4
    cases sb <;> simpa using q4

/-- What `reachM` says: `rem` left at `cur`, the walk is one step to `new`, and then ended or on its way. -/
structure Reached (ts : List Tick) (sb : Bool) (limit : Option Nat) (cur : Spot) (rem din dout : Nat) (lv : Bool) (new : Spot) : Prop where
  fits : din ≤ rem
  out : dout < lim
  walks : ∀ out, walk ts sb limit (room ts.length sb cur.tick) cur rem out =
    if lv then if din = rem then some (new, out + dout) else walk ts sb limit (room ts.length sb new.tick) new (rem - din) (out + dout)
    else none
  placed : lv = true → Placed ts new

set_option maxHeartbeats 400000 in
theorem reachM_bwp {zero one lim_ l0 l1 last s rem : W .u64} {sell limited : W .mask} {cur : DW} {sb lb : Bool} {ts : List Dg}
    (z : V zero.id = 0#64) (o : V one.id = 1#64) (el : V lim_.id = 0x4000000000000000#64) (e0 : V sell.id = maskOf sb)
    (e2 : V limited.id = maskOf lb) (h0 : zero.id < n) (h1 : one.id < n) (h2 : lim_.id < n) (h3 : sell.id < n) (h4 : limited.id < n)
    (hc : cur.Lt n) (h5 : l0.id < n) (h6 : l1.id < n) (h7 : last.id < n) (h8 : s.id < n) (h9 : rem.id < n)
    (hrd : Reads mem ticksAt ts) (hlen : ts.length < lim) (hlast : (V last.id).toNat + 1 = ts.length) (rise : Rise 0 (ticksOf ts))
    (pl : Placed (ticksOf ts) (spotOf (cur.v V))) :
    SemBWP mem sponge CallOk V g true n es (reachM zero one lim_ sell limited cur l0 l1 last s rem) (fun r n' _ => n ≤ n' ∧
      (r.1.id < n' ∧ r.2.1.id < n' ∧ r.2.2.1.id < n' ∧ r.2.2.2.1.Lt n' ∧ r.2.2.2.2.id < n') ∧
      ∃ lv new, V r.2.2.1.id = maskOf lv ∧ (lv = true → spotOf (r.2.2.2.1.v V) = new) ∧
        Reached (ticksOf ts) sb (if lb then some (two (V l0.id) (V l1.id)) else none) (spotOf (cur.v V)) (V rem.id).toNat (V r.1.id).toNat
          (V r.2.1.id).toNat lv new) := by
  obtain ⟨_, _, _, _⟩ := hc
  have tick_lt : (V cur.d.id).toNat + 1 < ts.length := by have := pl.tick; rwa [ticksOf_length] at this
  unfold reachM
  refine (aimM_bwp z o e0 (by omega) (by omega) (by omega) (by omega) (by omega) hrd hlen tick_lt).step ?_
  intro aim _ _ _ ⟨_, ⟨_, htk, hx, _⟩, up_, tick_, xhigh, cb, q2, at0, sh0⟩
  have ⟨_, _, _, _⟩ := htk
  have ⟨_, _, _, _⟩ := hx
  dsimp only
  have target_ : target (ticksOf ts) sb (spotOf (cur.v V)) = two (V aim.2.1.a.id) (V aim.2.1.b.id) := congrArg Tick.price tick_
  rw [← target_] at at0 sh0
  have curhigh : (V cur.b.id).toNat < 4294967296 := by
    have h : two (V cur.a.id) (V cur.b.id) ≤ (tickAt (ticksOf ts) ((V cur.d.id).toNat + 1)).price := pl.hi
    have tl : (V cur.d.id).toNat + 1 < (ticksOf ts).length := by rw [ticksOf_length]; exact tick_lt
    have t := (Rise.get rise tl).2
    unfold high at t
    unfold two at h
    omega
  refine (moveM_bwp z o el e0 q2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) curhigh xhigh).step ?_
  intro mv _ _ _ ⟨_, ⟨_, _⟩, outlim, l0', l1', e, m⟩
  rw [val_two, val_two] at m
  refine (passM_bwp o el e0 q2 (by dlt) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pl up_
    (by rw [ticksOf_length]; exact hlast) (congrArg Tick.net tick_).symm).step ?_
  intro ps _ _ _ ⟨_, ⟨_, hnew⟩, p1, p2⟩
  refine (pastM_bwp z o e0 e2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro past_ _ _ _ ⟨_, _, p3⟩
  bstep within e11
  bstep live e12
  rw [e11, p3, p1, mask_not, maskOf_and_val'] at e12
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by dlt, by wlt⟩, _, _, e12, fun h => p2 (Bool.and_eq_true _ _ ▸ h).2, m.fits, outlim,
    fun out => (walk_step rise pl m at0 sh0).1, fun h => (walk_step (limit := none) (out := 0) rise pl m at0 sh0).2 (Bool.and_eq_true _ _ ▸ h).2⟩

#assert_std_axioms orderM_bwp aimM_bwp reachM_bwp

end PanZk.Zkvm.ProofFission.Clmm
