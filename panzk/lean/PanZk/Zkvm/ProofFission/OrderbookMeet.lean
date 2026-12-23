-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookParts

/-! # `meetM` is one step of a taker's walk -/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.ProofFission.Clmm (mask_not)

set_option autoImplicit false

theorem left_set : ∀ {l : List Slot} {i : Nat} {s t : Slot}, l[i]? = some s → s.qty ≠ 0 → t.qty = 0 → left l = left (l.set i t) + 1
  | [], _, _, _, h, _, _ => by simp at h
  | x :: l, 0, s, t, h, hs, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    have a : decide (x.qty ≠ 0) = true := decide_eq_true hs
    have b : decide (t.qty ≠ 0) = false := decide_eq_false (fun h => h ht)
    unfold left
    rw [List.set_cons_zero, List.filter_cons, List.filter_cons, a, b]
    simp
  | x :: l, i + 1, s, t, h, hs, ht => by
    have := left_set (l := l) (i := i) (s := s) (t := t) (by simpa using h) hs ht
    unfold left at this ⊢
    rw [List.set_cons_succ, List.filter_cons, List.filter_cons]
    split
    · rw [List.length_cons, List.length_cons]; omega
    · exact this

theorem meets_qty {s : Slot} {sell : Bool} (h : s.meets sell = true) : s.qty ≠ 0 := by
  unfold Slot.meets at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- **One lane is one step of the walk**, with the numbers of quotes that are left before and after. -/
theorem sweep_step {sell : Bool} {limit : Option Nat} {l : List Slot} {i : Nat} {s : Slot} (h : scan sell l 0 none = some (i, s)) (rem out : Nat) :
    sweep sell limit (left l) l rem out =
      if beyond sell limit s.price || !decide (s.owed + give sell s rem < lim) then none
      else if give sell s rem = rem then some (l.set i (s.hit sell rem), out + get_ sell s rem)
      else sweep sell limit (left (l.set i (s.hit sell rem))) (l.set i (s.hit sell rem)) (rem - give sell s rem) (out + get_ sell s rem) := by
  have e : left l = (left l - 1) + 1 := by unfold left; omega
  rw [e, sweep, h]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i on
      obtain ⟨at_, m, _⟩ := scan_some h
      have := left_set at_ (meets_qty m) (used_up on)
      rw [show left l - 1 = left (l.set i (s.hit sell rem)) by omega]

theorem sweep_none {sell : Bool} {limit : Option Nat} {l : List Slot} (h : scan sell l 0 none = none) (rem out : Nat) :
    sweep sell limit (left l) l rem out = none := by
  have e : left l = (left l - 1) + 1 := by unfold left; omega
  rw [e, sweep, h]

/-- What `meetM` says: the walk is one step to `new`, and then ended or on its way; `lv` when it is not refused. -/
structure Met (sb : Bool) (limit : Option Nat) (l : List Slot) (rem din dout : Nat) (lv : Bool) (new : List Slot) : Prop where
  walks : ∀ out, sweep sb limit (left l) l rem out =
    if lv then if din = rem then some (new, out + dout) else sweep sb limit (left new) new (rem - din) (out + dout) else none
  fits : lv = true → din ≤ rem
  ok : lv = true → ∀ s ∈ new, Slot.Ok s

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

set_option maxHeartbeats 600000 in
theorem meetM_bwp {zero lim_ limit rem x : W .u64} {sell limited f : W .mask} {sb lb fb : Bool} {work : List SW} (el : V lim_.id = 0x4000000000000000#64)
    (e0 : V sell.id = maskOf sb) (e1 : V limited.id = maskOf lb) (e2 : V f.id = maskOf fb) (h0 : zero.id < n) (h1 : lim_.id < n) (h2 : sell.id < n)
    (h3 : limited.id < n) (h4 : f.id < n) (h5 : limit.id < n) (h6 : rem.id < n) (h7 : x.id < n) (hw : LtS work n)
    (len : work.length < 4294967296) (ok : ∀ s ∈ slotsOf (vs V work), Slot.Ok s) (rl : (V rem.id).toNat < lim) :
    SemBWP mem sponge CallOk V g true n es (meetM zero lim_ sell limited f limit rem x work) (fun r n' _ => n ≤ n' ∧
      (r.1.id < n' ∧ r.2.1.id < n' ∧ r.2.2.1.id < n' ∧ LtS r.2.2.2 n') ∧ Twin r.2.2.2 work ∧
      ∃ lv, V r.2.2.1.id = maskOf lv ∧ Met sb (if lb then some (V limit.id).toNat else none) (slotsOf (vs V work)) (V rem.id).toNat
        (V r.1.id).toNat (V r.2.1.id).toNat lv (slotsOf (vs V r.2.2.2))) := by
  unfold meetM
  refine (SemBWP.of_semWP wp_falseW).step ?_
  intro none_ _ _ _ ⟨_, _, _, k0⟩
  refine (scanM_bwp e0 work 0 ⟨none_, ⟨sell.id⟩, zero, zero, zero, zero⟩ none (by omega) (hw.mono (by omega))
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩ k0).step ?_
  intro b _ _ _ ⟨_, ⟨_, _, _, _, _, _⟩, best, hb, sc⟩
  bone (wp_xorW (by wlt) (by wlt)) with p k1
  -- The quote, if there is one.
  let s : Slot := ⟨0, (V p.id).toNat, (V b.qty.id).toNat, 0, (V b.owed.id).toNat, false⟩
  refine (fillM_bwp (s := s) e0 e2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl).step ?_
  intro r _ _ _ ⟨_, ⟨_, _, _⟩, r1, r2, r3⟩
  bstep owed k2
  bone (wp_ltW (by wlt) (by wlt)) with fits k3
  bstep u k4
  bstep v k5
  bone (wp_ltW (by wlt) (by wlt)) with lt k6
  bstep past k7
  bstep within k8
  bstep l₁ k9
  bstep live k10
  have eb : V b.found.id = maskOf best.isSome := by
    cases best with
    | none => exact hb
    | some y => exact hb.1
  refine (setM_bwp eb work 0 (by omega) (by omega) (by omega) (by omega) (by omega) (hw.mono (by omega))).step ?_
  intro w _ _ _ ⟨_, hw', tw, ew⟩
  -- The masks.
  have past_ : V past.id = maskOf (beyond sb (if lb then some (V limit.id).toNat else none) (V p.id).toNat) := by
    rw [e0, maskOf_getLsbD_zero] at k4 k5
    rw [k7, k6, k4, k5, e1, maskOf_and_val']
    congr 1
    cases sb <;> cases lb <;> simp [beyond]
  have fits_ : V fits.id = maskOf (decide ((V owed.id).toNat < lim)) := by rw [k3, el]; rfl
  have live_ : V live.id = maskOf ((best.isSome && !beyond sb (if lb then some (V limit.id).toNat else none) (V p.id).toNat) &&
      decide ((V owed.id).toNat < lim)) := by
    rw [k10, k9, k8, past_, fits_, eb, mask_not, maskOf_and_val', maskOf_and_val']
  refine .pure fun _ _ _ => ⟨by wlt, ⟨by wlt, by wlt, by wlt, hw'⟩, tw, _, live_, ?_⟩
  cases best with
  | none =>
    have sc : scan sb (slotsOf (vs V work)) 0 none = none := sc
    simp only [Option.isSome_none, Bool.false_and]
    exact ⟨fun out => by rw [sweep_none sc]; rfl, fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true⟩
  | some y =>
    obtain ⟨i, w₀⟩ := y
    obtain ⟨_, q1, _, q3, q4, q5, hm⟩ := hb
    have sc : scan sb (slotsOf (vs V work)) 0 none = some (i, w₀.slot) := sc
    obtain ⟨at_, _, _⟩ := scan_some sc
    have il : i < 4294967296 := by
      have := (List.getElem?_eq_some_iff.1 at_).1
      simp only [slotsOf, vs, List.length_map] at this; omega
    have price_ : V p.id = w₀.price := by
      rw [k1, q1]; show w₀.price ^^^ maskOf sb ^^^ V sell.id = _
      rw [e0, xor_cancel]
    have hq : s.qty = w₀.slot.qty := congrArg BitVec.toNat q3
    have hp : s.price = w₀.slot.price := congrArg BitVec.toNat price_
    have gv : give sb s (V rem.id).toNat = give sb w₀.slot (V rem.id).toNat := by unfold give whole; rw [hp, hq]
    have ge : get_ sb s (V rem.id).toNat = get_ sb w₀.slot (V rem.id).toNat := by unfold get_; rw [gv]; unfold whole; rw [hp, hq]
    have o := ok _ (List.mem_of_getElem? at_)
    have gl := give_le sb w₀.slot (V rem.id).toNat
    rw [gv] at r1 r3
    rw [ge] at r2 r3
    rw [hq] at r3
    have owed_ : (V owed.id).toNat = w₀.slot.owed + give sb w₀.slot (V rem.id).toNat := by
      have a := o.owed
      have c : (V b.owed.id).toNat = w₀.slot.owed := congrArg BitVec.toNat q4
      unfold lim at a rl
      rw [k2, add_word (by rw [c, r1]; omega), c, r1]
    have new_ : slotsOf (vs V w) = (slotsOf (vs V work)).set i (w₀.slot.hit sb (V rem.id).toNat) := by
      rw [ew, Option.isSome_some, ite_eq_left rfl, q5, w64_toNat (by omega)]
      have m := setAt_map SlotW.slot (fun w : SlotW => { w with qty := V r.2.2.id, owed := V owed.id })
        (fun t : Slot => { t with qty := (V r.2.2.id).toNat, owed := (V owed.id).toNat }) (fun _ => rfl) i (vs V work) 0
      refine m.trans ?_
      have a := setAt_set (fun t : Slot => { t with qty := (V r.2.2.id).toNat, owed := (V owed.id).toNat }) (k := 0) at_
      rw [Nat.zero_add] at a
      refine a.trans ?_
      congr 1
      unfold Slot.hit Slot.less
      rw [r3, owed_]
    simp only [Option.isSome_some, Bool.true_and]
    have pr : (V p.id).toNat = w₀.slot.price := congrArg BitVec.toNat price_
    rw [new_, r1, r2, owed_, pr]
    refine ⟨fun out => ?_, fun _ => gl, fun h t mt => ?_⟩
    · rw [sweep_step sc]
      cases beyond sb (if lb = true then some (V limit.id).toNat else none) w₀.slot.price <;>
        cases decide (w₀.slot.owed + give sb w₀.slot (V rem.id).toNat < lim) <;> rfl
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_or_eq_of_mem_set mt with mt | rfl
      · exact ok t mt
      · exact ⟨o.price, Nat.lt_of_le_of_lt (Nat.sub_le _ _) o.qty, o.seq, h.2⟩

/-- What is known before a program runs. -/
theorem bwp_intro {P : Prop} {α : Type} {m : SemM α} {Post : α → Nat → ESt → Prop} {gVal : Bool}
    (h : P → SemBWP mem sponge CallOk V g gVal n es m Post) : SemBWP mem sponge CallOk V g gVal n es m (fun r k s => P → Post r k s) :=
  ⟨fun a b c d e f p => (h p).hold a b c d e f⟩

theorem readOpM_bwp {op : W .u64} (h : op.id < n) :
    SemBWP mem sponge CallOk V g true n es (readOpM op) (fun r n' _ => n ≤ n' ∧ (r.1.Lt n' ∧ r.2.id < n') ∧ r.1.v V = recAt mem (V op.id) ∧
      V r.2.id = (mem (V op.id + 2#64)).1) := by
  unfold readOpM
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, ho, eo⟩
  bstep op₁ g1
  refine (bwp_consReadW (by wlt)).step ?_
  intro m _ _ _ ⟨_, _, _, em, _⟩
  have em := em rfl
  dsimp only [W.toConsPtr] at em ⊢
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, eo rfl, by rw [em.1, g1]⟩

theorem slots_length (l : List SW) : (slotsOf (vs V l)).length = l.length := by simp only [slotsOf, vs, List.length_map]

#assert_std_axioms sweep_step meetM_bwp readOpM_bwp

end PanZk.Zkvm.ProofFission.Lob
