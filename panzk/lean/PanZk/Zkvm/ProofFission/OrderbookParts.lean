-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookScan

/-!
# What an order book's words stand for, and its contracts

The arithmetic of a trade and of a slot's balances (`fillM`, `holdsM`, `turnM`), an operation as it is read, what passes from lane to lane
(`Cx`), and what a run from each region says (`lobContracts`).
-/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.ProofFission.Clmm (mask_not word_ne_zero toNat0 toNat1 ceilDiv_of div_of lt_ceilDiv feeIn)

set_option autoImplicit false

theorem scale_word : (w64 scale).toNat = scale := by decide

theorem cost_of {p q x r : Nat} (h : q * p + r = x * scale) (l : r < scale) : cost p q = x := by
  unfold cost; exact ceilDiv_of h l
theorem worth_of {p q x r : Nat} (h : x * scale + r = q * p) (l : r < scale) : worth p q = x := by
  unfold worth; exact div_of h.symm l

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

set_option maxHeartbeats 400000 in
/-- **A quotient of a trade is the trade's.** -/
theorem fillM_bwp {sell f : W .mask} {p q rem x : W .u64} {sb fb : Bool} {s : Slot} (e0 : V sell.id = maskOf sb) (ef : V f.id = maskOf fb)
    (h0 : sell.id < n) (h1 : f.id < n) (h2 : p.id < n) (h3 : q.id < n) (h4 : rem.id < n) (h5 : x.id < n) (hp : (V p.id).toNat = s.price)
    (hq : (V q.id).toNat = s.qty) :
    SemBWP mem sponge CallOk V g true n es (fillM sell f p q rem x) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.1.id < n' ∧ r.2.2.id < n') ∧
      (V r.1.id).toNat = give sb s (V rem.id).toNat ∧ (V r.2.1.id).toNat = get_ sb s (V rem.id).toNat ∧
      (V r.2.2.id).toNat = s.qty - (if sb then give sb s (V rem.id).toNat else get_ sb s (V rem.id).toNat)) := by
  unfold fillM
  bstep sc e1
  bone (wp_leW (by wlt) (by wlt)) with le e2
  bstep least e3
  bstep qx e4
  bstep a e5
  bstep b e6
  bstep xr e7
  bstep c e8
  bstep d e9
  bstep bp e10
  bstep bound e11
  refine (restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, _, r, eq, lt⟩
  bone (wp_leW (by wlt) (by wlt)) with i₁ e12
  bone (wp_ltW (by wlt) (by wlt)) with i₂ e13
  bstep i e14
  bstep ok e15
  bstep u e16
  bstep gone e17
  bstep left e18
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt⟩, ?_⟩
  rw [e2, maskOf_getLsbD_zero] at e3
  simp only [decide_eq_true_eq] at e3
  rw [ef, maskOf_getLsbD_zero] at e4 e7 e10 e14
  rw [e0, maskOf_getLsbD_zero] at e5 e6 e8 e9 e11 e17
  cases sb with
  | true =>
    simp only [ite_true] at e5 e6 e8 e9 e11 e17 ⊢
    rw [e5, e6, e8, e9, e1, hp, scale_word] at eq
    rw [e11, e1, scale_word] at lt
    have gv : (V c.id).toNat = give true s (V rem.id).toNat := by
      rw [e8, e3]
      unfold give whole
      simp only [ite_true, decide_eq_true_eq, ← hq]
      split <;> rfl
    have ge : (V a.id).toNat = get_ true s (V rem.id).toNat := by
      unfold get_; rw [ite_eq_left rfl, ← gv, e8, e5]
      exact (worth_of eq lt).symm
    have le_ : give true s (V rem.id).toNat ≤ s.qty := by
      unfold give whole; simp only [ite_true, decide_eq_true_eq]; split <;> omega
    exact ⟨gv, ge, by rw [e18, e17, sub_word (by rw [gv, hq]; exact le_), gv, hq]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at e5 e6 e8 e9 e11 e17 ⊢
    rw [e15, e14, e0, e13, e12] at e16
    cases fb with
    | true =>
      simp only [ite_true] at e4 e7 e10 e16
      rw [maskOf_or_val, maskOf_getLsbD_zero, Bool.false_or, decide_eq_true_eq] at e16
      rw [e5, e6, e8, e9, e1, e4, e7, hp, hq, scale_word] at eq
      rw [e11, e10, e1, scale_word] at lt
      have co := cost_of eq lt
      have w : whole false s (V rem.id).toNat = true := by
        unfold whole; rw [ite_eq_right Bool.false_ne_true, co]; exact decide_eq_true e16
      have gv : (V c.id).toNat = give false s (V rem.id).toNat := by
        unfold give; rw [w, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, co, e8, e7]
      have ge : (V a.id).toNat = get_ false s (V rem.id).toNat := by
        unfold get_; rw [w, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, e5, e4, hq]
      exact ⟨gv, ge, by rw [e18, e17, sub_word (by rw [e5, e4]; exact Nat.le_refl _), ← ge, hq]⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at e4 e7 e10 e16
      rw [maskOf_or_val, maskOf_getLsbD_zero, Bool.false_or, decide_eq_true_eq] at e16
      rw [e5, e6, e8, e9, e1, e4, e7, hp, scale_word] at eq
      rw [e11, e10, hp] at lt
      have di : (V rem.id).toNat * scale / s.price = (V x.id).toNat := div_of eq.symm lt
      have w : whole false s (V rem.id).toNat = false := by
        unfold whole; rw [ite_eq_right Bool.false_ne_true]
        refine decide_eq_false (Nat.not_le.2 ?_)
        unfold cost
        refine (lt_ceilDiv scale_pos).2 ?_
        rw [hq] at e16
        have : ((V x.id).toNat + 1) * s.price ≤ s.qty * s.price := Nat.mul_le_mul_right _ e16
        rw [Nat.succ_mul] at this
        omega
      have gv : (V c.id).toNat = give false s (V rem.id).toNat := by
        unfold give; rw [w, ite_eq_right Bool.false_ne_true, e8, e7]
      have ge : (V a.id).toNat = get_ false s (V rem.id).toNat := by
        unfold get_; rw [w, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, di, e5, e4]
      exact ⟨gv, ge, by rw [e18, e17, sub_word (by rw [e5, e4]; exact Nat.le_of_lt e16), ← ge, hq]⟩

/-- What a slot holds. -/
theorem holdsM_bwp {zero price qty owed x : W .u64} {ask : W .mask} {s : Slot} (ea : V ask.id = maskOf s.ask)
    (h0 : zero.id < n) (h1 : ask.id < n) (h2 : price.id < n) (h3 : qty.id < n) (h4 : owed.id < n) (h5 : x.id < n)
    (hp : (V price.id).toNat = s.price) (hq : (V qty.id).toNat = s.qty) (ho : (V owed.id).toNat = s.owed) :
    SemBWP mem sponge CallOk V g true n es (holdsM zero ask price qty owed x) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      (V r.1.id).toNat = s.quoteIn ∧ (V r.2.id).toNat = s.baseIn ∧ (V r.1.id = V owed.id ∨ V r.1.id = V x.id)) := by
  unfold holdsM
  bstep sc e1
  bstep q e2
  refine (restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, _, r, eq, lt⟩
  bstep a e3
  bstep b e4
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_⟩
  rw [ea, maskOf_getLsbD_zero] at e2 e3 e4
  rw [e1, scale_word] at eq lt
  cases h : s.ask with
  | true =>
    rw [h] at e3 e4
    simp only [ite_true] at e3 e4
    exact ⟨by rw [e3, ho, (Slot.offer h).1], by rw [e4, hq, (Slot.offer h).2], .inl e3⟩
  | false =>
    rw [h] at e2 e3 e4
    simp only [Bool.false_eq_true, ite_false] at e2 e3 e4
    rw [e2, hp, hq] at eq
    exact ⟨by rw [e3, (Slot.bid h).1, cost_of eq lt], by rw [e4, ho, (Slot.bid h).2], .inr e3⟩

theorem turnM_bwp {lim_ have_ apart old new : W .u64} (el : V lim_.id = 0x4000000000000000#64) (h0 : lim_.id < n) (h1 : have_.id < n)
    (h2 : apart.id < n) (h3 : old.id < n) (h4 : new.id < n) (hh : (V have_.id).toNat + (V apart.id).toNat < lim) (hn : (V new.id).toNat < lim) :
    SemBWP mem sponge CallOk V g true n es (turnM lim_ have_ apart old new) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      V r.2.id = maskOf (decide ((V have_.id).toNat + (V apart.id).toNat + (V new.id).toNat < lim) &&
        decide ((V old.id).toNat ≤ (V have_.id).toNat + (V new.id).toNat)) ∧
      ((V old.id).toNat ≤ (V have_.id).toNat + (V new.id).toNat →
        (V r.1.id).toNat = (V have_.id).toNat + (V new.id).toNat - (V old.id).toNat)) := by
  unfold lim at hh hn
  unfold turnM
  bstep a e1
  bstep h e2
  bone (wp_ltW (by wlt) (by wlt)) with fits e3
  bone (wp_leW (by wlt) (by wlt)) with covers e4
  bstep left e5
  bstep ok e6
  have a_ : (V a.id).toNat = (V have_.id).toNat + (V new.id).toNat := by rw [e1]; exact add_word (by omega)
  have h_ : (V h.id).toNat = (V have_.id).toNat + (V apart.id).toNat + (V new.id).toNat := by rw [e2, add_word (by omega), a_]; omega
  have ll : (0x4000000000000000#64 : Word).toNat = lim := rfl
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_, fun c => ?_⟩
  · rw [e6, e4, e3, maskOf_and_val', a_, h_, el, ll]
  · rw [e5, sub_word (by rw [a_]; exact c), a_]
end

/-! ## An operation, and what passes from lane to lane -/

/-- A maker's operation has bit `2` of its first word. -/
def isQuote (a : Word) : Bool := (a >>> 2).getLsbD 0

def opOf (k : Slip) : LobOp :=
  if isQuote k.x.a then .quote k.y.a.toNat k.x.d.toNat (k.x.a.getLsbD 0) k.x.b.toNat k.x.c.toNat
  else .take (k.x.a.getLsbD 0) k.x.b.toNat k.x.c.toNat (if k.two then some k.y.a.toNat else none)
def answerOf (k : Slip) : Answer := if isQuote k.x.a then .moved k.y.b.toInt k.y.c.toInt else .paid k.x.d.toNat

/-- The operation whose record is at `op`. -/
def opAt (mem : Heap) (op : Word) : LobOp := opOf ⟨recAt mem op, ⟨(mem (op + 2#64)).1, 0#64, 0#64, 0#64⟩⟩

structure Cx where
  res : Dg
  t : Dg
  acc : Dg
  s0 : Word
  s1 : Word
  cnt : Word
  next : Word
  used : Word
  gross : Word
  slots : List SlotW
  work : List SlotW

def CW.cx (V : Nat → Word) (c : CW) : Cx :=
  ⟨c.res.v V, c.t.v V, c.acc.v V, V c.s0.id, V c.s1.id, V c.cnt.id, V c.next.id, V c.used.id, V c.gross.id, vs V c.slots, vs V c.work⟩

def slotAt (cs : List Word) (i : Nat) : SlotW :=
  ⟨cs.getD (18 + 5 * i) 0#64, cs.getD (19 + 5 * i) 0#64, cs.getD (20 + 5 * i) 0#64, cs.getD (21 + 5 * i) 0#64, cs.getD (22 + 5 * i) 0#64⟩
def workAt (cs : List Word) (i : Nat) : SlotW :=
  { slotAt cs i with qty := cs.getD (58 + 2 * i) 0#64, owed := cs.getD (59 + 2 * i) 0#64 }

def Cx.of (cs : List Word) : Cx :=
  ⟨dgAt cs 0, dgAt cs 4, dgAt cs 8, cs.getD 12 0#64, cs.getD 13 0#64, cs.getD 14 0#64, cs.getD 15 0#64, cs.getD 16 0#64, cs.getD 17 0#64,
    (List.range slotCount).map (slotAt cs), (List.range slotCount).map (workAt cs)⟩

theorem len8 {α : Type} {l : List α} (h : l.length = 8) : ∃ a b c d e f g i, l = [a, b, c, d, e, f, g, i] := by
  match l, h with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨a, b, c, d, e, f, g, i, rfl⟩

/-- The wires a lane carries stand for what the next lane reads of them. -/
theorem cx_of (V : Nat → Word) {c : CW} (hs : c.slots.length = 8) (tw : Twin c.work c.slots) : Cx.of (c.wires.map fun w => V w.id) = c.cx V := by
  have hw : c.work.length = 8 := tw.length.trans hs
  obtain ⟨res, t, acc, s0, s1, cnt, next, used, gross, slots, work⟩ := c
  obtain ⟨a, b, c, d, e, f, g, i, rfl⟩ := len8 hs
  obtain ⟨a', b', c', d', e', f', g', i', rfl⟩ := len8 hw
  simp only [Twin, List.map_cons, List.map_nil, List.cons.injEq, SW.fixed, Prod.mk.injEq, and_true] at tw
  obtain ⟨⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, ⟨c₁, c₂, c₃⟩, ⟨d₁, d₂, d₃⟩, ⟨e₁, e₂, e₃⟩, ⟨f₁, f₂, f₃⟩, ⟨g₁, g₂, g₃⟩, i₁, i₂, i₃⟩ := tw
  simp only [CW.cx, vs, List.map_cons, List.map_nil, SW.v, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃, d₁, d₂, d₃, e₁, e₂, e₃, f₁, f₂, f₃, g₁, g₂, g₃,
    i₁, i₂, i₃]
  rfl

/-- All wires are defined before `n`. -/
structure CW.Lt (c : CW) (n : Nat) : Prop where
  res : c.res.Lt n
  t : c.t.Lt n
  acc : c.acc.Lt n
  s0 : c.s0.id < n
  s1 : c.s1.id < n
  cnt : c.cnt.id < n
  next : c.next.id < n
  used : c.used.id < n
  gross : c.gross.id < n
  slots : LtS c.slots n
  work : LtS c.work n

theorem CW.Lt.wires {c : CW} {n : Nat} (h : c.Lt n) : ∀ w ∈ c.wires, w.id < n := by
  intro w hw
  have d : ∀ {x : DW}, x.Lt n → w ∈ x.wires → w.id < n := by
    intro x hx m
    simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact hx.a
    · exact hx.b
    · exact hx.c
    · exact hx.d
  simp only [CW.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hw
  rcases hw with ((((m | m) | m) | m) | ⟨s, hs, m⟩) | ⟨s, hs, m⟩
  · exact d h.res m
  · exact d h.t m
  · exact d h.acc m
  · rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.s0
    · exact h.s1
    · exact h.cnt
    · exact h.next
    · exact h.used
    · exact h.gross
  · have := h.slots s hs
    simp only [SW.wires, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact this.maker
    · exact this.price
    · exact this.qty
    · exact this.key
    · exact this.owed
  · have := h.work s hs
    simp only [SW.moving, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact this.qty
    · exact this.owed

/-! ## Contracts -/

def bookOf (res : Dg) (next : Word) (slots : List SlotW) : Orderbook := ⟨poolOf res, next.toNat, slotsOf slots⟩

/-- The blocks of a book's commitment. -/
def blocksOf (res : Dg) (next : Word) (slots : List SlotW) : List Dg :=
  res :: ⟨next, 0#64, 0#64, lobPoolTag⟩ :: slots.flatMap fun s => [⟨s.maker, s.price, s.qty, s.key⟩, ⟨s.owed, 0#64, 0#64, 0#64⟩]

section
variable (H : Comp) (Q : Asked)

/-- What the last region returns: the book's commitment, and the outputs. -/
def End (mem : Heap) (res : Dg) (next : Word) (slots : List SlotW) (acc : Dg) (s0 s1 cnt ret : Word) : Prop :=
  ChainIn H Q Dg.zero (blocksOf res next slots) ∧ recAt mem (mem ret).1 = chain H (blocksOf res next slots) ∧
    (List.range 7).map (spineWord mem (mem ret).2) = cnt :: (res.a + res.c - s0) :: (res.b + res.d - s1) :: acc.words

/-- What of a taker's order goes to the book. -/
def netOf (t : Terms) (sell : Bool) (amount : Nat) : Nat := amount - (feeIn t sell).of amount

/-- What the operation `op` comes to when the slots are `work` on its way, `used` is what it put in and `gross` what it is owed. -/
def resumed (t : Terms) (b : Orderbook) (work : List Slot) (used gross : Nat) : LobOp → Orderbook × Answer
  | .take sell amount least limit =>
    let r := finish t b sell amount least (sweep sell limit (left work) work (netOf t sell amount - used) gross)
    (r.1, .paid r.2)
  | op => answer t b op

theorem resumed_idle (t : Terms) (b : Orderbook) (op : LobOp) : resumed t b b.slots 0 0 op = answer t b op := by
  cases op with
  | take sell amount least limit => rfl
  | quote => rfl

/-- An order has not put in more than it has. -/
def Within (t : Terms) (used : Nat) : LobOp → Prop
  | .take sell amount _ _ => used ≤ netOf t sell amount
  | .quote .. => True

theorem within_idle (t : Terms) (op : LobOp) : Within t 0 op := by cases op; exact Nat.zero_le _; trivial

/-- A run of lanes from the operation at `op`, which is on its way. The run may be at its end, and the operation is then not one of it. -/
def Run (mem : Heap) (op : Word) (x : Cx) (ret : Word) : Prop :=
  (bookOf x.res x.next x.slots).Ok → (termsOf x.t).Ok → (∀ s ∈ slotsOf x.work, Slot.Ok s) → Within (termsOf x.t) x.used.toNat (opAt mem op) →
    x.gross.toNat < lim →
    End H Q mem x.res x.next x.slots x.acc x.s0 x.s1 x.cnt ret ∨
    ∃ (k : Slip) (ks : List Slip) (res : Dg) (next : Word) (slots : List SlotW), k.Canon ∧ opOf k = opAt mem op ∧
      (resumed (termsOf x.t) (bookOf x.res x.next x.slots) (slotsOf x.work) x.used.toNat x.gross.toNat (opAt mem op)).2 = answerOf k ∧
      (∀ ht : (termsOf x.t).Ok, (lob (termsOf x.t) ht).Took opOf answerOf
        (resumed (termsOf x.t) (bookOf x.res x.next x.slots) (slotsOf x.work) x.used.toNat x.gross.toNat (opAt mem op)).1 ks (bookOf res next slots)) ∧
      ChainIn H Q x.acc (flat (k :: ks)) ∧
      End H Q mem res next slots (chainFrom H x.acc (flat (k :: ks))) x.s0 x.s1 (x.cnt + w64 (k :: ks).length) ret

/-- **What a run says**: a book under `pre`, operations that take it to another, and the outputs. -/
def Batch (mem : Heap) (pre t : Dg) (ret : Word) : Prop :=
  ∃ (res : Dg) (next : Word) (slots : List SlotW) (ks : List Slip) (res' : Dg) (next' : Word) (slots' : List SlotW),
    ChainIn H Q Dg.zero (blocksOf res next slots) ∧ chain H (blocksOf res next slots) = pre ∧ (bookOf res next slots).Ok ∧ (termsOf t).Ok ∧
    (∀ ht : (termsOf t).Ok, (lob (termsOf t) ht).Took opOf answerOf (bookOf res next slots) ks (bookOf res' next' slots')) ∧
    ChainIn H Q Dg.zero (flat ks) ∧ End H Q mem res' next' slots' (chain H (flat ks)) (res.a + res.c) (res.b + res.d) (w64 ks.length) ret

def lobContracts : BookContracts lobFissionBook
  | 0, mem, _, _, cs, ret => Batch H Q mem (dgAt cs 0) (dgAt cs 4) ret
  | _ + 1, mem, _, op, cs, ret => Run H Q mem op (Cx.of cs) ret
end

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- The next lane, whichever region it is of, says what `Run` says. -/
theorem goM_bwp {k s op : W .u64} {c : CW} (h0 : k.id < n) (h1 : s.id < n) (h2 : op.id < n) (hc : c.Lt n) (hs : c.slots.length = 8)
    (tw : Twin c.work c.slots) :
    SemBWP mem sponge (ContractCallOk (lobContracts H Q) mem) V g true n es (goM k s op c) (fun r _ _ => Run H Q mem (V op.id) (c.cx V) (V r.id)) := by
  unfold goM
  bstep ok e1
  bstep u e2
  refine (bwp_callW (by wlt) (by wlt) (by wlt) fun w m => Nat.lt_of_lt_of_le (hc.wires w m) (by omega)).weaken ?_
  intro r _ _ _ ⟨_, _, h, _⟩
  rw [e1, maskOf_getLsbD_zero, decide_eq_true_eq] at e2
  have h := h rfl rfl
  dsimp only at h
  obtain ⟨j, hj⟩ : ∃ j, (V k.id).toNat = j + 1 := ⟨(V k.id).toNat - 1, by have := word_ne_zero.1 e2; omega⟩
  rw [hj] at h
  have h : Run H Q mem (V op.id) (Cx.of (c.wires.map fun w => V w.id)) (V r.id) := h
  rwa [cx_of V hs tw] at h

theorem cw_lt {n : Nat} (h : 76 ≤ n) : cw.Lt n := by
  constructor <;> first
    | exact Nat.lt_of_lt_of_le (by decide) h
    | exact ⟨Nat.lt_of_lt_of_le (by decide) h, Nat.lt_of_lt_of_le (by decide) h, Nat.lt_of_lt_of_le (by decide) h, Nat.lt_of_lt_of_le (by decide) h⟩
    | (intro s hs
       simp only [cw, List.mem_map, List.mem_range, slotCount] at hs
       obtain ⟨i, hi, rfl⟩ := hs
       constructor <;> simp only [workW, slotW] <;> omega)

theorem cw_twin : Twin cw.work cw.slots := by unfold Twin cw; rfl

/-- **A region meets its contract** when its program does on the wires `cw`. -/
theorem run_region {k : Nat} (name : String) (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (V : Nat → Word) (es : ESt), SemBWP mem sponge (ContractCallOk (lobContracts H Q) mem) V ⟨76⟩ true 77 es prog
      (fun o _ _ => Run H Q mem (V 1) (cw.cx V) (V o.id))) :
    RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) (SemM.regionC (k + 1) name 1 ncarry prog) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ h1 hvc
  refine (h mem V es₁).weaken fun o _ _ _ hi => ?_
  have e : cs = cw.wires.map fun w => V w.id := by
    apply List.ext_getElem
    · rw [hcs]; rfl
    · intro i h₁ h₂
      have hi : i < ncarry := hcs ▸ h₁
      have := hvc i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at this
      rw [← this, List.getElem_map]
      congr 1
      have all : ∀ i : Fin ncarry, (cw.wires[i.val]?.map (·.id)) = some (2 + i.val) := by decide
      have a := all ⟨i, hi⟩
      rw [List.getElem?_eq_getElem (by simpa using h₂)] at a
      exact (Option.some.inj a).symm
  rw [← cx_of V rfl cw_twin, ← e, h1] at hi
  exact hi

theorem run_region' {k : Nat} (hk : k ≠ 0) (name : String) (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (V : Nat → Word) (es : ESt), SemBWP mem sponge (ContractCallOk (lobContracts H Q) mem) V ⟨76⟩ true 77 es prog
      (fun o _ _ => Run H Q mem (V 1) (cw.cx V) (V o.id))) :
    RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) (SemM.regionC k name 1 ncarry prog) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact run_region name prog h
end

#assert_std_axioms fillM_bwp holdsM_bwp turnM_bwp cx_of goM_bwp run_region

end PanZk.Zkvm.ProofFission.Lob
