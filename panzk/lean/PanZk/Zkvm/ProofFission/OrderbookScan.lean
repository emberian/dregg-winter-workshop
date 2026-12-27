-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookProgram
import PanZk.Zkvm.ProofFission.ClmmMove

/-!
# The parts of an order book's lanes that go through its slots

Each is proved, by induction on the slots, to be the function of `Orderbook.lean` on what the wires stand for: `scanM` is `scan`, `setM`
and `putM` are a change of one slot, `pickM` reads one, `clearM` is `clear`.
-/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.ProofFission.Clmm (mask_not word_ne_zero toNat0 toNat1)

set_option autoImplicit false

/-! ## Slots as words -/

@[ext] structure SlotW where
  maker : Word
  price : Word
  qty : Word
  key : Word
  owed : Word

def SlotW.slot (w : SlotW) : Slot := ⟨w.maker.toNat, w.price.toNat, w.qty.toNat, w.key.toNat / 2, w.owed.toNat, w.key.getLsbD 0⟩
def slotsOf (l : List SlotW) : List Slot := l.map SlotW.slot

def SW.v (V : Nat → Word) (s : SW) : SlotW := ⟨V s.maker.id, V s.price.id, V s.qty.id, V s.key.id, V s.owed.id⟩
def vs (V : Nat → Word) (l : List SW) : List SlotW := l.map (SW.v V)

structure SW.Lt (s : SW) (n : Nat) : Prop where
  maker : s.maker.id < n
  price : s.price.id < n
  qty : s.qty.id < n
  key : s.key.id < n
  owed : s.owed.id < n

theorem SW.Lt.mono {s : SW} {n m : Nat} (h : s.Lt n) (l : n ≤ m) : s.Lt m :=
  ⟨Nat.lt_of_lt_of_le h.maker l, Nat.lt_of_lt_of_le h.price l, Nat.lt_of_lt_of_le h.qty l, Nat.lt_of_lt_of_le h.key l, Nat.lt_of_lt_of_le h.owed l⟩

def LtS (l : List SW) (n : Nat) : Prop := ∀ s ∈ l, s.Lt n
theorem LtS.mono {l : List SW} {n m : Nat} (h : LtS l n) (le : n ≤ m) : LtS l m := fun s hs => (h s hs).mono le
theorem LtS.nil {n : Nat} : LtS [] n := fun _ h => absurd h List.not_mem_nil
theorem LtS.cons {s : SW} {l : List SW} {n : Nat} (hs : s.Lt n) (hl : LtS l n) : LtS (s :: l) n := List.forall_mem_cons.2 ⟨hs, hl⟩
theorem LtS.head {s : SW} {l : List SW} {n : Nat} (h : LtS (s :: l) n) : s.Lt n := h s List.mem_cons_self
theorem LtS.tail {s : SW} {l : List SW} {n : Nat} (h : LtS (s :: l) n) : LtS l n := fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- What of a slot no trade changes, as wires: two states of the same slots share it. -/
def SW.fixed (s : SW) : W .u64 × W .u64 × W .u64 := (s.maker, s.price, s.key)
def Twin (l m : List SW) : Prop := l.map SW.fixed = m.map SW.fixed

theorem Twin.length {l m : List SW} (h : Twin l m) : l.length = m.length := by
  have := congrArg List.length h; simpa [Twin] using this

/-- `f` at the place `i` of a list whose first has the number `k`. -/
def setAt {α : Type} (f : α → α) (i : Nat) : Nat → List α → List α
  | _, [] => []
  | k, x :: l => (if i = k then f x else x) :: setAt f i (k + 1) l

theorem setAt_low {α : Type} (f : α → α) {i : Nat} : ∀ {l : List α} {k : Nat}, i < k → setAt f i k l = l
  | [], _, _ => rfl
  | x :: l, k, h => by rw [setAt, ite_eq_right (by omega), setAt_low f (by omega)]

theorem setAt_set {α : Type} (f : α → α) : ∀ {l : List α} {k j : Nat} {x : α}, l[j]? = some x → setAt f (k + j) k l = l.set j (f x)
  | [], _, _, _, h => by simp at h
  | y :: l, k, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    rw [setAt, ite_eq_left (Nat.add_zero k), Nat.add_zero, setAt_low f (Nat.lt_succ_self k)]; rfl
  | y :: l, k, j + 1, x, h => by
    have := setAt_set f (l := l) (k := k + 1) (j := j) (x := x) (by simpa using h)
    rw [setAt, ite_eq_right (by omega), show k + (j + 1) = k + 1 + j by omega, this]; rfl

theorem setAt_map {α β : Type} (g : α → β) (f : α → α) (f' : β → β) (h : ∀ x, g (f x) = f' (g x)) (i : Nat) : ∀ (l : List α) (k : Nat),
    (setAt f i k l).map g = setAt f' i k (l.map g)
  | [], _ => rfl
  | x :: l, k => by
    rw [setAt, List.map_cons, setAt_map g f f' h i l (k + 1), List.map_cons, setAt]
    split
    · rw [h]
    · rfl

theorem bit_mod (x : Word) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

theorem mask_xor (a b : Bool) : maskOf a ^^^ maskOf b = maskOf (a != b) := by cases a <;> cases b <;> decide

theorem rank_lt {p q : Word} {b : Bool} : ((p ^^^ maskOf b).toNat < (q ^^^ maskOf b).toNat) ↔ if b then q.toNat < p.toNat else p.toNat < q.toNat := by
  cases b with
  | false => rw [show maskOf false = 0#64 from rfl, BitVec.xor_zero, BitVec.xor_zero]; simp
  | true =>
    rw [show maskOf true = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_not]
    have := p.isLt; have := q.isLt
    simp only [ite_true]; omega

theorem xor_cancel (p m : Word) : p ^^^ m ^^^ m = p := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem rank_eq {p q m : Word} : (p ^^^ m = q ^^^ m) ↔ p.toNat = q.toNat := by
  rw [BitVec.toNat_inj]
  exact ⟨fun h => by have := congrArg (· ^^^ m) h; simpa only [xor_cancel] using this, fun h => by rw [h]⟩

theorem w64_eq {x : Word} {k : Nat} (h : k < 18446744073709551616) : (x = w64 k) ↔ x.toNat = k := by
  rw [← BitVec.toNat_inj, w64_toNat h]

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}

/-! ## The best quote -/

/-- `a` holds the best quote so far. -/
def Holds (V : Nat → Word) (sb : Bool) (a : Acc) : Option (Nat × SlotW) → Prop
  | none => V a.found.id = maskOf false
  | some (i, w) => V a.found.id = maskOf true ∧ V a.rank.id = w.price ^^^ maskOf sb ∧ V a.key.id = w.key ∧ V a.qty.id = w.qty ∧
      V a.owed.id = w.owed ∧ V a.idx.id = w64 i ∧ w.slot.meets sb = true

structure Acc.Lt (a : Acc) (n : Nat) : Prop where
  found : a.found.id < n
  rank : a.rank.id < n
  key : a.key.id < n
  qty : a.qty.id < n
  owed : a.owed.id < n
  idx : a.idx.id < n

def read (b : Option (Nat × SlotW)) : Option (Nat × Slot) := b.map fun x => (x.1, x.2.slot)

theorem meets_side {w : SlotW} {sb : Bool} (h : w.slot.meets sb = true) : w.key.getLsbD 0 = !sb := by
  unfold Slot.meets at h
  have h : (w.key.getLsbD 0 != sb) = true := (Bool.and_eq_true _ _ ▸ h).2
  generalize w.key.getLsbD 0 = q at h ⊢
  cases sb <;> cases q <;> simp at h ⊢

/-- The words a slot is compared by say whether it comes first. -/
theorem before_words {x y : SlotW} {sb : Bool} (hx : x.slot.meets sb = true) (hy : y.slot.meets sb = true) :
    (decide ((x.price ^^^ maskOf sb).toNat < (y.price ^^^ maskOf sb).toNat) ||
      (decide (x.price ^^^ maskOf sb = y.price ^^^ maskOf sb) && decide (x.key.toNat < y.key.toNat))) = x.slot.before sb y.slot := by
  have a := meets_side hx
  have b := meets_side hy
  rw [bit_mod] at a b
  have k : (x.key.toNat < y.key.toNat) ↔ x.key.toNat / 2 < y.key.toNat / 2 := by
    have : (x.key.toNat % 2 = 1) ↔ (y.key.toNat % 2 = 1) := by
      rw [← decide_eq_decide, a, b]
    omega
  unfold Slot.before
  congr 1
  · cases sb <;> simp only [rank_lt, SlotW.slot, Bool.false_eq_true, ite_true, ite_false] <;> rfl
  · simp only [rank_eq, k, SlotW.slot]; rfl

set_option maxHeartbeats 400000 in
theorem scanM_bwp {sell : W .mask} {sb : Bool} (es' : V sell.id = maskOf sb) : ∀ (l : List SW) (k : Nat) (a : Acc) (best : Option (Nat × SlotW))
    {n : Nat} {es : ESt}, sell.id < n → LtS l n → a.Lt n → Holds V sb a best →
    SemBWP mem sponge CallOk V g true n es (scanM sell l k a) (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
      ∃ b, Holds V sb r b ∧ scan sb (slotsOf (vs V l)) k (read best) = read b)
  | [], k, a, best, n, es, _, _, ha, h => .pure fun _ _ _ => ⟨Nat.le_refl _, ha, best, h, rfl⟩
  | s :: l, k, a, best, n, es, hs, hl, ha, h => by
    obtain ⟨_, _, _, _, _⟩ := hl.head
    obtain ⟨_, _, _, _, _, _⟩ := ha
    have htl := hl.tail
    clear hl
    unfold scanM
    bstep live e1
    bstep ask e2
    bone (wp_xorW (by wlt) (by wlt)) with opp e3
    bstep meets e4
    bone (wp_xorW (by wlt) (by wlt)) with rank e5
    bone (wp_ltW (by wlt) (by wlt)) with lt e6
    bstep same e7
    bone (wp_ltW (by wlt) (by wlt)) with early e8
    bstep tie e9
    bstep better e10
    bstep none_ e11
    bstep take₁ e12
    bstep take e13
    bstep found e14
    bstep rank' e15
    bstep key' e16
    bstep qty' e17
    bstep owed' e18
    bstep i e19
    bstep idx' e20
    have m : V meets.id = maskOf ((s.v V).slot.meets sb) := by
      rw [e4, e1, e3, e2, es', mask_xor, maskOf_and_val']
      congr 1
    have b : V better.id = maskOf (decide ((V rank.id).toNat < (V a.rank.id).toNat) ||
        (decide (V rank.id = V a.rank.id) && decide ((V s.key.id).toNat < (V a.key.id).toNat))) := by
      rw [e10, e9, e8, e7, e6, maskOf_and_val', maskOf_or_val]
    rw [es'] at e5
    have t : V take.id = maskOf ((s.v V).slot.meets sb && beats sb (s.v V).slot (read best)) := by
      rw [e13, e12, e11, b, m]
      cases best with
      | none =>
        have h : V a.found.id = maskOf false := h
        rw [h, mask_not, maskOf_or_val, maskOf_and_val']; rfl
      | some x =>
        obtain ⟨j, w⟩ := x
        obtain ⟨h0, h1, h2, _, _, _, hm⟩ := h
        rw [h0, mask_not, maskOf_or_val, maskOf_and_val', e5, h1, h2, Bool.not_true, Bool.false_or]
        cases q : (s.v V).slot.meets sb with
        | false => rfl
        | true => rw [Bool.true_and, Bool.true_and]; exact congrArg maskOf (before_words q hm)
    rw [t, maskOf_getLsbD_zero] at e15 e16 e17 e18 e20
    refine (scanM_bwp es' l (k + 1) ⟨found, rank', key', qty', owed', idx'⟩
      (if (s.v V).slot.meets sb && beats sb (s.v V).slot (read best) then some (k, s.v V) else best) (by omega) (htl.mono (by omega))
      ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩ ?_).weaken ?_
    · cases q : ((s.v V).slot.meets sb && beats sb (s.v V).slot (read best)) with
      | true =>
        rw [q] at t e15 e16 e17 e18 e20
        simp only [ite_true] at e15 e16 e17 e18 e20 ⊢
        refine ⟨?_, by rw [e15, e5]; rfl, e16, e17, e18, by rw [e20, e19], (Bool.and_eq_true _ _ ▸ q).1⟩
        show V found.id = _
        rw [e14, t]
        cases best with
        | none => rw [show V a.found.id = maskOf false from h, maskOf_or_val]; rfl
        | some x => rw [h.1, maskOf_or_val]; rfl
      | false =>
        rw [q] at t e15 e16 e17 e18 e20
        simp only [Bool.false_eq_true, ite_false] at e15 e16 e17 e18 e20 ⊢
        cases best with
        | none =>
          show V found.id = _
          rw [e14, t, show V a.found.id = maskOf false from h, maskOf_or_val]; rfl
        | some x =>
          obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
          exact ⟨by show V found.id = _; rw [e14, t, h0, maskOf_or_val]; rfl, e15.trans h1, e16.trans h2, e17.trans h3, e18.trans h4, e20.trans h5, h6⟩
    · intro r _ _ _ ⟨_, hr, b, hb, sc⟩
      refine ⟨by omega, hr, b, hb, ?_⟩
      rw [← sc]
      show scan sb ((s.v V).slot :: slotsOf (vs V l)) k (read best) = _
      rw [scan]
      congr 1
      split <;> rfl

/-! ## A slot in its place -/

theorem setM_bwp {on : W .mask} {idx qty owed : W .u64} {b : Bool} (eo : V on.id = maskOf b) : ∀ (l : List SW) (k : Nat) {n : Nat} {es : ESt},
    k + l.length < 4294967296 → on.id < n → idx.id < n → qty.id < n → owed.id < n → LtS l n →
    SemBWP mem sponge CallOk V g true n es (setM on idx qty owed l k) (fun r n' _ => n ≤ n' ∧ LtS r n' ∧ Twin r l ∧
      vs V r = if b then setAt (fun w => { w with qty := V qty.id, owed := V owed.id }) (V idx.id).toNat k (vs V l) else vs V l)
  | [], k, n, es, _, _, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl, by cases b <;> rfl⟩
  | s :: l, k, n, es, hk, h0, h1, h2, h3, hl => by
    obtain ⟨_, _, _, _, _⟩ := hl.head
    have htl := hl.tail
    clear hl
    rw [List.length_cons] at hk
    unfold setM
    bstep i e1
    bstep e e2
    bstep hit e3
    bstep q e4
    bstep o e5
    refine (setM_bwp eo l (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (htl.mono (by omega))).step ?_
    intro r _ _ _ ⟨_, hr, tw, ev⟩
    have kk : k < 18446744073709551616 := by omega
    have hd : decide (V idx.id = w64 k) = decide ((V idx.id).toNat = k) := by rw [decide_eq_decide]; exact w64_eq kk
    rw [e2, e1, eo, maskOf_and_val', hd] at e3
    rw [e3, maskOf_getLsbD_zero] at e4 e5
    refine .pure fun _ _ _ => ⟨by omega, .cons ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ hr, ?_, ?_⟩
    · unfold Twin at tw ⊢; rw [List.map_cons, tw]; rfl
    · show SW.v V _ :: vs V r = _
      rw [ev]
      cases b with
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ite_false] at e4 e5 ⊢
        show _ = s.v V :: vs V l
        simp only [SW.v, e4, e5]
      | true =>
        simp only [Bool.and_true, decide_eq_true_eq, ite_true] at e4 e5 ⊢
        show _ = setAt _ _ k (s.v V :: vs V l)
        rw [setAt]
        congr 1
        simp only [SW.v, e4, e5]
        split <;> rfl

theorem muxS_bwp {c : W .mask} {b : Bool} (ec : V c.id = maskOf b) : ∀ (xs ys : List SW) {n : Nat} {es : ESt}, c.id < n → LtS xs n → LtS ys n →
    Twin xs ys →
    SemBWP mem sponge CallOk V g true n es (muxS c xs ys) (fun r n' _ => n ≤ n' ∧ LtS r n' ∧ Twin r ys ∧ vs V r = if b then vs V xs else vs V ys)
  | [], [], n, es, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl, by cases b <;> rfl⟩
  | [], _ :: _, _, _, _, _, _, h => by simp [Twin] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [Twin] at h
  | x :: xs, y :: ys, n, es, hc, hx, hy, tw => by
    obtain ⟨_, _, _, _, _⟩ := hx.head
    obtain ⟨_, _, _, _, _⟩ := hy.head
    have hx₂ := hx.tail
    have hy₂ := hy.tail
    clear hx hy
    unfold Twin at tw
    rw [List.map_cons, List.map_cons, List.cons.injEq] at tw
    obtain ⟨t₁, t₂⟩ := tw
    unfold muxS
    bstep q e1
    bstep o e2
    refine (muxS_bwp ec xs ys (by omega) (hx₂.mono (by omega)) (hy₂.mono (by omega)) t₂).step ?_
    intro r _ _ _ ⟨_, hr, tr, ev⟩
    rw [ec, maskOf_getLsbD_zero] at e1 e2
    refine .pure fun _ _ _ => ⟨by omega, .cons ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ hr, ?_, ?_⟩
    · unfold Twin at tr ⊢; rw [List.map_cons, tr]; rfl
    · show SW.v V _ :: vs V r = _
      rw [ev]
      simp only [SW.fixed, Prod.mk.injEq] at t₁
      obtain ⟨a₁, a₂, a₃⟩ := t₁
      cases b
      · simp only [Bool.false_eq_true, ite_false] at e1 e2 ⊢
        simp only [SW.v, e1, e2]; rfl
      · simp only [ite_true] at e1 e2 ⊢
        simp only [SW.v, e1, e2, ← a₁, ← a₂, ← a₃]; rfl

theorem pickM_bwp {idx : W .u64} : ∀ (l : List SW) (k : Nat) {found : W .mask} {a : SW} {fb : Bool} {n : Nat} {es : ESt}, k + l.length < 4294967296 →
    idx.id < n → LtS l n → found.id < n → a.Lt n → V found.id = maskOf fb →
    SemBWP mem sponge CallOk V g true n es (pickM idx l k found a) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.Lt n') ∧
      V r.1.id = maskOf (fb || decide (k ≤ (V idx.id).toNat ∧ (V idx.id).toNat < k + l.length)) ∧
      r.2.v V = if k ≤ (V idx.id).toNat then (vs V l).getD ((V idx.id).toNat - k) (a.v V) else a.v V)
  | [], k, found, a, fb, n, es, _, _, _, hf, ha, ef => .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨hf, ha⟩, by
      rw [ef]; congr 1
      have : ¬ (k ≤ (V idx.id).toNat ∧ (V idx.id).toNat < k + ([] : List SW).length) := by simp only [List.length_nil]; omega
      simp only [this, decide_false, Bool.or_false], by simp [vs]⟩
  | s :: l, k, found, a, fb, n, es, hk, h0, hl, hf, ha, ef => by
    obtain ⟨_, _, _, _, _⟩ := hl.head
    obtain ⟨_, _, _, _, _⟩ := ha
    have htl := hl.tail
    clear hl
    rw [List.length_cons] at hk
    unfold pickM
    bstep i e1
    bstep hit e2
    bstep found' e3
    bstep m e4
    bstep p e5
    bstep q e6
    bstep ky e7
    bstep o e8
    have kk : k < 18446744073709551616 := by omega
    have hd : decide (V idx.id = w64 k) = decide ((V idx.id).toNat = k) := by rw [decide_eq_decide]; exact w64_eq kk
    rw [e1, hd] at e2
    rw [ef, e2, maskOf_or_val] at e3
    rw [e2, maskOf_getLsbD_zero] at e4 e5 e6 e7 e8
    refine (pickM_bwp l (k + 1) (a := ⟨m, p, q, ky, o⟩) (by omega) (by omega) (htl.mono (by omega)) (by wlt) ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ e3).weaken ?_
    intro r _ _ _ ⟨_, hr, r1, r2⟩
    refine ⟨by omega, hr, ?_, ?_⟩
    · rw [r1, Bool.or_assoc, ← Bool.decide_or]
      congr 2
      rw [decide_eq_decide, List.length_cons]; omega
    · rw [r2]
      simp only [decide_eq_true_eq] at e4 e5 e6 e7 e8
      rcases Nat.lt_trichotomy (V idx.id).toNat k with c | c | c
      · have n1 : ¬ (V idx.id).toNat = k := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [SW.v, e4, e5, e6, e7, e8, n1, ite_false]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), c, Nat.sub_self]
        simp only [SW.v, e4, e5, e6, e7, e8, c, ite_true]; rfl
      · have n1 : ¬ (V idx.id).toNat = k := by omega
        rw [ite_eq_left (by omega), ite_eq_left (by omega), show (V idx.id).toNat - k = (V idx.id).toNat - (k + 1) + 1 by omega]
        have : (SW.v V ⟨m, p, q, ky, o⟩) = a.v V := by simp only [SW.v, e4, e5, e6, e7, e8, n1, ite_false]
        rw [this]; rfl

theorem putM_bwp {on : W .mask} {idx : W .u64} {new : SW} {b : Bool} (eo : V on.id = maskOf b) : ∀ (l : List SW) (k : Nat) {n : Nat} {es : ESt},
    k + l.length < 4294967296 → on.id < n → idx.id < n → new.Lt n → LtS l n →
    SemBWP mem sponge CallOk V g true n es (putM on idx new l k) (fun r n' _ => n ≤ n' ∧ LtS r n' ∧ r.length = l.length ∧
      vs V r = if b then setAt (fun _ => new.v V) (V idx.id).toNat k (vs V l) else vs V l)
  | [], k, n, es, _, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl, by cases b <;> rfl⟩
  | s :: l, k, n, es, hk, h0, h1, h2, hl => by
    obtain ⟨_, _, _, _, _⟩ := hl.head
    have hnew := h2
    obtain ⟨_, _, _, _, _⟩ := h2
    have htl := hl.tail
    clear hl
    rw [List.length_cons] at hk
    unfold putM
    bstep i e1
    bstep e e2
    bstep hit e3
    bstep m e4
    bstep p e5
    bstep q e6
    bstep ky e7
    bstep o e8
    refine (putM_bwp eo l (k + 1) (by omega) (by omega) (by omega) (hnew.mono (by omega)) (htl.mono (by omega))).step ?_
    intro r _ _ _ ⟨_, hr, len, ev⟩
    have kk : k < 18446744073709551616 := by omega
    have hd : decide (V idx.id = w64 k) = decide ((V idx.id).toNat = k) := by rw [decide_eq_decide]; exact w64_eq kk
    rw [e2, e1, eo, maskOf_and_val', hd] at e3
    rw [e3, maskOf_getLsbD_zero] at e4 e5 e6 e7 e8
    refine .pure fun _ _ _ => ⟨by omega, .cons ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ hr, by rw [List.length_cons, len, List.length_cons], ?_⟩
    show SW.v V _ :: vs V r = _
    rw [ev]
    cases b with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ite_false] at e4 e5 e6 e7 e8 ⊢
      show _ = s.v V :: vs V l
      simp only [SW.v, e4, e5, e6, e7, e8]
    | true =>
      simp only [Bool.and_true, decide_eq_true_eq, ite_true] at e4 e5 e6 e7 e8 ⊢
      show _ = setAt _ _ k (s.v V :: vs V l)
      rw [setAt]
      congr 1
      simp only [SW.v, e4, e5, e6, e7, e8]
      split <;> rfl

theorem clearM_bwp {ask : W .mask} {price idx : W .u64} {ab : Bool} (ea : V ask.id = maskOf ab) : ∀ (l : List SW) (k : Nat) {ok : W .mask}
    {b : Bool} {n : Nat} {es : ESt}, k + l.length < 4294967296 → ask.id < n → price.id < n → idx.id < n → LtS l n → ok.id < n → V ok.id = maskOf b →
    SemBWP mem sponge CallOk V g true n es (clearM ask price idx l k ok) (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
      V r.id = maskOf (b && clear ab (V price.id).toNat (V idx.id).toNat k (slotsOf (vs V l))))
  | [], k, ok, b, n, es, _, _, _, _, _, ho, eo => .pure fun _ _ _ => ⟨Nat.le_refl _, ho, by rw [eo]; congr 1; exact (Bool.and_true b).symm⟩
  | s :: l, k, ok, b, n, es, hk, h0, h1, h2, hl, ho, eo => by
    obtain ⟨_, _, _, _, _⟩ := hl.head
    have htl := hl.tail
    clear hl
    rw [List.length_cons] at hk
    unfold clearM
    bstep live e1
    bstep side e2
    bone (wp_xorW (by wlt) (by wlt)) with opp e3
    bstep x e4
    bstep y e5
    bone (wp_ltW (by wlt) (by wlt)) with apart e6
    bstep meet e7
    bstep c₁ e8
    bstep c e9
    bstep i e10
    bstep own e11
    bstep nc e12
    bstep fine e13
    bstep ok' e14
    have kk : k < 18446744073709551616 := by omega
    have hd : decide (V idx.id = w64 k) = decide (k = (V idx.id).toNat) := by rw [decide_eq_decide, w64_eq kk]; exact eq_comm
    have cr : V c.id = maskOf (crosses ab (V price.id).toNat (s.v V).slot) := by
      rw [e9, e8, e7, e6, e3, e2, e1, ea, mask_xor, mask_not, maskOf_and_val', maskOf_and_val']
      rw [ea, maskOf_getLsbD_zero] at e4 e5
      have a : decide (V s.qty.id ≠ 0#64) = decide ((s.v V).slot.qty ≠ 0) := by rw [decide_eq_decide]; exact word_ne_zero
      rw [a, e4, e5]
      cases ab <;> rfl
    rw [e13, e12, e11, e10, hd, cr, eo, mask_not, maskOf_or_val, maskOf_and_val'] at e14
    refine (clearM_bwp ea l (k + 1) (by omega) (by omega) (by omega) (by omega) (htl.mono (by omega)) (by wlt) e14).weaken ?_
    intro r _ _ _ ⟨_, hr, er⟩
    refine ⟨by omega, hr, ?_⟩
    rw [er, Bool.and_assoc]; rfl

/-- Executable check that accumulator `a` holds `best` under wire valuation `V`. -/
def checkHolds (V : Nat → Word) (sb : Bool) (a : Acc) : Option (Nat × SlotW) → Bool
  | none => decide (V a.found.id = maskOf false)
  | some (i, w) =>
    decide (V a.found.id = maskOf true) &&
    decide (V a.rank.id = w.price ^^^ maskOf sb) &&
    decide (V a.key.id = w.key) &&
    decide (V a.qty.id = w.qty) &&
    decide (V a.owed.id = w.owed) &&
    decide (V a.idx.id = w64 i) &&
    w.slot.meets sb

theorem checkHolds_ok {V : Nat → Word} {sb : Bool} {a : Acc} {best : Option (Nat × SlotW)}
    (h : checkHolds V sb a best = true) :
    Holds V sb a best := by
  cases best with
  | none =>
    unfold Holds
    exact of_decide_eq_true h
  | some x =>
    obtain ⟨i, w⟩ := x
    simp only [checkHolds, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem scanM_bwp_of_check {sell : W .mask} {sb : Bool} (es' : V sell.id = maskOf sb)
    (l : List SW) (k : Nat) (a : Acc) (best : Option (Nat × SlotW)) {n : Nat} {es : ESt}
    (hs : sell.id < n) (hl : LtS l n) (ha : a.Lt n) (h : checkHolds V sb a best = true) :
    SemBWP mem sponge CallOk V g true n es (scanM sell l k a) (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
      ∃ b, Holds V sb r b ∧ scan sb (slotsOf (vs V l)) k (read best) = read b) :=
  scanM_bwp es' l k a best hs hl ha (checkHolds_ok h)
end

#assert_std_axioms scanM_bwp setM_bwp muxS_bwp pickM_bwp putM_bwp clearM_bwp checkHolds_ok scanM_bwp_of_check

end PanZk.Zkvm.ProofFission.Lob
