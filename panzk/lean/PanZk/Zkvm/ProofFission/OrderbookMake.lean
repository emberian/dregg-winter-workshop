-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookMeet

/-! # A maker's lane is the maker's operation -/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.ProofFission.Clmm (mask_not word_ne_zero toNat0 toNat1 feeIn)

set_option autoImplicit false

theorem quoteIn_lt {s : Slot} {x y : Word} {a b : Nat} (h : a = s.quoteIn) (e : a = x.toNat ∨ a = y.toNat) (hx : x.toNat < b) (hy : y.toNat < b) :
    s.quoteIn < b := by rw [← h]; rcases e with e | e <;> rw [e] <;> assumption

theorem baseIn_lt {s : Slot} (h : Slot.Ok s) : s.baseIn < lim := by
  unfold Slot.baseIn; split
  · exact h.qty
  · exact h.owed

/-- The word of a difference of amounts is the difference. -/
theorem diff_word {a b : Word} (ha : a.toNat < lim) (hb : b.toNat < lim) : (a - b).toInt = (a.toNat : Int) - b.toNat := by
  unfold lim at *
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  split <;> omega

theorem zero_slot : (⟨0#64, 0#64, 0#64, 0#64, 0#64⟩ : SlotW).slot = .free := by decide

theorem slotsOf_getD (l : List SlotW) (i : Nat) : ((l.getD i ⟨0#64, 0#64, 0#64, 0#64, 0#64⟩).slot) = (slotsOf l).getD i .free := by
  rw [← zero_slot, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, slotsOf, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The words of a new quote. -/
theorem fresh_words {maker price qty next m p k one_ : Word} {ask : Bool} (hn : next.toNat < lim) (h1 : one_ = if ask then 1#64 else 0#64)
    (hm : m = if decide (qty = 0#64) then 0#64 else maker) (hp : p = if decide (qty = 0#64) then 0#64 else price)
    (hk : k = if decide (qty = 0#64) then 0#64 else next + next + one_) :
    (⟨m, p, qty, k, 0#64⟩ : SlotW).slot = fresh maker.toNat ask price.toNat qty.toNat next.toNat := by
  unfold lim at hn
  unfold fresh
  have z : qty = 0#64 ↔ qty.toNat = 0 := by rw [← BitVec.toNat_inj]; exact Iff.rfl
  by_cases q : qty = 0#64
  · simp only [q, decide_true, ite_true] at hm hp hk
    subst hm hp hk q
    exact zero_slot
  · have q' : ¬ qty.toNat = 0 := fun h => q (z.2 h)
    simp only [q, decide_false, Bool.false_eq_true, ite_false] at hm hp hk
    rw [ite_eq_right q']
    have kn : k.toNat = 2 * next.toNat + if ask then 1 else 0 := by
      rw [hk, h1]
      cases ask
      · simp only [Bool.false_eq_true, ite_false]
        rw [add_word (by rw [toNat0, add_word (by omega)]; omega), add_word (by omega), toNat0]; omega
      · simp only [ite_true]
        rw [add_word (by rw [toNat1, add_word (by omega)]; omega), add_word (by omega), toNat1]; omega
    show (⟨m.toNat, p.toNat, qty.toNat, k.toNat / 2, (0#64 : Word).toNat, k.getLsbD 0⟩ : Slot) = _
    rw [bit_mod, kn, hm, hp, toNat0]
    congr 1
    · split <;> omega
    · cases ask
      · exact decide_eq_false (by simp only [Bool.false_eq_true, ite_false]; omega)
      · exact decide_eq_true (by simp only [ite_true]; omega)

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem zero_nat (x : Word) : decide (x = 0#64) = decide (x.toNat = 0) := by rw [decide_eq_decide, ← BitVec.toNat_inj]; exact Iff.rfl

theorem ownM_bwp {old : SW} {maker : W .u64} (ho : old.Lt n) (hm : maker.id < n) :
    SemBWP mem sponge CallOk V g true n es (ownM old maker) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      V r.1.id = maskOf (decide ((old.v V).slot.qty = 0 ∧ (old.v V).slot.owed = 0 ∨ (old.v V).slot.maker = (V maker.id).toNat)) ∧
      V r.2.id = maskOf (old.v V).slot.ask) := by
  obtain ⟨_, _, _, _, _⟩ := ho
  unfold ownM
  bstep ask e1
  bone (wp_isZeroW (by wlt)) with q0 e2
  bone (wp_isZeroW (by wlt)) with o0 e3
  bstep free e4
  bstep mine e5
  bstep own e6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_, e1⟩
  rw [e6, e5, e4, e3, e2, maskOf_and_val', maskOf_or_val, zero_nat, zero_nat]
  congr 1

theorem newM_bwp {zero one maker price qty next : W .u64} {ask : W .mask} {ab : Bool} (z : V zero.id = 0#64) (o : V one.id = 1#64)
    (ea : V ask.id = maskOf ab) (hn : (V next.id).toNat < lim) (h0 : zero.id < n) (h1 : one.id < n) (h2 : ask.id < n) (h3 : maker.id < n)
    (h4 : price.id < n) (h5 : qty.id < n) (h6 : next.id < n) :
    SemBWP mem sponge CallOk V g true n es (newM zero one ask maker price qty next) (fun r n' _ => n ≤ n' ∧
      (r.1.Lt n' ∧ r.2.1.id < n' ∧ r.2.2.1.id < n' ∧ r.2.2.2.id < n') ∧ r.1.owed = zero ∧ V r.1.qty.id = V qty.id ∧
      (r.1.v V).slot = fresh (V maker.id).toNat ab (V price.id).toNat (V qty.id).toNat (V next.id).toNat ∧
      V r.2.1.id = maskOf (fresh (V maker.id).toNat ab (V price.id).toNat (V qty.id).toNat (V next.id).toNat).ask ∧
      V r.2.2.1.id = maskOf (decide ((V qty.id).toNat = 0)) ∧ V r.2.2.2.id = maskOf (!decide ((V qty.id).toNat = 0))) := by
  unfold newM
  bone (wp_isZeroW (by wlt)) with gone e1
  bstep stays e2
  bstep newAsk e3
  bstep twice e4
  bstep side e5
  bstep ky e6
  bstep key e7
  bstep maker' e8
  bstep price' e9
  refine .pure fun _ _ _ => ⟨by omega, ⟨⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩, by wlt, by wlt, by wlt⟩, rfl, rfl, ?_, ?_, by rw [e1, zero_nat],
    by rw [e2, e1, mask_not, zero_nat]⟩
  · rw [e1, maskOf_getLsbD_zero, z] at e7 e8 e9
    rw [ea, maskOf_getLsbD_zero, o, z] at e5
    rw [e6, e4] at e7
    show (⟨V maker'.id, V price'.id, V qty.id, V key.id, V zero.id⟩ : SlotW).slot = _
    rw [z]
    exact fresh_words hn e5 e8 e9 e7
  · rw [e3, e2, e1, ea, mask_not, maskOf_and_val', zero_nat]
    congr 1
    unfold fresh
    by_cases q : (V qty.id).toNat = 0
    · rw [ite_eq_left q, decide_eq_true q]; cases ab <;> rfl
    · rw [ite_eq_right q, decide_eq_false q]; cases ab <;> rfl

theorem goodM_bwp {ask gone : W .mask} {price idx : W .u64} {slots : List SW} {ab gb : Bool} (ea : V ask.id = maskOf ab) (eg : V gone.id = maskOf gb)
    (h0 : ask.id < n) (h1 : gone.id < n) (h2 : price.id < n) (h3 : idx.id < n) (hs : LtS slots n) (len : slots.length < 4294967296) :
    SemBWP mem sponge CallOk V g true n es (goodM ask gone price idx slots) (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
      V r.id = maskOf (gb || decide ((V price.id).toNat ≠ 0) && clear ab (V price.id).toNat (V idx.id).toNat 0 (slotsOf (vs V slots)))) := by
  unfold goodM
  bstep priced e1
  refine (SemBWP.of_semWP wp_trueW).step ?_
  intro all _ _ _ ⟨_, _, _, k5⟩
  refine (clearM_bwp ea slots 0 (by omega) (by omega) (by omega) (by omega) (hs.mono (by omega)) (by omega) k5).step ?_
  intro c _ _ _ ⟨_, _, e2⟩
  bstep good₁ e3
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, _, _, e4⟩
  refine ⟨by omega, by omega, ?_⟩
  have p : decide (V price.id ≠ 0#64) = decide ((V price.id).toNat ≠ 0) := by rw [decide_eq_decide]; exact word_ne_zero
  rw [e4, e3, e2, e1, eg, p, Bool.true_and, maskOf_and_val', maskOf_or_val]

theorem leaveM_bwp {zero one lim_ a b next : W .u64} {ok₀ own good stays : W .mask} {x y : W .u64 × W .mask} {out inn : W .u64 × W .u64}
    {b₀ b₁ b₂ b₃ b₄ sb : Bool} (z : V zero.id = 0#64) (o : V one.id = 1#64) (el : V lim_.id = 0x4000000000000000#64)
    (e₀ : V ok₀.id = maskOf b₀) (e₁ : V own.id = maskOf b₁) (e₂ : V good.id = maskOf b₂) (e₃ : V x.2.id = maskOf b₃) (e₄ : V y.2.id = maskOf b₄)
    (es' : V stays.id = maskOf sb) (hn : (V next.id).toNat < lim) (h0 : zero.id < n) (h1 : one.id < n) (h2 : lim_.id < n) (h3 : a.id < n)
    (h4 : b.id < n) (h5 : next.id < n) (h6 : ok₀.id < n) (h7 : own.id < n) (h8 : good.id < n) (h9 : stays.id < n) (hx : x.1.id < n ∧ x.2.id < n)
    (hy : y.1.id < n ∧ y.2.id < n) (ho : out.1.id < n ∧ out.2.id < n) (hi : inn.1.id < n ∧ inn.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (leaveM zero one lim_ ok₀ own good x y stays a b next out inn) (fun r n' _ => n ≤ n' ∧
      (r.1.id < n' ∧ (r.2.1.1.id < n' ∧ r.2.1.2.id < n') ∧ r.2.2.1.id < n' ∧ r.2.2.2.1.id < n' ∧ r.2.2.2.2.id < n') ∧
      (∃ ok, ok = ((((b₀ && b₁) && b₂) && b₃) && b₄ && decide ((V next.id).toNat + 1 < lim)) ∧
       V r.1.id = maskOf ok ∧ V r.2.1.1.id = (if ok then V x.1.id else V a.id) ∧ V r.2.1.2.id = (if ok then V y.1.id else V b.id) ∧
       (V r.2.2.1.id).toNat = (if ok && sb then (V next.id).toNat + 1 else (V next.id).toNat) ∧
       V r.2.2.2.1.id = (if ok then V out.1.id - V inn.1.id else 0#64) ∧ V r.2.2.2.2.id = if ok then V out.2.id - V inn.2.id else 0#64)) := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  obtain ⟨_, _⟩ := ho
  obtain ⟨_, _⟩ := hi
  have nn : (V next.id).toNat < 4611686018427387904 := hn
  unfold leaveM
  bstep next₁ e26
  bone (wp_ltW (by wlt) (by wlt)) with room e27
  bstep ok₁ e28
  bstep ok₂ e29
  bstep ok₃ e30
  bstep ok₄ e31
  bstep ok e32
  bstep a' e33
  bstep b' e34
  bstep posted e35
  bstep next' e36
  bstep g₀ e37
  bstep g₁ e38
  bstep gq e39
  bstep gb e40
  have next_ : (V next₁.id).toNat = (V next.id).toNat + 1 := by rw [e26, o]; exact add_word (by rw [toNat1]; omega)
  have ll : (0x4000000000000000#64 : Word).toNat = lim := rfl
  have ok_ : V ok.id = maskOf ((((b₀ && b₁) && b₂) && b₃) && b₄ && decide ((V next.id).toNat + 1 < lim)) := by
    rw [e32, e31, e30, e29, e28, e27, e₀, e₁, e₂, e₃, e₄, next_, el, ll]
    simp only [maskOf_and_val']
  refine .pure fun _ _ _ => ⟨by wlt, ⟨by wlt, ⟨by wlt, by wlt⟩, by wlt, by wlt, by wlt⟩, _, rfl, ok_, ?_⟩
  rw [e35, ok_, es', maskOf_and_val', maskOf_getLsbD_zero] at e36
  rw [ok_, maskOf_getLsbD_zero] at e33 e34 e39 e40
  refine ⟨e33, e34, ?_, by rw [e39, e37, z], by rw [e40, e38, z]⟩
  rw [e36]
  split
  · exact next_
  · rfl
end

/-- The two `requireLtW` instructions compare unsigned words against the
literal used by `makeProg`, before the price and quantity enter the book. -/
theorem opAt_inRange_of_checks (mem : Heap) (op bound : Word)
    (limit : bound = 0x4000000000000000#64)
    (hp : (recAt mem op).b.toNat < bound.toNat) (hq : (recAt mem op).c.toNat < bound.toNat) :
    (opAt mem op).InRange := by
  subst bound
  unfold opAt opOf
  split
  · exact ⟨hp, hq⟩
  · trivial

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`lob_make` meets its contract.** -/
theorem lob_make_region (hs : IsComp H Q sponge) : RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) makeSrc := by
  unfold makeSrc
  refine run_region' (k := 2) (by decide) "lob_make" makeProg fun mem V es => ?_
  unfold Run
  refine bwp_intro fun okb => bwp_intro fun okt => bwp_intro fun _ => bwp_intro fun _ => bwp_intro fun _ => ?_
  have hcw := cw_lt (n := 77) (by omega)
  have hres := hcw.res
  have ht := hcw.t
  have hacc := hcw.acc
  have hsl := hcw.slots
  have ⟨_, _, _, _⟩ := hres
  have := hcw.s0
  have := hcw.s1
  have := hcw.cnt
  have := hcw.next
  have okb : (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)).Ok := okb
  have okt : (termsOf (cw.t.v V)).Ok := okt
  unfold makeProg
  dsimp only
  bstep s g0
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro op _ _ _ ⟨_, _, _, _, v1⟩
  have v1 : V op.id = V 1 := v1
  bstep zero k0
  bstep one k1
  bstep limit_ k3
  refine (readOpM_bwp (by wlt)).step ?_
  intro w _ _ _ ⟨_, ⟨ho, _⟩, eo, em⟩
  have ⟨_, _, _, _⟩ := ho
  bstep ask e0
  bstep a₁ e1
  bstep two e2
  bstep u₀ e3
  bstep a₂ e4
  bstep quotes e5
  bstep u₁ e6
  bstep u₂ pl
  bstep u₃ ql
  have ttwo : (V w.1.a.id >>> 1).getLsbD 0 = true := by
    rw [e2, maskOf_getLsbD_zero, e1] at e3; exact e3
  have quot : isQuote (V w.1.a.id) = true := by
    rw [e5, maskOf_getLsbD_zero, e4] at e6; exact e6
  rw [v1] at eo em
  have opat : opAt mem (V 1) = .quote (V w.2.id).toNat (V w.1.d.id).toNat ((V w.1.a.id).getLsbD 0) (V w.1.b.id).toNat (V w.1.c.id).toNat := by
    unfold opAt opOf
    rw [← eo, ← em]
    show (if isQuote (V w.1.a.id) then _ else _) = _
    rw [quot, ite_eq_left rfl]; rfl
  have range := opAt_inRange_of_checks mem (V 1) (V limit_.id) k3
    (by rw [← eo]; exact pl) (by rw [← eo]; exact ql)
  rw [opat] at range
  generalize hab : (V w.1.a.id).getLsbD 0 = ab at *
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro st _ _ _ ⟨_, hst, _⟩
  have ⟨_, _, _, _⟩ := hst
  refine (SemBWP.of_semWP wp_falseW).step ?_
  intro none_ _ _ _ ⟨_, _, _, k4⟩
  refine (pickM_bwp (idx := w.1.d) cw.slots 0 (a := ⟨zero, zero, zero, zero, zero⟩) (fb := false) (by decide) (by wlt) (hsl.mono (by omega)) (by wlt)
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ k4).step ?_
  intro old _ _ _ ⟨_, ⟨_, ho'⟩, f1, f2⟩
  have ⟨_, _, _, _, _⟩ := ho'
  have zs : SW.v V ⟨zero, zero, zero, zero, zero⟩ = ⟨0#64, 0#64, 0#64, 0#64, 0#64⟩ := by simp only [SW.v, k0]
  rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, zs] at f2
  have old_ : (old.2.v V).slot = (slotsOf (vs V cw.slots)).getD (V w.1.d.id).toNat .free := by rw [f2]; exact slotsOf_getD _ _
  have found_ : V old.1.id = maskOf (decide ((V w.1.d.id).toNat < (slotsOf (vs V cw.slots)).length)) := by
    have e : ∀ i m : Nat, decide (0 ≤ i ∧ i < 0 + m) = decide (i < m) := fun i m => by rw [decide_eq_decide]; omega
    rw [f1, Bool.false_or, slots_length, e]
  -- The slot as it is.
  generalize hso : (slotsOf (vs V cw.slots)).getD (V w.1.d.id).toNat .free = so at *
  have oks : Slot.Ok so := by
    rw [← hso, List.getD_eq_getElem?_getD]
    cases h : (slotsOf (vs V cw.slots))[(V w.1.d.id).toNat]? with
    | none => exact ⟨by decide, by decide, by decide, by decide⟩
    | some x => exact okb.slots x (List.mem_of_getElem? h)
  refine (ownM_bwp (by exact ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩) (by wlt)).step ?_
  intro own _ _ _ ⟨_, ⟨_, _⟩, w1, w2⟩
  rw [old_] at w1 w2
  refine (newM_bwp k0 k1 e0 okb.next (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro new _ _ _ ⟨_, ⟨hnew, _, _, _⟩, nz, nq, new_, n4, g1, g2⟩
  have ⟨_, _, _, _, _⟩ := hnew
  generalize hsn : fresh (V w.2.id).toNat ab (V w.1.b.id).toNat (V w.1.c.id).toNat (V cw.next.id).toNat = sn at *
  have okn : Slot.Ok sn := by
    rw [← hsn]; unfold fresh; split
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · exact ⟨range.1, range.2, okb.next, by show 0 < lim; decide⟩
  refine (goodM_bwp e0 g1 (by wlt) (by wlt) (by wlt) (by wlt) (hsl.mono (by omega)) (by decide)).step ?_
  intro good _ _ _ ⟨_, _, d1⟩
  bstep u₄ al
  bstep u₅ bl
  rw [k3] at al bl
  have al : (V st.a.id).toNat < lim := al
  have bl : (V st.b.id).toNat < lim := bl
  refine (holdsM_bwp (s := so) w2 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (congrArg Slot.price old_) (congrArg Slot.qty old_)
    (congrArg Slot.owed old_)).step ?_
  intro out _ _ _ ⟨_, ⟨_, _⟩, x1, x2, x3⟩
  have n3 : (V w.1.c.id).toNat = sn.qty := by rw [← nq]; exact congrArg Slot.qty new_
  have n5 : (V zero.id).toNat = sn.owed := by rw [← nz]; exact congrArg Slot.owed new_
  refine (holdsM_bwp (s := sn) n4 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (congrArg Slot.price new_) n3 n5).step ?_
  intro inn _ _ _ ⟨_, ⟨_, _⟩, y1, y2, y3⟩
  have o5 : (V old.2.owed.id).toNat = so.owed := congrArg Slot.owed old_
  have outq : (V out.1.id).toNat < lim := by rcases x3 with h | h <;> rw [h]; rw [o5]; exact oks.owed; exact al
  have innq : (V inn.1.id).toNat < lim := by rcases y3 with h | h <;> rw [h]; rw [n5]; exact okn.owed; exact bl
  have outb : (V out.2.id).toNat < lim := by rw [x2]; exact baseIn_lt oks
  have innb : (V inn.2.id).toNat < lim := by rw [y2]; exact baseIn_lt okn
  refine (turnM_bwp k3 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) okb.reserves.sol innq).step ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, x4, x5⟩
  refine (turnM_bwp k3 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) okb.reserves.token innb).step ?_
  intro y _ _ _ ⟨_, ⟨_, _⟩, y4, y5⟩
  refine (leaveM_bwp k0 k1 k3 found_ w1 d1 x4 y4 g2 okb.next (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by wlt) ⟨by wlt, by wlt⟩ ⟨by wlt, by wlt⟩ ⟨by wlt, by wlt⟩ ⟨by wlt, by wlt⟩).step ?_
  intro r _ _ _ ⟨_, ⟨_, ⟨_, _⟩, _, _, _⟩, okv, hok, ok_, l1, l2, l3, l4, l5⟩
  -- Whether it is allowed.
  have hso' : (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)).slots.getD (V w.1.d.id).toNat .free = so := hso
  have hsn' : fresh (V w.2.id).toNat ab (V w.1.b.id).toNat (V w.1.c.id).toNat (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)).next = sn := hsn
  have okv_ : okv = decide (Allowed (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (V w.2.id).toNat (V w.1.d.id).toNat ab
      (V w.1.b.id).toNat (V w.1.c.id).toNat) := by
    rw [hok, x1, y1, x2, y2, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    unfold Allowed
    show _ ↔ _ < (slotsOf (vs V cw.slots)).length ∧ _
    rw [hso', hsn']
    simp only [and_assoc]
    constructor
    · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨a, b, c, d, f, e, g, h⟩
    · rintro ⟨a, b, c, d, f, e, g, h⟩; exact ⟨a, b, c, d, e, f, g, h⟩
  subst okv_
  clear hok x4 y4 w1 d1 found_
  refine (putM_bwp ok_ (idx := w.1.d) (new := new.1) cw.slots 0 (by decide) (by wlt) (by wlt)
    (hnew.mono (by omega)) (hsl.mono (by omega))).step ?_
  intro slots' _ _ _ ⟨_, hs', len', es'⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with h₁ a1
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' a2
  bstep cnt' e41
  bstep op' e42
  bstep s' e43
  refine (goM_bwp (c := ⟨⟨r.2.1.1, r.2.1.2, cw.res.c, cw.res.d⟩, cw.t, acc', cw.s0, cw.s1, cnt', r.2.2.1, zero, zero, slots', slots'⟩) (by wlt) (by wlt)
    (by wlt) ⟨by dlt, by dlt, by dlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, hs'.mono (by omega), hs'.mono (by omega)⟩ (len'.trans rfl)
    rfl).weaken ?_
  intro ret _ _ _ go
  have go : Run H Q mem (V op'.id) ⟨⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩, cw.t.v V, acc'.v V, V cw.s0.id, V cw.s1.id, V cnt'.id,
    V r.2.2.1.id, V zero.id, V zero.id, vs V slots', vs V slots'⟩ (V ret.id) := go
  unfold Run at go
  dsimp only at go
  -- What the lane leaves is what the operation does.
  have key : quote (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (V w.2.id).toNat (V w.1.d.id).toNat ab (V w.1.b.id).toNat (V w.1.c.id).toNat =
      (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots'), (V r.2.2.2.1.id).toInt, (V r.2.2.2.2.id).toInt) := by
    unfold quote
    rw [hso', hsn']
    by_cases al' : Allowed (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (V w.2.id).toNat (V w.1.d.id).toNat ab (V w.1.b.id).toNat (V w.1.c.id).toNat
    · rw [ite_eq_left al']
      simp only [decide_eq_true al', ite_true, Bool.true_and] at l1 l2 l3 l4 l5 es'
      have al'' := al'
      unfold Allowed at al''
      dsimp only at al''
      rw [hso', hsn'] at al''
      obtain ⟨len, _, _, _, _, c₁, c₂, _⟩ := al''
      have x5 := x5 (by rw [x1, y1]; exact c₁)
      have y5 := y5 (by rw [x2, y2]; exact c₂)
      have g_ : (V r.2.2.2.1.id).toInt = (so.quoteIn : Int) - sn.quoteIn := by rw [l4, diff_word outq innq, x1, y1]
      have h_ : (V r.2.2.2.2.id).toInt = (so.baseIn : Int) - sn.baseIn := by rw [l5, diff_word outb innb, x2, y2]
      have sl : slotsOf (vs V slots') = (slotsOf (vs V cw.slots)).set (V w.1.d.id).toNat sn := by
        rw [es']
        refine (setAt_map SlotW.slot _ (fun _ => sn) (fun _ => new_) _ _ 0).trans ?_
        have a := setAt_set (fun _ : Slot => sn) (k := 0) (getD_of_lt len)
        rwa [Nat.zero_add] at a
      have nx : (V r.2.2.1.id).toNat = if (V w.1.c.id).toNat = 0 then (V cw.next.id).toNat else (V cw.next.id).toNat + 1 := by
        rw [l3]
        by_cases q : (V w.1.c.id).toNat = 0 <;> simp [q]
      rw [x1, y1] at x5
      rw [x2, y2] at y5
      rw [g_, h_]
      show _ = (Orderbook.mk ⟨(V r.2.1.1.id).toNat, (V r.2.1.2.id).toNat, (V cw.res.c.id).toNat, (V cw.res.d.id).toNat⟩ (V r.2.2.1.id).toNat (slotsOf (vs V slots')), _, _)
      rw [sl, nx, l1, l2, x5, y5]
      rfl
    · rw [ite_eq_right al']
      simp only [decide_eq_false al', Bool.false_eq_true, ite_false, Bool.false_and] at l1 l2 l3 l4 l5 es'
      show _ = (Orderbook.mk ⟨(V r.2.1.1.id).toNat, (V r.2.1.2.id).toNat, (V cw.res.c.id).toNat, (V cw.res.d.id).toNat⟩ (V r.2.2.1.id).toNat
        (slotsOf (vs V slots')), _, _)
      rw [l1, l2, l3, l4, l5, es']
      rfl
  have ans : answer (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots))
      (.quote (V w.2.id).toNat (V w.1.d.id).toNat ab (V w.1.b.id).toNat (V w.1.c.id).toNat) =
      (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots'), .moved (V r.2.2.2.1.id).toInt (V r.2.2.2.2.id).toInt) := by
    unfold answer
    rw [ite_eq_left range]
    simp only [step]
    rw [key]
  have okq : (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots')).Ok := by
    have := (lob (termsOf (cw.t.v V)) okt).step_ok (.quote (V w.2.id).toNat (V w.1.d.id).toNat ab (V w.1.b.id).toNat (V w.1.c.id).toNat) okb
    change (answer _ _ _).1.Ok at this
    rwa [ans] at this
  let sl : Slip := ⟨w.1.v V, ⟨V w.2.id, V r.2.2.2.1.id, V r.2.2.2.2.id, V zero.id⟩⟩
  have twos : sl.two = true := ttwo
  have canon : sl.Canon := fun h => by rw [twos] at h; cases h
  have osl : opOf sl = opAt mem (V 1) := by
    rw [opat]
    show (if isQuote (V w.1.a.id) then LobOp.quote _ _ ((V w.1.a.id).getLsbD 0) _ _ else _) = _
    rw [quot, ite_eq_left rfl, hab]; rfl
  have asl : answerOf sl = .moved (V r.2.2.2.1.id).toInt (V r.2.2.2.2.id).toInt := by
    show (if isQuote (V w.1.a.id) then _ else _) = _
    rw [quot, ite_eq_left rfl]
  have blk : sl.blocks = [w.1.v V, ⟨V w.2.id, V r.2.2.2.1.id, V r.2.2.2.2.id, V zero.id⟩] := by unfold Slip.blocks; rw [twos]; rfl
  have a1 := a1
  have a2 := a2
  rw [a1.1] at a2
  have ac : acc'.v V = chainFrom H (cw.acc.v V) sl.blocks ∧ ChainIn H Q (cw.acc.v V) sl.blocks := by
    rw [blk]; exact ⟨a2.1, a1.2, a2.2, trivial⟩
  have cn : V cnt'.id = V cw.cnt.id + 1#64 := by rw [e41, k1]
  have res : resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V cw.work)) (V cw.used.id).toNat
      (V cw.gross.id).toNat (opAt mem (V 1)) =
      (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots'), .moved (V r.2.2.2.1.id).toInt (V r.2.2.2.2.id).toInt) := by
    rw [opat]; exact ans
  show End H Q mem (cw.res.v V) (V cw.next.id) (vs V cw.slots) (cw.acc.v V) (V cw.s0.id) (V cw.s1.id) (V cw.cnt.id) (V ret.id) ∨
    ∃ (k : Slip) (ks : List Slip) (res : Dg) (next : Word) (slots : List SlotW), k.Canon ∧ opOf k = opAt mem (V 1) ∧
      (resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V cw.work)) (V cw.used.id).toNat
        (V cw.gross.id).toNat (opAt mem (V 1))).2 = answerOf k ∧
      (∀ ht : (termsOf (cw.t.v V)).Ok, (lob (termsOf (cw.t.v V)) ht).Took opOf answerOf
        (resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V cw.work)) (V cw.used.id).toNat
          (V cw.gross.id).toNat (opAt mem (V 1))).1 ks (bookOf res next slots)) ∧
      ChainIn H Q (cw.acc.v V) (flat (k :: ks)) ∧
      End H Q mem res next slots (chainFrom H (cw.acc.v V) (flat (k :: ks))) (V cw.s0.id) (V cw.s1.id) (V cw.cnt.id + w64 (k :: ks).length) (V ret.id)
  rw [res]
  rw [k0] at go
  rcases go okq okt okq.slots (within_idle _ _) (by decide) with f | ⟨k', ks, res', nx, sls, ck, ok_, pk, tk, ch, en⟩
  · rw [ac.1, cn] at f
    refine .inr ⟨sl, [], _, _, _, canon, osl, asl.symm, fun _ => rfl, ?_, ?_⟩
    · rw [flat_cons]; exact ChainIn.append.2 ⟨ac.2, trivial⟩
    · rw [flat_cons, chainFrom_append]; exact f
  · have idle : resumed (termsOf (cw.t.v V)) (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots')) (slotsOf (vs V slots'))
        (0#64 : Word).toNat (0#64 : Word).toNat (opAt mem (V op'.id)) =
        answer (termsOf (cw.t.v V)) (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots')) (opAt mem (V op'.id)) :=
      resumed_idle _ (bookOf ⟨V r.2.1.1.id, V r.2.1.2.id, V cw.res.c.id, V cw.res.d.id⟩ (V r.2.2.1.id) (vs V slots')) _
    rw [idle, ← ok_] at pk tk
    refine .inr ⟨sl, k' :: ks, res', nx, sls, canon, osl, asl.symm, fun ht => ⟨ck, pk, tk ht⟩, ?_, ?_⟩
    · rw [flat_cons]
      refine ChainIn.append.2 ⟨ac.2, ?_⟩
      rw [← ac.1]; exact ch
    · rw [flat_cons, chainFrom_append, ← ac.1]
      have : V cw.cnt.id + 1#64 + w64 (k' :: ks).length = V cw.cnt.id + w64 (sl :: k' :: ks).length := by
        rw [show (sl :: k' :: ks).length = (k' :: ks).length + 1 from rfl, w64, w64, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
      rw [cn, this] at en
      exact en

#assert_std_axioms fresh_words ownM_bwp newM_bwp goodM_bwp leaveM_bwp lob_make_region

end PanZk.Zkvm.ProofFission.Lob
