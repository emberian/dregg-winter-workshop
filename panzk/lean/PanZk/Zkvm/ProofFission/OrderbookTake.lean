-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookMeet

/-! # A taker's lane is a step of its walk -/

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

/-- The words of a pool of words. -/
def dgOf' (p : Pool) : Dg := ⟨w64 p.lamports, w64 p.tokens, w64 p.fees, w64 p.withheld⟩
theorem dgOf'_poolOf (x : Dg) : dgOf' (poolOf x) = x := by
  have w : ∀ y : Word, w64 y.toNat = y := fun y => by simp [w64]
  simp only [dgOf', poolOf, w]

/-- What a lane leaves of an order that ends in it: the book `b'`, which is the one before unless `ok`. -/
theorem ended {t : Terms} (ht : t.Ok) {b b' : Orderbook} (hb : b.Ok) {sell fin ok : Bool} {amount least used gross g paid : Nat} {limit : Option Nat}
    {work new : List Slot}
    (w : sweep sell limit (left work) work (netOf t sell amount - used) gross = if fin then some (new, g) else none)
    (hn : fin = true → ∀ s ∈ new, Slot.Ok s)
    (eok : ok = (fin && decide ((swapped t b.reserves sell amount g least).2 ≠ 0)))
    (er : b'.reserves = if ok then (swapped t b.reserves sell amount g least).1 else b.reserves) (en : b'.next = b.next)
    (es : b'.slots = if ok then new else b.slots) (ep : paid = if ok then (swapped t b.reserves sell amount g least).2 else 0) :
    resumed t b work used gross (.take sell amount least limit) = (b', .paid paid) ∧ b'.Ok := by
  obtain ⟨r', n', s'⟩ := b'
  dsimp only at er en es
  simp only [resumed]
  rw [w]
  cases fin with
  | false =>
    simp only [Bool.false_and] at eok
    subst eok
    simp only [Bool.false_eq_true, ite_false] at er es ep ⊢
    subst er en es ep
    exact ⟨rfl, hb⟩
  | true =>
    simp only [Bool.true_and] at eok
    simp only [ite_true, finish]
    generalize hs : swapped t b.reserves sell amount g least = r at *
    by_cases z : r.2 = 0
    · simp only [z, ne_eq, not_true_eq_false, decide_false] at eok
      subst eok
      simp only [Bool.false_eq_true, ite_false] at er es ep
      subst er en es ep
      rw [ite_eq_left z]
      exact ⟨rfl, hb⟩
    · simp only [z, ne_eq, not_false_eq_true, decide_true] at eok
      subst eok
      simp only [ite_true] at er es ep
      subst er en es ep
      rw [ite_eq_right z]
      refine ⟨rfl, ?_, hb.next, hn rfl⟩
      have := (swapped_spec ht b.reserves sell amount g least).2.2.1 hb.reserves
      rwa [hs] at this

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`lob_take` meets its contract.** -/
theorem lob_take_region (hs : IsComp H Q sponge) : RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) takeSrc := by
  unfold takeSrc
  refine run_region' (k := 3) (by decide) "lob_take" takeProg fun mem V es => ?_
  unfold Run
  refine bwp_intro fun okb => bwp_intro fun okt => bwp_intro fun okw => bwp_intro fun hused => bwp_intro fun hgross => ?_
  have hcw := cw_lt (n := 77) (by omega)
  have hres := hcw.res
  have ht := hcw.t
  have hacc := hcw.acc
  have hsl := hcw.slots
  have hwk := hcw.work
  have := hcw.s0
  have := hcw.s1
  have := hcw.cnt
  have := hcw.next
  have := hcw.used
  have := hcw.gross
  unfold takeProg
  dsimp only
  bstep s g0
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro op _ _ _ ⟨_, _, _, _, v1⟩
  have v1 : V op.id = V 1 := v1
  bstep zero k0
  bstep one k1
  bstep d k2
  bstep limit_ k3
  refine (readOpM_bwp (by wlt)).step ?_
  intro w _ _ _ ⟨_, ⟨ho, _⟩, eo, em⟩
  have ⟨_, _, _, _⟩ := ho
  bstep u₀ small
  bstep sell e0
  bstep a₁ e1
  bstep limited e2
  bstep a₂ e3
  bstep maker e4
  bstep taker e5
  bstep u₁ e6
  bstep limit e7
  have e2 : V limited.id = maskOf ((V w.1.a.id >>> 1).getLsbD 0) := by rw [e2, e1]; rfl
  have quotes : isQuote (V w.1.a.id) = false := by
    rw [e5, e4, e3, mask_not, maskOf_getLsbD_zero] at e6
    have e6 : (!(isQuote (V w.1.a.id))) = true := e6
    simpa using e6
  rw [k3] at small
  have small : (V w.1.b.id).toNat < lim := small
  rw [v1] at eo em
  have opat : opAt mem (V 1) = .take ((V w.1.a.id).getLsbD 0) (V w.1.b.id).toNat (V w.1.c.id).toNat
      (if (V w.1.a.id >>> 1).getLsbD 0 then some (V limit.id).toNat else none) := by
    unfold opAt opOf
    rw [← eo, ← em]
    show (if isQuote (V w.1.a.id) then _ else _) = _
    rw [quotes, ite_eq_right Bool.false_ne_true]
    show LobOp.take _ _ _ (if (V w.1.a.id >>> 1).getLsbD 0 then some (V w.2.id).toNat else none) = _
    rw [e2, maskOf_getLsbD_zero] at e7
    cases h : (V w.1.a.id >>> 1).getLsbD 0
    · rfl
    · rw [h, ite_eq_left rfl] at e7
      rw [e7]; rfl
  generalize hsb : (V w.1.a.id).getLsbD 0 = sb at *
  generalize hlb : (V w.1.a.id >>> 1).getLsbD 0 = lb at *
  refine (feeInM_bwp k2 e0 (by wlt) (by wlt) (by dlt) (by wlt) (by wlt) okt).step ?_
  intro i _ _ _ ⟨_, ⟨_, _⟩, i1, i2, i3⟩
  bstep rem e8
  have net_ : netOf (termsOf (cw.t.v V)) sb (V w.1.b.id).toNat = (V i.2.id).toNat := by rw [i2, i1]; rfl
  rw [opat] at hused
  have hused : (V cw.used.id).toNat ≤ (V i.2.id).toNat := by rw [← net_]; exact hused
  have rem_ : (V rem.id).toNat = (V i.2.id).toNat - (V cw.used.id).toNat := by rw [e8]; exact sub_word hused
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro st _ _ _ ⟨_, hst, _⟩
  have ⟨_, _, _, _⟩ := hst
  bstep f e9
  have amlt : (V w.1.b.id).toNat < 4611686018427387904 := small
  refine (meetM_bwp (work := cw.work) k3 e0 e2 e9 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (hwk.mono (by omega))
    (by decide) okw (by show _ < 4611686018427387904; omega)).step ?_
  intro mv _ _ _ ⟨_, ⟨_, _, _, hnw⟩, tnw, lv, p1, M⟩
  bstep u₂ outlim
  bstep used₁ e10
  bstep gross₁ e11
  bstep u₃ glim
  bstep rz e12
  bstep dead e13
  bstep fin e14
  bstep done e15
  rw [k3] at outlim glim
  have outlt : (V mv.2.1.id).toNat < 4611686018427387904 := outlim
  have glim : (V gross₁.id).toNat < lim := glim
  have grlt : (V cw.gross.id).toNat < 4611686018427387904 := hgross
  have gross_ : (V gross₁.id).toNat = (V cw.gross.id).toNat + (V mv.2.1.id).toNat := by rw [e11]; exact add_word (by omega)
  rw [p1, mask_not] at e13
  rw [e12, p1, maskOf_and_val'] at e14
  rw [e12, e13, maskOf_or_val] at e15
  have rz_ : decide (V mv.1.id = V rem.id) = decide ((V mv.1.id).toNat = (V rem.id).toNat) := by rw [decide_eq_decide, BitVec.toNat_inj]
  rw [rz_] at e14 e15
  generalize hrb : decide ((V mv.1.id).toNat = (V rem.id).toNat) = rb at *
  refine (settleM_bwp (m := w.1.b) k0 k2 k3 e0 e14 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt)
    (by wlt) (by wlt) okt okb.reserves small i1 i2 i3).step ?_
  intro r _ _ _ ⟨_, ⟨hr, _, _⟩, r1, r2, r3⟩
  have tws : Twin mv.2.2.2 cw.slots := tnw.trans cw_twin
  refine (muxS_bwp r1 mv.2.2.2 cw.slots (by omega) (hnw.mono (by omega)) (hsl.mono (by omega)) tws).step ?_
  intro slots' _ _ _ ⟨_, hs', ts', es'⟩
  refine (muxS_bwp e15 slots' mv.2.2.2 (by omega) hs' (hnw.mono (by omega)) (ts'.trans tws.symm)).step ?_
  intro work' _ _ _ ⟨_, hw', tw', ew'⟩
  bstep used' e18
  bstep gross' e19
  refine (slipM_bwp hs e15 e2 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)).step ?_
  intro acc' _ _ _ ⟨_, hac, a1, a2⟩
  bstep k e20
  bstep cnt' e21
  bstep op₂ e23
  bstep op' e24
  bstep s' e25
  rw [e15, maskOf_getLsbD_zero] at e18 e19 e20 e24
  rw [k0] at e18 e19
  rw [k0, k1] at e20
  refine (goM_bwp (c := ⟨r.1, cw.t, acc', cw.s0, cw.s1, cnt', cw.next, used', gross', slots', work'⟩) (by wlt) (by wlt) (by wlt)
    ⟨by dlt, by dlt, by dlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, hs'.mono (by omega), hw'.mono (by omega)⟩
    (ts'.length.trans rfl) (tw'.trans (tws.trans ts'.symm))).weaken ?_
  intro ret _ _ _ next_
  have next_ : Run H Q mem (V op'.id) ⟨r.1.v V, cw.t.v V, acc'.v V, V cw.s0.id, V cw.s1.id, V cnt'.id, V cw.next.id, V used'.id, V gross'.id,
    vs V slots', vs V work'⟩ (V ret.id) := next_
  unfold Run at next_
  dsimp only at next_
  show End H Q mem (cw.res.v V) (V cw.next.id) (vs V cw.slots) (cw.acc.v V) (V cw.s0.id) (V cw.s1.id) (V cw.cnt.id) (V ret.id) ∨
    ∃ (k : Slip) (ks : List Slip) (res : Dg) (next : Word) (slots : List SlotW), k.Canon ∧ opOf k = opAt mem (V 1) ∧
      (resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V cw.work)) (V cw.used.id).toNat
        (V cw.gross.id).toNat (opAt mem (V 1))).2 = answerOf k ∧
      (∀ ht : (termsOf (cw.t.v V)).Ok, (lob (termsOf (cw.t.v V)) ht).Took opOf answerOf
        (resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V cw.work)) (V cw.used.id).toNat
          (V cw.gross.id).toNat (opAt mem (V 1))).1 ks (bookOf res next slots)) ∧
      ChainIn H Q (cw.acc.v V) (flat (k :: ks)) ∧
      End H Q mem res next slots (chainFrom H (cw.acc.v V) (flat (k :: ks))) (V cw.s0.id) (V cw.s1.id) (V cw.cnt.id + w64 (k :: ks).length) (V ret.id)
  have okb : (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)).Ok := okb
  have okt : (termsOf (cw.t.v V)).Ok := okt
  have W' : sweep sb (if lb then some (V limit.id).toNat else none) (left (slotsOf (vs V cw.work))) (slotsOf (vs V cw.work))
      (netOf (termsOf (cw.t.v V)) sb (V w.1.b.id).toNat - (V cw.used.id).toNat) (V cw.gross.id).toNat =
      if lv then
        if (V mv.1.id).toNat = (V rem.id).toNat then some (slotsOf (vs V mv.2.2.2), (V gross₁.id).toNat)
        else sweep sb (if lb then some (V limit.id).toNat else none) (left (slotsOf (vs V mv.2.2.2))) (slotsOf (vs V mv.2.2.2))
          ((V rem.id).toNat - (V mv.1.id).toNat) (V gross₁.id).toNat
      else none := by
    rw [net_, ← rem_, gross_]; exact M.walks _
  by_cases hd : (rb || !lv) = true
  · -- The order ends here.
    rw [hd] at a2 ew'
    have a2 := a2 rfl
    rw [hd, ite_eq_left rfl] at e18 e19 e20 e24
    rw [ite_eq_left rfl] at ew'
    have key := ended (b := bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (b' := bookOf (r.1.v V) (V cw.next.id) (vs V slots'))
      (paid := (V r.2.1.id).toNat) (sell := sb) (amount := (V w.1.b.id).toNat) (least := (V w.1.c.id).toNat) (g := (V gross₁.id).toNat)
      (used := (V cw.used.id).toNat) (gross := (V cw.gross.id).toNat) (new := slotsOf (vs V mv.2.2.2)) (fin := rb && lv)
      (limit := if lb then some (V limit.id).toNat else none) (work := slotsOf (vs V cw.work))
      (ok := rb && lv && decide ((swapped (termsOf (cw.t.v V)) (poolOf (cw.res.v V)) sb (V w.1.b.id).toNat (V gross₁.id).toNat
        (V w.1.c.id).toNat).2 ≠ 0)) okt okb
      (by
        rw [W']
        cases rb <;> cases lv <;> simp at hd hrb ⊢
        simp [hrb])
      (fun h => M.ok (by cases rb <;> cases lv <;> simp at h ⊢)) rfl r2 rfl
      (by
        show slotsOf (vs V slots') = _
        rw [es']
        split <;> rfl) r3
    obtain ⟨res, okq⟩ := key
    rw [opat, res]
    have cn : V cnt'.id = V cw.cnt.id + 1#64 := by rw [e21, e20]
    let sl : Slip := ⟨⟨V w.1.a.id, V w.1.b.id, V w.1.c.id, V r.2.1.id⟩, if lb then ⟨V limit.id, V zero.id, V zero.id, V zero.id⟩ else Dg.zero⟩
    have twos : sl.two = lb := hlb
    have canon : sl.Canon := fun h => by rw [twos] at h; show (if lb = true then _ else _) = _; rw [h]; rfl
    have osl : opOf sl = .take sb (V w.1.b.id).toNat (V w.1.c.id).toNat (if lb then some (V limit.id).toNat else none) := by
      show (if isQuote (V w.1.a.id) then _ else LobOp.take ((V w.1.a.id).getLsbD 0) _ _ (if sl.two then some sl.y.a.toNat else none)) = _
      rw [quotes, ite_eq_right Bool.false_ne_true, hsb, twos]
      cases lb <;> rfl
    have asl : answerOf sl = .paid (V r.2.1.id).toNat := by
      show (if isQuote (V w.1.a.id) then _ else _) = _
      rw [quotes, ite_eq_right Bool.false_ne_true]
    have blk : sl.blocks = if lb then [⟨V w.1.a.id, V w.1.b.id, V w.1.c.id, V r.2.1.id⟩, ⟨V limit.id, V zero.id, V zero.id, V zero.id⟩]
        else [⟨V w.1.a.id, V w.1.b.id, V w.1.c.id, V r.2.1.id⟩] := by
      unfold Slip.blocks; rw [twos]; cases lb <;> rfl
    have a2 : acc'.v V = chainFrom H (cw.acc.v V) sl.blocks ∧ ChainIn H Q (cw.acc.v V) sl.blocks := by rw [blk]; exact a2
    rw [ew', e18, e19] at next_
    rcases next_ okq okt okq.slots (within_idle _ _) (by decide) with f | ⟨k', ks, res', nx, sls, ck, ok_, pk, tk, ch, en⟩
    · rw [a2.1, cn] at f
      refine .inr ⟨sl, [], _, _, _, canon, osl, asl.symm, fun _ => rfl, ?_, ?_⟩
      · rw [flat_cons]; exact ChainIn.append.2 ⟨a2.2, trivial⟩
      · rw [flat_cons, chainFrom_append]; exact f
    · have idle : resumed (termsOf (cw.t.v V)) (bookOf (r.1.v V) (V cw.next.id) (vs V slots')) (slotsOf (vs V slots')) (0#64 : Word).toNat
          (0#64 : Word).toNat (opAt mem (V op'.id)) = answer (termsOf (cw.t.v V)) (bookOf (r.1.v V) (V cw.next.id) (vs V slots')) (opAt mem (V op'.id)) :=
        resumed_idle _ (bookOf (r.1.v V) (V cw.next.id) (vs V slots')) _
      rw [idle, ← ok_] at pk tk
      refine .inr ⟨sl, k' :: ks, res', nx, sls, canon, osl, asl.symm, fun ht => ⟨ck, pk, tk ht⟩, ?_, ?_⟩
      · rw [flat_cons]
        refine ChainIn.append.2 ⟨a2.2, ?_⟩
        rw [← a2.1]; exact ch
      · rw [flat_cons, chainFrom_append, ← a2.1]
        have : V cw.cnt.id + 1#64 + w64 (k' :: ks).length = V cw.cnt.id + w64 (sl :: k' :: ks).length := by
          rw [show (sl :: k' :: ks).length = (k' :: ks).length + 1 from rfl, w64, w64, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]
        rw [cn, this] at en
        exact en
  · -- It goes on to the next quote.
    have hd : (rb || !lv) = false := by simpa using hd
    obtain ⟨hr0, hl1⟩ : rb = false ∧ lv = true := by cases rb <;> cases lv <;> simp at hd ⊢
    subst hr0 hl1
    have a1 := a1 rfl
    simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ite_false] at e18 e19 e20 e24 ew'
    simp only [Bool.false_and, Bool.false_eq_true, ite_false] at r2 es'
    have ne : ¬ (V mv.1.id).toNat = (V rem.id).toNat := of_decide_eq_false hrb
    have fit := M.fits rfl
    have used_ : (V used₁.id).toNat = (V cw.used.id).toNat + (V mv.1.id).toNat := by rw [e10]; exact add_word (by omega)
    have cn : V cnt'.id = V cw.cnt.id := by rw [e21, e20]; exact BitVec.add_zero _
    have book_ : bookOf (r.1.v V) (V cw.next.id) (vs V slots') = bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots) := by
      unfold bookOf; rw [r2, es']
    have same : resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V cw.work)) (V cw.used.id).toNat
          (V cw.gross.id).toNat (opAt mem (V 1)) =
        resumed (termsOf (cw.t.v V)) (bookOf (cw.res.v V) (V cw.next.id) (vs V cw.slots)) (slotsOf (vs V mv.2.2.2)) (V used₁.id).toNat
          (V gross₁.id).toNat (opAt mem (V 1)) := by
      rw [opat]
      simp only [resumed]
      rw [W']
      simp only [ne, ite_true, ite_false]
      rw [net_, used_, rem_, Nat.sub_sub]
    rw [same]
    rw [ew', e18, e19, e24, v1, a1, cn, book_] at next_
    rcases next_ okb okt (M.ok rfl) (by rw [opat]; show _ ≤ netOf _ _ _; rw [net_, used_]; omega) glim with f | f
    · exact .inl (by
        have e : r.1.v V = cw.res.v V := by
          have := congrArg dgOf' r2
          simpa only [dgOf'_poolOf] using this
        rw [e, es'] at f; exact f)
    · exact .inr f

#assert_std_axioms ended lob_take_region

end PanZk.Zkvm.ProofFission.Lob
