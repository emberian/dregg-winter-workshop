import Dsig.DarkCoord.Fba

/-! # `Dsig.DarkCoord.FbaSound` — a satisfying batch tape is a chain of satisfied templates

`batchTape_sound`: if the batch tape the verifier proves against (`Fba.batchTape s`) holds at
`w`, then there are assignments of the three templates, each satisfying its template, that agree
with the statement and with each other: the head's; one per order (`ChainOk`), with the order's
parameters (`OrderStmt.params`), the head's output as its input `d` and the previous order's nine
outputs as its other inputs (zeros for the first order); and the tail's, with the tail's
parameters, `d`, and the last order's outputs.

`tailR_sound`: what a satisfying tail assignment means for interface values in range (both
filled sums are the volume, `min(supply, demand)` is the volume, no slope at `d`, `d` is the first
such tick, a positive volume exceeds the supply below the public tick). Its teeth are the Rust
forged-clearing tests over the composed tape (`dark_fba::tests::residual_trust_forged_clearing_*`,
`order_outputs_and_note_bits_bind`).

Not proved yet: what an order template's satisfaction means (the seal, ranges, fill bounds, the
owner key as the note XOR the packed fill word, eligibility at `d` and at the tick, the running
sums and the marginal ranking, with its outputs in range), and the batch specification that it
and `tailR_sound` fold to over `ChainOk`.
-/

namespace Dsig.DarkCoord.Fba

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder

set_option autoImplicit false

/-! ## 1. Shapes -/

/-- The `k`-th of the last `n` base wires of a template (its `k`-th output). -/
def outWire (t : R1csTape) (n k : Nat) : Nat := (t.baseIds.drop (t.baseIds.length - n)).getD k 0

theorem allocBases_baseRev_length : ∀ (n : Nat) (b : TB),
    (allocBases n b).2.baseRev.length = b.baseRev.length + n
  | 0, _ => rfl
  | n + 1, b => by
    simp only [allocBases]
    rw [allocBases_baseRev_length n]
    simp only [allocBase, List.length_cons]
    omega

theorem linEqs_baseRev : ∀ (os vs : List R1csLin) (b : TB), (linEqs os vs b).baseRev = b.baseRev
  | o :: os, v :: vs, b => by simp only [linEqs]; rw [linEqs_baseRev os vs]; rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem order_baseIds_length : numOutputs ≤ orderCircuit.tape.baseIds.length := by
  simp only [orderCircuit, finish, List.length_reverse, orderB, linEqs_baseRev,
    allocBases_baseRev_length]
  omega

theorem head_baseIds_length : 1 ≤ headCircuit.tape.baseIds.length := by
  simp only [headCircuit, finish, List.length_reverse, headB, linEqs_baseRev,
    allocBases_baseRev_length]
  omega

theorem outForms_length (t : R1csTape) (p : Placed) (n : Nat) (h : n ≤ t.baseIds.length) :
    (outForms t p n).length = n := by
  simp only [outForms, List.length_map, List.length_drop]
  omega

theorem eval_outForms (t : R1csTape) (p : Placed) (n k : Nat) (h : n ≤ t.baseIds.length) (hk : k < n)
    (w : Nat → Fp61) :
    evalR1csLin ((outForms t p n).getD k R1csLin.zero) w = pullL p.map w (outWire t n k) := by
  have hl : k < (t.baseIds.drop (t.baseIds.length - n)).length := by
    rw [List.length_drop]; omega
  simp only [outForms, outWire, pullL, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]

/-! ## 2. The chain of orders -/

/-- A statement whose header states and digests have their lengths. -/
def FbaStmt.WF (s : FbaStmt) : Prop := ∀ o ∈ s.orders, o.state.length = 16 ∧ o.digest.length = 6

theorem OrderStmt.params_length (o : OrderStmt) (tick : Nat) (h : o.state.length = 16 ∧ o.digest.length = 6) :
    (o.params tick).length = orderNumParams := by
  simp only [OrderStmt.params, List.length_map, List.length_append, h.1, h.2, bitsOf,
    List.length_range, List.length_cons, List.length_nil, orderNumParams]

/-- Assignments `ws` of the order template, one per order of `os`: each satisfies the template,
    holds the order's parameters, the value `dv` as input `0` and `prev` as inputs `1..9`; its
    outputs are the next order's `prev`, and `fin` are the outputs of the last (`prev` if there
    is none). -/
def ChainOk (tick : Nat) (dv : Fp61) : List OrderStmt → (Nat → Fp61) → List (Nat → Fp61) → (Nat → Fp61) → Prop
  | [], prev, ws, fin => ws = [] ∧ ∀ k < numOutputs, fin k = prev k
  | o :: os, prev, ws, fin => ∃ v rest, ws = v :: rest ∧
      evalR1csTape orderCircuit.tape v = true ∧
      (∀ j < orderNumParams, v j = (o.params tick).getD j (Fp61.ofNat 0)) ∧
      v orderNumParams = dv ∧
      (∀ k < numOutputs, v (orderNumParams + 1 + k) = prev k) ∧
      ∃ next : Nat → Fp61, (∀ k < numOutputs, next k = v (outWire orderCircuit.tape numOutputs k)) ∧
        ChainOk tick dv os next rest fin

theorem placeOrders_length (tick : Nat) (d : R1csLin) (h : numOutputs ≤ orderCircuit.tape.baseIds.length) :
    ∀ (os : List OrderStmt) (prev : List R1csLin) (next : Nat), prev.length = numOutputs →
      (placeOrders tick d os prev next).2.1.length = numOutputs
  | [], _, _, hp => hp
  | o :: os, prev, next, _ => by
    simp only [placeOrders]
    exact placeOrders_length tick d h os _ _ (outForms_length _ _ _ h)

theorem placeOrders_sound (tick : Nat) (d : R1csLin) (w : Nat → Fp61) :
    ∀ (os : List OrderStmt) (prev : List R1csLin) (next : Nat),
      (∀ o ∈ os, o.state.length = 16 ∧ o.digest.length = 6) → prev.length = numOutputs →
      (∀ p ∈ (placeOrders tick d os prev next).1, p.rows.all (fun r => evalR1csQuadRow r w) = true) →
      ChainOk tick (evalR1csLin d w) os (fun k => evalR1csLin (prev.getD k R1csLin.zero) w)
        ((placeOrders tick d os prev next).1.map fun p => pullL p.map w)
        (fun k => evalR1csLin ((placeOrders tick d os prev next).2.1.getD k R1csLin.zero) w)
  | [], prev, next, _, _, _ => by
    simp [placeOrders, ChainOk]
  | o :: os, prev, next, hWF, hLen, hRows => by
    simp only [placeOrders, List.map_cons] at hRows ⊢
    have hoWF := hWF o (List.mem_cons_self ..)
    have hPL := o.params_length tick hoWF
    let p := place orderCircuit.tape ⟨o.params tick, d :: prev, next⟩
    have hHold : evalR1csTape orderCircuit.tape (pullL p.map w) = true := by
      rw [← evalRows_place]; exact hRows p (List.mem_cons_self ..)
    refine ⟨pullL p.map w, _, rfl, hHold, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact place_param _ _ j (by rw [hPL]; exact hj) w
    · rw [place_input _ _ _ (by rw [hPL]; exact Nat.le_refl _) (by simp only [hPL, List.length_cons]; omega) w]
      simp only [hPL, Nat.sub_self, List.getD_cons_zero]
    · intro k hk
      rw [place_input _ _ _ (by simp only [hPL]; omega) (by simp only [hPL, List.length_cons, hLen]; omega) w]
      simp only [hPL, show orderNumParams + 1 + k - orderNumParams = k + 1 by omega, List.getD_cons_succ]
    · refine ⟨fun k => evalR1csLin ((outForms orderCircuit.tape p numOutputs).getD k R1csLin.zero) w,
        fun k hk => eval_outForms _ _ _ _ order_baseIds_length hk w, ?_⟩
      exact placeOrders_sound tick d w os _ _ (fun o' h' => hWF o' (List.mem_cons_of_mem _ h'))
        (outForms_length _ _ _ order_baseIds_length) (fun q hq => hRows q (List.mem_cons_of_mem _ hq))

/-! ## 3. The batch -/

/-- **The batch tape is the chain of its templates.** -/
theorem batchTape_sound (s : FbaStmt) (hs : s.WF) (w : Nat → Fp61)
    (h : evalR1csTape (batchTape s) w = true) :
    ∃ (hv : Nat → Fp61) (ws : List (Nat → Fp61)) (fin tv : Nat → Fp61),
      evalR1csTape headCircuit.tape hv = true ∧
      ChainOk s.tick (hv (outWire headCircuit.tape 1 0)) s.orders (fun _ => Fp61.ofNat 0) ws fin ∧
      evalR1csTape tailCircuit.tape tv = true ∧
      (∀ j < tailNumParams, tv j = s.tailParams.getD j (Fp61.ofNat 0)) ∧
      tv tailNumParams = hv (outWire headCircuit.tape 1 0) ∧
      ∀ k < numOutputs, tv (tailNumParams + 1 + k) = fin k := by
  unfold batchTape at h
  rw [evalR1csTape_assemble] at h
  let hp := place headCircuit.tape ⟨[], [], 0⟩
  let d := (outForms headCircuit.tape hp 1).getD 0 R1csLin.zero
  let zeros := (List.range numOutputs).map fun _ => R1csLin.zero
  let os := placeOrders s.tick d s.orders zeros hp.next
  let tp := place tailCircuit.tape ⟨s.tailParams, d :: os.2.1, os.2.2⟩
  have hParts : (batchParts s).1 = hp :: os.1 ++ [tp] := rfl
  rw [hParts] at h
  have hd : evalR1csLin d w = pullL hp.map w (outWire headCircuit.tape 1 0) :=
    eval_outForms _ _ _ _ head_baseIds_length (by omega) w
  have hZ : (fun k => evalR1csLin (zeros.getD k R1csLin.zero) w) = fun _ => Fp61.ofNat 0 := by
    funext k
    have : zeros.getD k R1csLin.zero = R1csLin.zero := by
      simp only [zeros, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (List.range numOutputs)[k]? <;> rfl
    rw [this, evalR1csLin_zero]
  have hChain := placeOrders_sound s.tick d w s.orders zeros hp.next hs (by simp [zeros, numOutputs])
    (fun q hq => h q (List.mem_cons_of_mem _ (List.mem_append_left _ hq)))
  rw [hZ, hd] at hChain
  have hTP : (s.tailParams).length = tailNumParams := rfl
  have hOL : os.2.1.length = numOutputs :=
    placeOrders_length _ _ order_baseIds_length _ _ _ (by simp [zeros, numOutputs])
  refine ⟨pullL hp.map w, _, _, pullL tp.map w, ?_, hChain, ?_, ?_, ?_, ?_⟩
  · rw [← evalRows_place]; exact h hp (List.mem_cons_self ..)
  · rw [← evalRows_place]; exact h tp (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · intro j hj; exact place_param _ _ j (by rw [hTP]; exact hj) w
  · rw [place_input _ _ _ (by rw [hTP]; exact Nat.le_refl _) (by simp only [hTP, List.length_cons]; omega) w, ← hd]
    simp only [hTP, Nat.sub_self, List.getD_cons_zero]
  · intro k hk
    rw [place_input _ _ _ (by simp only [hTP]; omega) (by simp only [hTP, List.length_cons, hOL]; omega) w]
    simp only [hTP, show tailNumParams + 1 + k - tailNumParams = k + 1 by omega, List.getD_cons_succ]
    rfl

/-! ## 4. The tail -/

theorem ofNat_inj_lt {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := by
  have := congrArg Fp61.val h
  rwa [ofNat_val_of_lt ha, ofNat_val_of_lt hb] at this

theorem lt_p61_of_lt34 {a : Nat} (h : a < 2 ^ 34) : a < p61 := by
  rw [p61_val]; have : (2 : Nat) ^ 34 = 17179869184 := rfl; omega

/-- **What a satisfying tail assignment means**, for interface values in range: both filled sums
    are the volume, `min(supply, demand)` is the volume, the strict demand is at most the supply
    (no slope at `d`), `d` is the first tick whose strict supply reaches the demand (`d = 0` or the
    strict supply is below the demand), and a positive volume exceeds the supply strictly below
    the public tick. Wires: `0` volume, `1` the indicator `volume > 0`, `2` `d`, then filled
    (sell, buy), demand, strict demand, supply, strict supply, earlier supply. -/
theorem tailR_sound {w : Nat → Fp61} (h : evalR1csTape tailCircuit.tape w = true)
    {vol vpos dv f0 f1 dem sd sup ss es : Nat}
    (h0 : w 0 = Fp61.ofNat vol) (h1 : w 1 = Fp61.ofNat vpos) (h2 : w 2 = Fp61.ofNat dv)
    (h3 : w 3 = Fp61.ofNat f0) (h4 : w 4 = Fp61.ofNat f1) (h5 : w 5 = Fp61.ofNat dem)
    (h6 : w 6 = Fp61.ofNat sd) (h7 : w 7 = Fp61.ofNat sup) (h8 : w 8 = Fp61.ofNat ss)
    (h9 : w 9 = Fp61.ofNat es)
    (lvol : vol < 2 ^ 34) (ld : dv < 2 ^ 7) (l0 : f0 < 2 ^ 34) (l1 : f1 < 2 ^ 34)
    (lde : dem < 2 ^ 34) (lsd : sd < 2 ^ 34) (lsu : sup < 2 ^ 34) (lss : ss < 2 ^ 34)
    (les : es < 2 ^ 34) :
    f0 = vol ∧ f1 = vol ∧ min sup dem = vol ∧ sd ≤ sup ∧ (dem ≤ ss → dv = 0) ∧
      (vpos = 1 → es < vol) := by
  have hF : Holds w tailB := holds_of_finish h
  let pub := allocBases (tailNumParams + numInputs) TB.empty
  let i := inW tailNumParams
  let b1 := linEq (i 1) (R1csLin.wire 0) pub.2
  let b2 := linEq (i 2) (R1csLin.wire 0) b1
  let sLtD := ltBounded (i 5) (i 3) 34 b2
  let minSD := selectVal sLtD.1 (i 5) (i 3) sLtD.2
  let b3 := linEq minSD.1 (R1csLin.wire 0) minSD.2
  let slope := ltBounded (i 5) (i 4) 34 b3
  let b4 := linEq slope.1 R1csLin.zero slope.2
  let prevLt := ltBounded (i 6) (i 3) 34 b4
  let hasPrev := ltBounded R1csLin.zero (i 0) 7 prevLt.2
  let b5 := eqZero (notBit prevLt.1) hasPrev.1 hasPrev.2
  let erOk := ltBounded (i 7) (R1csLin.wire 0) 34 b5
  have hEq : tailB = eqZero (R1csLin.wire 1) (linSub erOk.1 R1csLin.one) erOk.2 := rfl
  rw [hEq] at hF
  have hEr : Holds w erOk.2 := Holds.of_keeps (keeps_eqZero _ _ _) hF
  have hB5 : Holds w b5 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hEr
  have hHP : Holds w hasPrev.2 := Holds.of_keeps (keeps_eqZero _ _ _) hB5
  have hPL : Holds w prevLt.2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hHP
  have hB4 : Holds w b4 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hPL
  have hSl : Holds w slope.2 := Holds.of_keeps (keeps_linEq _ _ _) hB4
  have hB3 : Holds w b3 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hSl
  have hMS : Holds w minSD.2 := Holds.of_keeps (keeps_linEq _ _ _) hB3
  have hSD : Holds w sLtD.2 := Holds.of_keeps (keeps_selectVal _ _ _ _) hMS
  have hB2 : Holds w b2 := Holds.of_keeps (keeps_ltBounded _ _ _ _) hSD
  have hB1 : Holds w b1 := Holds.of_keeps (keeps_linEq _ _ _) hB2
  have ev : ∀ k, evalR1csLin (i k) w = w (tailNumParams + k) := fun k => evalR1csLin_wire _ w
  have ev0 : evalR1csLin (R1csLin.wire 0) w = Fp61.ofNat vol := by rw [evalR1csLin_wire, h0]
  have hp := lt_p61_of_lt34 lvol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := linEq_sound hB1
    rw [ev, ev0] at e
    exact ofNat_inj_lt (lt_p61_of_lt34 l0) hp (h3 ▸ e)
  · have e := linEq_sound hB2
    rw [ev, ev0] at e
    exact ofNat_inj_lt (lt_p61_of_lt34 l1) hp (h4 ▸ e)
  · have s := ltBounded_sound hSD (by decide) (by rw [ev]; exact h7) (by rw [ev]; exact h5) lsu lde
    have e := linEq_sound hB3
    rw [selectVal_sound hMS s.1, ev, ev, ev0] at e
    by_cases hlt : sup < dem
    · rw [s.2.mpr hlt] at e
      simp only [ite_true] at e
      rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact ofNat_inj_lt (lt_p61_of_lt34 lsu) hp (h7 ▸ e)
    · have hn : ¬ evalR1csLin sLtD.1 w = Fp61.ofNat 1 := fun hh => hlt (s.2.mp hh)
      simp only [hn, ite_false] at e
      rw [Nat.min_eq_right (by omega)]
      exact ofNat_inj_lt (lt_p61_of_lt34 lde) hp (h5 ▸ e)
  · have s := ltBounded_sound hSl (by decide) (by rw [ev]; exact h7) (by rw [ev]; exact h6) lsu lsd
    have e := linEq_sound hB4
    rw [evalR1csLin_zero] at e
    have : ¬ sup < sd := fun hh => absurd ((s.2.mpr hh).symm.trans e) (by decide)
    omega
  · intro hle
    have s := ltBounded_sound hPL (by decide) (by rw [ev]; exact h8) (by rw [ev]; exact h5) lss lde
    have t := ltBounded_sound hHP (by decide) (by rw [evalR1csLin_zero]) (by rw [ev]; exact h2)
      (by decide) ld
    have nb := notBit_sound s.1
    rcases eqZero_sound hB5 with e | e
    · -- `previous = 0`: the strict supply is below the demand.
      have hpz : evalR1csLin prevLt.1 w = Fp61.ofNat 1 := by
        rcases s.1 with hz | ho
        · exact absurd (nb.2.mpr hz) (by rw [e]; decide)
        · exact ho
      exact absurd (s.2.mp hpz) (by omega)
    · have : ¬ 0 < dv := fun hh => absurd ((t.2.mpr hh).symm.trans e) (by decide)
      omega
  · intro hv
    have s := ltBounded_sound hEr (by decide) (by rw [ev]; exact h9) ev0 les lvol
    rcases eqZero_sound hF with e | e
    · rw [evalR1csLin_wire, h1, hv] at e; exact absurd e (by decide)
    · rw [evalR1csLin_linSub, evalR1csLin_one] at e
      have e' : evalR1csLin erOk.1 w = Fp61.ofNat 1 := by
        rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl] at e
        exact LawfulCommRing.eq_of_sub_eq_zero e
      exact s.2.mp e'

end Dsig.DarkCoord.Fba
