import Dsig.DarkCoord.Fba

/-! # `Dsig.DarkCoord.FbaSound` — a satisfying batch tape is a chain of satisfied templates

`batchTape_sound`: if the batch tape the verifier proves against (`Fba.batchTape s`) holds at
`w`, then there are assignments of the three templates, each satisfying its template, that agree
with the statement and with each other: the head's; one per order (`ChainOk`), with the order's
parameters (`OrderStmt.params`), the head's output as its input `d` and the previous order's nine
outputs as its other inputs (zeros for the first order); and the tail's, with the tail's
parameters, `d`, and the last order's outputs.

This is the composition half of the batch's soundness. What each template's satisfaction means
(the seal, ranges, fill bounds, eligibility at `d` and at the tick, the marginal ranking, and the
tail's clearing conditions) is not proved here yet.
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

end Dsig.DarkCoord.Fba
