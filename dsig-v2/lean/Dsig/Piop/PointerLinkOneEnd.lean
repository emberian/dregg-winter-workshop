-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkOneChain

/-!
# `Dsig.Piop.PointerLinkOneEnd` — soundness of the one-part, one-host pointer link verifier model

`pointer_link_sound`: for the verifier model `V.Accepts` of `Dsig.Piop.PointerLinkVerifier`
(`PointerLinkCo::verify_in` for a bound link, one indexed part, one host, a claim batch per
segment), if the committed tables do not satisfy the relation `Good`, then for every prover
strategy the challenge vectors in `S^N` on which the verifier accepts and the three claims it
returns hold number at most `errorNumerator L · |S|^N / |S|`. The theorem is about the model: the
challenges are the coordinates of `u` (no Fiat-Shamir), and the claims are taken to hold on the
segments' multilinear extensions.

It is the count (`Red.count`) of the round-by-round soundness `chain_sound` of
`Dsig.Piop.PointerLinkOneChain`, with `chain_degSum` and `chain_N`, through the bridge
`chain_accepts`: wherever the verifier accepts with true claims, the chain runs to the state `s12`
and its final claim holds. `comp_run_take` and `batchRed_run` compute the runs of a composition and
of a claim batch; `run_rv` … `run_P` show that each stage's run computes the verifier's quantities.
-/

namespace Dsig.Piop.PointerLink

namespace One

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound

/-! ## 1. Runs of a composition and of a claim batch -/

section Runs

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- The run of `ρ₁.comp ρ₂` on the first `n'` challenges, from the runs of its parts. -/
theorem comp_run_take {A B C : Type} (ρ₁ : Red R A B) (ρ₂ : Red R B C) (P : Strat R) (a : A) (u : List R)
    (n n' : Nat) (hn : ρ₁.N = n) (hn' : n + ρ₂.N = n') (b : B) (c : C)
    (h₁ : ρ₁.run P a (u.take n) = some b)
    (h₂ : ρ₂.run (fun p => P (u.take n ++ p)) b (seg u n ρ₂.N) = some c) :
    (ρ₁.comp ρ₂).N = n' ∧ (ρ₁.comp ρ₂).run P a (u.take n') = some c := by
  refine ⟨by rw [Red.comp_N, hn, hn'], ?_⟩
  subst hn hn'
  show (match ρ₁.run P a ((u.take (ρ₁.N + ρ₂.N)).take ρ₁.N) with
    | none => none
    | some b => ρ₂.run (fun p => P ((u.take (ρ₁.N + ρ₂.N)).take ρ₁.N ++ p)) b ((u.take (ρ₁.N + ρ₂.N)).drop ρ₁.N)) = some c
  rw [take_take_add, h₁, take_drop_seg]
  exact h₂

theorem comp_run_eq {A B C : Type} (ρ₁ : Red R A B) (ρ₂ : Red R B C) (P : Strat R) (a : A) (rs : List R) (b : B)
    (h : ρ₁.run P a (rs.take ρ₁.N) = some b) :
    (ρ₁.comp ρ₂).run P a rs = ρ₂.run (fun p => P (rs.take ρ₁.N ++ p)) b (rs.drop ρ₁.N) := by
  show (match ρ₁.run P a (rs.take ρ₁.N) with
    | none => none
    | some b => ρ₂.run (fun p => P (rs.take ρ₁.N ++ p)) b (rs.drop ρ₁.N)) = _
  rw [h]

theorem batchRed_run {X Y : Type} (node : Nat → R) (kR kV f M : Nat) (vs : X → List R) (Ls : X → List (Nat → R))
    (m : X → Nat → R) (ok : X → Bool) (fin : X → R → List R → R → Y) (P : Strat R) (x : X) (β : R) (xs : List R)
    (hf : xs.length = f) (c' : R)
    (hsc : scRunNodes node (fun pref => P (β :: pref) kR) (fun _ => 2) [] (Spine.rlc β (vs x)) xs = some c')
    (hval : c' = mul ((P (β :: xs) kV).getD 0 zero) (Spine.rlc β ((Ls x).map (fun L => mle L xs)))) :
    (batchRed node kR kV f M vs Ls m ok fin).run P x (β :: xs) = some (fin x β xs ((P (β :: xs) kV).getD 0 zero)) := by
  have t1 : (β :: xs).take (1 + f) = β :: xs := List.take_of_length_le (by simp; omega)
  have d1 : (β :: xs).drop (1 + f) = [] := List.drop_of_length_le (by simp; omega)
  have hsc' : scRunNodes node (fun pref => P ([β] ++ pref) kR) (fun _ => 2) [] (Spine.rlc β (vs x)) xs = some c' := hsc
  have hin : ((betaRed f M vs Ls m ok).comp (scRedNodes node kR f (fun _ => 2) (batchTerms Ls m) (fun xb => ok xb.1))).run
      P x (β :: xs) = some ((x, β), xs, c') := by
    rw [comp_run_eq _ _ P x (β :: xs) ((x, β), Spine.rlc β (vs x)) rfl]
    show (scRunNodes node (fun pref => P ([β] ++ pref) kR) (fun _ => 2) [] (Spine.rlc β (vs x)) xs).map
      (fun c' => ((x, β), xs, c')) = _
    rw [hsc']; rfl
  unfold batchRed
  rw [comp_run_eq _ _ P x (β :: xs) ((x, β), xs, c') (by rw [show (1 + f : Nat) = _ from rfl] at t1; exact (congrArg _ t1).trans hin)]
  show (if c' = mul ((P ((β :: xs).take (1 + f) ++ []) kV).getD 0 zero) (Spine.rlc β ((Ls x).map (fun L => mle L xs)))
    then some (fin x β xs ((P ((β :: xs).take (1 + f) ++ []) kV).getD 0 zero)) else none) = _
  rw [t1, List.append_nil, ite_eq_left hval]

end Runs

/-! ## 2. The honest run of the chain on an accepted challenge vector -/

section Bridge

variable {R : Type} [LawfulField R] [DecidableEq R] (L : Shape) (T : Tables) (node : Nat → R) (g : R) (G : List R)
  (P : Prover R) (u : List R)

theorem take_c1_take6 : (u.take L.c1).take 6 = u.take 6 := by
  have := c1_ge L; rw [List.take_take, Nat.min_eq_left (by omega)]

theorem γU_take : γU L (u.take L.c1) = V.γ L u := by
  have := c1_ge L; unfold γU V.γ; rw [getD_take' _ _ _ (by omega)]

theorem τU_take : τU L (u.take L.c1) = V.τ L u := by
  have := c1_ge L; unfold τU V.τ; rw [seg_take' _ _ _ _ (by simp only [Shape.oτ]; omega)]

theorem αU_take : αU L (u.take L.c1) = V.α L u := by
  have := c1_ge L; unfold αU V.α; rw [seg_take' _ _ _ _ (by simp only [Shape.c1]; omega)]

theorem μU_take : μU L (u.take L.c1) = V.μ L u := by
  have := c1_ge L; unfold μU V.μ; rw [getD_take' _ _ _ (by simp only [Shape.c1, Shape.oα]; omega)]

/-- The receiver's states along the honest run. -/
def s2 : St R := { (st0 : St R) with cs := u.take L.c1, rv := V.rvM L P u }
def s4 : St R := { s2 L P u with r := V.rI L u, tv := V.tv L P u, acc := V.acc L P u }
def s5 : St R := { s4 L P u with bt := V.βt L u, xt := V.xt L u, tbv := V.tbv L P u }
def s6 : St R := { s5 L P u with sh := ((V.shr L P u).1, (V.shr L P u).2) }
def s8 : St R := { s6 L P u with lm := seg u L.c3 2 }
def s10 : St R := { s8 L P u with pt := V.rpt L u, vals := V.vals L P u }
def s11 : St R := { s10 L P u with bh := V.βh L u, xh := V.xh L u, hbv := V.hbv L P u }
def s12 : St R := { s11 L P u with bp := V.βp L u, xp := V.xp L u, pbv := V.pbv L P u }


theorem take_cons_append (a : Nat) (pref : List R) (h : a < u.length) :
    u.take a ++ u.getD a zero :: pref = u.take (a + 1) ++ pref := by
  rw [← take_succ_getD u a h, List.append_assoc]; rfl

theorem take_cons_seg (a f : Nat) (h : a < u.length) :
    u.take a ++ u.getD a zero :: seg u (a + 1) f = u.take (a + 1 + f) := by
  rw [take_cons_append u a _ h]
  unfold seg
  rw [← List.take_add]

theorem seg_one_cons (a f : Nat) (h : a < u.length) : seg u a (1 + f + 0) = u.getD a zero :: seg u (a + 1) f := by
  rw [show 1 + f + 0 = f + 1 by omega, seg_cons _ _ _ h]

/-- The challenge layout's prefixes. -/
theorem lay (hu : u.length = L.N) :
    L.c2 = L.c1 + L.w ∧ L.c3 = L.c2 + 1 + L.ft ∧ L.c4 = L.c3 + 2 + L.n ∧ L.c5 = L.c4 + 1 + L.st ∧ u.length = L.c5 + 7 :=
  ⟨rfl, rfl, rfl, rfl, hu⟩

/-! ### The stages' runs -/

theorem run_rv : (stRv L T g G).run (fun p => enc P (u.take L.c1 ++ p)) (((), u.take L.c1), ((), u.take L.c1)) (seg u L.c1 0)
    = some ((s2 L P u, V.rvM L P u), u.take L.c1) := by
  show rvF _ (enc P (u.take L.c1 ++ []) 0) = _
  rw [List.append_nil]
  unfold rvF
  exact (ite_eq_left rfl).trans rfl

theorem run_idx (hI : V.ChkI L P node u) :
    (stIdx L T node g).run (fun p => enc P (u.take L.c1 ++ p)) ((s2 L P u, V.rvM L P u), u.take L.c1) (seg u L.c1 L.w)
      = some ((s2 L P u, V.rI L u, mul (V.acc L P u) (V.mSent L P u)), (u.take L.c1, V.rI L u)) := by
  refine (Red.par_run _ _ _ _ _ _ _).mpr ⟨?_, rfl⟩
  show Option.map _ (scRunNodes node (fun pref => enc P (u.take L.c1 ++ pref) 1) (fun _ => 2) [] (V.rvM L P u)
    (seg u L.c1 L.w)) = _
  rw [show scRunNodes node (fun pref => enc P (u.take L.c1 ++ pref) 1) (fun _ => 2) [] (V.rvM L P u) (seg u L.c1 L.w)
    = some (mul (V.acc L P u) (V.mSent L P u)) from hI]
  rfl

theorem mOf_s2 : mOf L (s2 L P u) (V.rI L u) (V.tv L P u) = V.mSent L P u := by
  show add (mul (mle (ind 0) ((V.rI L u).drop L.wk)) (V.tv L P u))
    (mul ((γU L (u.take L.c1)).getD L.C zero) (mle (compress ((u.take L.c1).take 6)) (V.rI L u))) = _
  rw [γU_take, take_c1_take6]
  rfl

theorem run_tv :
    (stTv L T g).run (fun p => enc P (u.take L.c2 ++ p))
      ((s2 L P u, V.rI L u, mul (V.acc L P u) (V.mSent L P u)), (u.take L.c1, V.rI L u)) (seg u L.c2 0)
      = some (s4 L P u) := by
  show tvF L _ (enc P (u.take L.c2 ++ []) 2) = _
  rw [List.append_nil]
  unfold tvF
  refine (ite_eq_left ⟨rfl, rfl, ?_⟩).trans rfl
  show mul (V.acc L P u) (V.mSent L P u) = mul (V.acc L P u) (mOf L (s2 L P u) (V.rI L u) (V.tv L P u))
  rw [mOf_s2]

theorem run_T (hT : V.ChkT L P node u) (hu : u.length = L.N) :
    (stT L T node).run (fun p => enc P (u.take L.c2 ++ p)) (s4 L P u) (seg u L.c2 (1 + L.ft + 0)) = some (s5 L P u) := by
  obtain ⟨e2, e3, e4, e5, eN⟩ := lay L u hu
  have hlt : L.c2 < u.length := by omega
  rw [seg_one_cons u _ _ hlt]
  have hv4 : (enc P (u.take L.c2 ++ V.βt L u :: V.xt L u) 4).getD 0 zero = V.tbv L P u := by
    show P.tbv (u.take L.c2 ++ u.getD L.c2 zero :: seg u (L.c2 + 1) L.ft) = P.tbv (u.take L.c3)
    rw [take_cons_seg u _ _ hlt, e3]
  have hfun : (fun pref => enc P (u.take L.c2 ++ V.βt L u :: pref) 3) = fun pref => P.tb (u.take (L.c2 + 1) ++ pref) := by
    funext pref
    show P.tb (u.take L.c2 ++ u.getD L.c2 zero :: pref) = _
    rw [take_cons_append u _ _ hlt]
  have hrun := batchRed_run node 3 4 L.ft 1 (fun s : St R => [s.tv]) (LsT L) (fun s => mT L T s.r) (ok5 L T) finT
    (fun p => enc P (u.take L.c2 ++ p)) (s4 L P u) (V.βt L u) (V.xt L u) (seg_length _ _ _ (by omega))
    (mul (V.tbv L P u) (V.wT L u)) (by rw [hfun, rlc_single]; exact hT) (by
      rw [hv4]
      congr 1
      show _ = Spine.rlc (V.βt L u) [mle (gamTab (γU L (u.take L.c1)) (colLs L ((u.take L.c1).take 6))) (V.xt L u)]
      have hγ : (V.γ L u).length = L.K := length_pows _ _
      rw [take_c1_take6, γU_take, rlc_single, mle_gamTab _ _ _ (by
        simp only [colLs, List.length_map, List.length_range, hγ, Shape.K]; omega)]
      unfold colLs
      rw [List.map_map]
      rfl)
  refine hrun.trans ?_
  rw [hv4]
  rfl

theorem run_sh (hS : V.ChkS L P u) :
    (stSh (R := R) L T).run (fun p => enc P (u.take L.c3 ++ p)) (s5 L P u) (seg u L.c3 0) = some (s6 L P u) := by
  show shF (s5 L P u) (enc P (u.take L.c3 ++ []) 5) = _
  rw [List.append_nil]
  unfold shF
  exact (ite_eq_left ⟨hS.1, hS.2⟩).trans rfl

theorem rowTS_s8 : rowTS L (s8 L P u) = V.rowT L P u := by
  show rowTargetModel L.d (fun i => (αU L (u.take L.c1)).getD i zero) (fun i => piW (sl L (V.rI L u) i))
    ((seg u L.c3 2).getD 0 zero) ((seg u L.c3 2).getD 1 zero) (V.shr L P u).1 (V.shr L P u).2
    (sumTo (eqTab ((τU L (u.take L.c1)).take L.pv)) L.P) = _
  rw [αU_take, τU_take, seg_getD _ _ _ _ (by decide), seg_getD _ _ _ _ (by decide), Nat.add_zero]
  rfl

theorem run_row (hR : V.ChkR L P node u) :
    (stRow L T node).run (fun p => enc P (u.take (L.c3 + 2) ++ p)) (s8 L P u, rowTS L (s8 L P u)) (seg u (L.c3 + 2) L.n)
      = some (s8 L P u, V.rpt L u, mul (V.summ L P u) (mle (eqTab (V.τ L u)) (V.rpt L u))) := by
  show Option.map _ (scRunNodes node (fun pref => enc P (u.take (L.c3 + 2) ++ pref) 6) (fun _ => L.D) []
    (rowTS L (s8 L P u)) (seg u (L.c3 + 2) L.n)) = _
  rw [rowTS_s8, show scRunNodes node (fun pref => enc P (u.take (L.c3 + 2) ++ pref) 6) (fun _ => L.D) []
    (V.rowT L P u) (seg u (L.c3 + 2) L.n) = some (mul (V.summ L P u) (mle (eqTab (V.τ L u)) (V.rpt L u))) from hR]
  rfl

theorem summOf_s8 : summOf L (s8 L P u) (V.vals L P u) = V.summ L P u := by
  show rowSummandModel L.d (μU L (u.take L.c1)) _ _ _
    (fun i => (αU L (u.take L.c1)).getD i zero) _ _ ((seg u L.c3 2).getD 0 zero) ((seg u L.c3 2).getD 1 zero) = _
  rw [μU_take, αU_take, seg_getD _ _ _ _ (by decide), seg_getD _ _ _ _ (by decide), Nat.add_zero]
  rfl

theorem run_val :
    (stVal (R := R) L T).run (fun p => enc P (u.take L.c4 ++ p))
      (s8 L P u, V.rpt L u, mul (V.summ L P u) (mle (eqTab (V.τ L u)) (V.rpt L u))) (seg u L.c4 0) = some (s10 L P u) := by
  show valF L _ (enc P (u.take L.c4 ++ []) 7) = _
  rw [List.append_nil]
  unfold valF
  refine (ite_eq_left ?_).trans rfl
  show mul (V.summ L P u) (mle (eqTab (V.τ L u)) (V.rpt L u))
    = mul (summOf L (s8 L P u) (V.vals L P u)) (mle (eqTab (τU L (u.take L.c1))) (V.rpt L u))
  rw [summOf_s8, τU_take]

theorem run_H (hH : V.ChkH L P node u) (hu : u.length = L.N) :
    (stH L T node).run (fun p => enc P (u.take L.c4 ++ p)) (s10 L P u) (seg u L.c4 (1 + L.st + 0)) = some (s11 L P u) := by
  obtain ⟨e2, e3, e4, e5, eN⟩ := lay L u hu
  have hlt : L.c4 < u.length := by omega
  rw [seg_one_cons u _ _ hlt]
  have hv9 : (enc P (u.take L.c4 ++ V.βh L u :: V.xh L u) 9).getD 0 zero = V.hbv L P u := by
    show P.hbv (u.take L.c4 ++ u.getD L.c4 zero :: seg u (L.c4 + 1) L.st) = P.hbv (u.take L.c5)
    rw [take_cons_seg u _ _ hlt, e5]
  have hfun : (fun pref => enc P (u.take L.c4 ++ V.βh L u :: pref) 8) = fun pref => P.hb (u.take (L.c4 + 1) ++ pref) := by
    funext pref
    show P.hb (u.take L.c4 ++ u.getD L.c4 zero :: pref) = _
    rw [take_cons_append u _ _ hlt]
  have hrun := batchRed_run node 8 9 L.st 2 vsH (LsH L) (fun s => hF L T (s.pt.drop L.pv)) (ok11 L T) finH
    (fun p => enc P (u.take L.c4 ++ p)) (s10 L P u) (V.βh L u) (V.xh L u) (seg_length _ _ _ (by omega))
    (mul (V.hbv L P u) (V.wH L u)) (by rw [hfun]; exact hH) (by
      rw [hv9]
      congr 1
      show _ = Spine.rlc (V.βh L u) [mle (gT L ((u.take L.c1).take 6) ((V.rpt L u).take L.pv) 0) (V.xh L u),
        mle (gamTab (γU L (u.take L.c1)) (coLs L ((u.take L.c1).take 6) ((V.rpt L u).take L.pv))) (V.xh L u)]
      have hγ : (V.γ L u).length = L.K := length_pows _ _
      rw [take_c1_take6, γU_take, mle_gamTab _ _ _ (by simp only [coLs, List.length_map, List.length_range, hγ]; omega)]
      unfold coLs
      rw [List.map_map]
      rfl)
  refine hrun.trans ?_
  rw [hv9]
  rfl

theorem run_P (hP : V.ChkP L P node u) (hu : u.length = L.N) :
    (stP L T node).run (fun p => enc P (u.take L.c5 ++ p)) (s11 L P u) (seg u L.c5 (1 + 6 + 0)) = some (s12 L P u) := by
  obtain ⟨e2, e3, e4, e5, eN⟩ := lay L u hu
  have hlt : L.c5 < u.length := by omega
  rw [seg_one_cons u _ _ hlt]
  have hv11 : (enc P (u.take L.c5 ++ V.βp L u :: V.xp L u) 11).getD 0 zero = V.pbv L P u := by
    show P.pbv (u.take L.c5 ++ u.getD L.c5 zero :: seg u (L.c5 + 1) 6) = P.pbv (u.take L.N)
    rw [take_cons_seg u _ _ hlt]
    rfl
  have hfun : (fun pref => enc P (u.take L.c5 ++ V.βp L u :: pref) 10) = fun pref => P.pb (u.take (L.c5 + 1) ++ pref) := by
    funext pref
    show P.pb (u.take L.c5 ++ u.getD L.c5 zero :: pref) = _
    rw [take_cons_append u _ _ hlt]
  have hrun := batchRed_run node 10 11 6 (2 * L.d) (fun s => ptrValsOf L s.vals) (LsP L) (fun s => pF T s.pt) (ok12 L T)
    finP (fun p => enc P (u.take L.c5 ++ p)) (s11 L P u) (V.βp L u) (V.xp L u) (seg_length _ _ _ (by omega))
    (mul (V.pbv L P u) (V.wP L u)) (by rw [hfun]; exact hP) (by
      rw [hv11]
      congr 1
      show _ = Spine.rlc (V.βp L u) (((V.ptrPts L u).map eqTab).map (fun t => mle t (V.xp L u)))
      rw [List.map_map]
      rfl)
  refine hrun.trans ?_
  rw [hv11]
  rfl

/-- The final state's claim holds when the verifier's three claims do. -/
theorem final_ok (hv : L.Valid) (hu : u.length = L.N) (hcl : V.ClaimsHold L T P u) :
    finalOut L T (s12 L P u) = true := by
  obtain ⟨e2, e3, e4, e5, eN⟩ := lay L u hu
  have := c1_ge L
  have hw := hv.wsum
  have hf := hv.fits
  have hxt : (V.xt L u).length = L.ft := seg_length _ _ _ (by omega)
  have hr : (V.rI L u).length = L.w := seg_length _ _ _ (by omega)
  have hxh : (V.xh L u).length = L.st := seg_length _ _ _ (by omega)
  have hxp : (V.xp L u).length = 6 := seg_length _ _ _ (by omega)
  have hpt : (V.rpt L u).length = L.n := seg_length _ _ _ (by omega)
  obtain ⟨hcT, hcH, hcP⟩ := hcl
  simp only [finalOut, ok12, ok9, ok7, okT, okH, okP, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨by simp [s12, s11, s10, s8, s6, s5, s4, s2]; omega, hr⟩, ?_, hxt⟩, seg_length _ _ _ (by omega)⟩, hpt⟩,
    ?_, hxh⟩, ?_, hxp⟩
  · show V.tbv L P u = mle (mT L T (V.rI L u)) (V.xt L u)
    rw [mle_mT L T _ _ (by omega) (by unfold Shape.ft at hxt; omega)]
    exact hcT
  · show V.hbv L P u = mle (hF L T ((V.rpt L u).drop L.pv)) (V.xh L u)
    rw [mle_hF L T _ _ hxh]
    exact hcH
  · show V.pbv L P u = mle (pF T (V.rpt L u)) (V.xp L u)
    rw [mle_pF T _ _ hxp]
    exact hcP

/-- **The bridge**: on a challenge vector the verifier accepts with true claims, the chain accepts
with a true final claim. -/
theorem chain_accepts (hv : L.Valid) (hu : u.length = L.N) (hacc : V.Accepts L P node u)
    (hcl : V.ClaimsHold L T P u) :
    (chain L T node g G).accepts (finalOut L T) (enc P) ((), ()) u = true := by
  obtain ⟨hI, hT, hS, hR, hH, hP⟩ := hacc
  obtain ⟨e2, e3, e4, e5, eN⟩ := lay L u hu
  have r2 := comp_run_take (stCoins L T g G) (stRv L T g G) (enc P) ((), ()) u L.c1 L.c1 rfl rfl _ _ rfl (run_rv L T g G P u)
  have r3 := comp_run_take _ (stIdx L T node g) (enc P) ((), ()) u L.c1 L.c2 r2.1 rfl _ _ r2.2 (run_idx L T node g P u hI)
  have r4 := comp_run_take _ (stTv L T g) (enc P) ((), ()) u L.c2 L.c2 r3.1 rfl _ _ r3.2 (run_tv L T g P u)
  have r5 := comp_run_take _ (stT L T node) (enc P) ((), ()) u L.c2 L.c3 r4.1 (by show L.c2 + (1 + L.ft + 0) = _; omega)
    _ _ r4.2 (run_T L T node P u hT hu)
  have r6 := comp_run_take _ (stSh (R := R) L T) (enc P) ((), ()) u L.c3 L.c3 r5.1 rfl _ _ r5.2 (run_sh L T P u hS)
  have r7 := comp_run_take _ (stGap (R := R) L T) (enc P) ((), ()) u L.c3 (L.c3 + 2) r6.1 rfl _ (s6 L P u, seg u L.c3 2)
    r6.2 rfl
  have r8 := comp_run_take _ (stLm (R := R) L T) (enc P) ((), ()) u (L.c3 + 2) (L.c3 + 2) r7.1 rfl _
    (s8 L P u, rowTS L (s8 L P u)) r7.2 rfl
  have r9 := comp_run_take _ (stRow L T node) (enc P) ((), ()) u (L.c3 + 2) L.c4 r8.1 rfl _ _ r8.2 (run_row L T node P u hR)
  have r10 := comp_run_take _ (stVal (R := R) L T) (enc P) ((), ()) u L.c4 L.c4 r9.1 rfl _ _ r9.2 (run_val L T P u)
  have r11 := comp_run_take _ (stH L T node) (enc P) ((), ()) u L.c4 L.c5 r10.1 (by show L.c4 + (1 + L.st + 0) = _; omega)
    _ _ r10.2 (run_H L T node P u hH hu)
  have r12 := comp_run_take _ (stP L T node) (enc P) ((), ()) u L.c5 L.N r11.1 (by show L.c5 + (1 + 6 + 0) = _; rfl)
    _ _ r11.2 (run_P L T node P u hP hu)
  have hrun : (chain L T node g G).run (enc P) ((), ()) u = some (s12 L P u) := by
    have := r12.2
    rw [List.take_of_length_le (by omega)] at this
    exact this
  unfold Red.accepts
  rw [hrun]
  exact final_ok L T P u hv hu hcl


/-- Follow a successful replay through the twelve reductions. Openings are
required only at the points and values actually returned by the receiver. -/
theorem chain_of_verifyIn (h2 : Char2 R) (hv : L.Valid) (hu : u.length = L.N) (out : V.Claims R)
    (hrun : V.verifyIn L P node u = some out)
    (ht : out.1.2 = mle (bits T.tW) out.1.1)
    (hh : out.2.1.2 = mle (bits T.hW) out.2.1.1)
    (hp : out.2.2.2 = mle (bits T.pW) out.2.2.1) :
    (chain L T node g G).accepts (finalOut L T) (enc P) ((), ()) u = true := by
  obtain ⟨ha, rfl⟩ := V.verifyIn_accepts L P node h2 u out hrun
  exact chain_accepts L T node g G P u hv hu ha ⟨ht, hh, hp⟩

/-- With opened segments the receiver can supply all three opening
equalities itself. The verifier's zero tests use characteristic two. -/
theorem chain_of_opened (h2 : Char2 R) (hv : L.Valid) (hrun : V.receiveOpened L T P node u = true) :
    (chain L T node g G).accepts (finalOut L T) (enc P) ((), ()) u = true := by
  cases e : V.verifyIn L P node u with
  | none => simp [V.receiveOpened, e] at hrun
  | some out =>
    simp only [V.receiveOpened, e, Bool.and_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨⟨hu, _⟩, ⟨ht, hh⟩, hp⟩ := hrun
    exact chain_of_verifyIn L T node g G P u h2 hv hu out e ht hh hp

end Bridge


/-! ## 3. The end theorem -/

section End

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- **The pointer link's verifier model is sound.** For one part and one host, if the committed tables
do not satisfy the relation `Good`, then for any prover the challenge vectors over `S` on which the verifier
accepts and the three claims it returns hold number at most `errorNumerator L / |S|` of all `|S|^N`.
Round by round: the chain `chain` of `Dsig.Piop.PointerLinkOneChain` is sound from `Good` to its final
claim (`chain_sound`), its flips sum to `errorNumerator L` (`chain_degSum`), and it accepts with a true
final claim wherever the verifier accepts with true claims (`chain_accepts`). -/
theorem pointer_link_sound (h2 : Char2 R) (L : Shape) (hL : L.Valid)
    (T : Tables) (hT : ∀ q, T.tW q < 2 ^ 64 ∧ T.hW q < 2 ^ 64) (S : List R) (hS : S.Nodup) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node (L.D + 1)) (g : R) (hg0 : g ≠ zero)
    (hg1 : g ≠ one) (P : Prover R) (hbad : ¬ Good L T) :
    ((tuples S L.N).filter (fun u => decide (V.Accepts L P node u ∧ V.ClaimsHold L T P u))).length * S.length
      ≤ errorNumerator L * S.length ^ L.N := by
  -- With fewer values than coordinates the bound is above every count.
  by_cases hK : L.K ≤ S.length
  case neg =>
    have hle := Nat.le_trans (List.length_filter_le (fun u => decide (V.Accepts L P node u ∧ V.ClaimsHold L T P u))
      (tuples S L.N)) (tuples_length_le S L.N)
    have : S.length ≤ errorNumerator L := by unfold errorNumerator; unfold Shape.K at hK; omega
    calc _ ≤ S.length ^ L.N * S.length := Nat.mul_le_mul_right _ hle
      _ ≤ S.length ^ L.N * errorNumerator L := Nat.mul_le_mul_left _ this
      _ = _ := Nat.mul_comm _ _
  let G := zero :: one :: S
  have hc := Red.count (chain_sound L T node g G (separates_of S hS L.K hK) h2 hL hT hg0 hg1 h0 h1 hnd) S hS (enc P) ((), ())
    (by simp only [hbad, decide_false])
  rw [chain_degSum, chain_N] at hc
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun u hu h => ?_))) hc
  obtain ⟨hacc, hcl⟩ := of_decide_eq_true h
  exact chain_accepts L T node g G P u hL (tuples_length S L.N u hu) hacc hcl

end End

#assert_std_axioms pointer_link_sound chain_accepts

end One

end Dsig.Piop.PointerLink
