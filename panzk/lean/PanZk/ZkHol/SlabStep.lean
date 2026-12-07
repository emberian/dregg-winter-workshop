import PanZk.ZkHol.SlabBase

/-!
# Steps of the zkHOL circuit check `stepOk`

`stepOk_dec`: every step block of a satisfied circuit makes `stepOk` of the decoded DAG true at
that step. `eqP_sound` reads an equation row through seven node lookups; the rule lemmas
`rule0_ok … rule10_ok` follow `ruleOk` tag by tag.
-/

namespace PanZk.ZkHol.Slab

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

section
variable {sh : ZkHolShape} {w : Nat → BitVec 64}

theorem decDag_ar : (decDag sh w).w.ar = decAr sh w := rfl

theorem decDag_axs :
    (decDag sh w).axs = sh.axioms.map (fun p => ((emb sh p.1).val w, (emb sh p.2).val w)) := rfl

theorem rdT_view (hP : PadN sh w) {h : HV} {t v : Nat} (ht : t ≤ 10)
    (hc : Holds (tablesOf sh) w (rdT h t v)) :
    viewAt (decAr sh w) (h.val w) = viewOf t ((fA v).val w) ((fB v).val w) ((fC v).val w) :=
  (rdT_sound hP ht hc).2.1

/-- The fields of step `k` of the decoded DAG. -/
theorem dS (k : Nat) :
    (decStep sh w k).p0 = (lo (oStx sh + 4 * k)).val w ∧
    (decStep sh w k).p1 = (hi (oStx sh + 4 * k)).val w ∧
    (decStep sh w k).aux = (lo (oStx sh + 4 * k + 1)).val w ∧
    (decStep sh w k).hyps = (lo (oStep sh + k)).val w ∧
    (decStep sh w k).concl = (hi (oStep sh + k)).val w ∧
    (decStep sh w k).o1 = (hi (oStx sh + 4 * k + 1)).val w ∧
    (decStep sh w k).o2 = (lo (oStx sh + 4 * k + 2)).val w ∧
    (decStep sh w k).o3 = (hi (oStx sh + 4 * k + 2)).val w ∧
    (decStep sh w k).o4 = (lo (oStx sh + 4 * k + 3)).val w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sConcl_succ_mod (u : Nat) : ((sConcl u).val w + 1) % 2 ^ 64 = (sConcl u).val w + 1 := by
  apply Nat.mod_eq_of_lt
  have := HV.val_f_lt w u 32 32
  show (HV.f u 32 32).val w + 1 < 2 ^ 64
  omega

/-- An equation row read by `eqP`. -/
theorem eqP_sound (hP : PadN sh w) {c : HV} {v : Nat} (hc : Holds (tablesOf sh) w (eqP c v)) :
    eqParts (decAr sh w) (c.val w) = some ((eL v).val w, (eR v).val w, (eA v).val w) := by
  simp only [eqP, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ⟨e1, e2, e3, e4, e5⟩⟩, h6⟩, e6⟩, h7⟩, e7⟩ := hc
  have v1 : viewAt (decAr sh w) (c.val w) =
      .app ((fA v).val w) ((fB v).val w) ((fC v).val w) := rdT_view hP (by decide) h1
  have v2 : viewAt (decAr sh w) ((fA v).val w) =
      .app ((fA (v + 2)).val w) ((fB (v + 2)).val w) ((fC (v + 2)).val w) :=
    rdT_view hP (by decide) h2
  have v3 : viewAt (decAr sh w) ((fA (v + 2)).val w) =
      .const ((fA (v + 4)).val w) ((fB (v + 4)).val w) := rdT_view hP (by decide) h3
  have v4 : viewAt (decAr sh w) ((fC (v + 2)).val w) =
      .tyop2 ((fA (v + 6)).val w) ((fB (v + 6)).val w) ((fC (v + 6)).val w) :=
    rdT_view hP (by decide) h4
  have v5 : viewAt (decAr sh w) ((fB (v + 4)).val w) =
      .tyop2 ((fA (v + 8)).val w) ((fB (v + 8)).val w) ((fC (v + 8)).val w) :=
    rdT_view hP (by decide) h5
  have v6 : viewAt (decAr sh w) ((fC (v + 6)).val w) = .tyop0 ((fA (v + 10)).val w) :=
    rdT_view hP (by decide) h6
  have v7 : viewAt (decAr sh w) ((fC v).val w) = .tyop0 ((fA (v + 12)).val w) :=
    rdT_view hP (by decide) h7
  simp only [Chk.Sem, HV.val_cst] at e1 e2 e3 e4 e5 e6 e7
  unfold eqParts
  simp only [v1, v2, v3, v4, v5, v6, v7, e1, e2, e3, e4, e5, e6, e7, eL, eR, eA,
    and_self, ite_true]

section Rules
variable (P : Parts sh w) {k : Nat} (hk : k < nS sh) {ax u : Nat}
include P hk

omit hk in
theorem rule0_ok (hr : (decStep sh w k).rule = 0)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 0 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨_, _, _, _, eC, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨hE, e1⟩ := hc
  have q := eqP_sound P.padN hE
  simp only [Chk.Sem] at e1
  simp only [ruleOk, decDag_ar, hr, eC, q, e1, beq_self_eq_true]

theorem rule1_ok (hr : (decStep sh w k).rule = 1)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 1 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, eP1, _, eH, eC, eO1, eO2, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hE0⟩, hE1⟩, hEc⟩, ⟨e1, e2, e3, e4, e5⟩⟩, hm1⟩, hm2⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  obtain ⟨l1, s1, h1, c1⟩ := prem_sound (Nat.le_of_lt hk) hp1
  have q0 := eqP_sound P.padN hE0
  have q1 := eqP_sound P.padN hE1
  have qc := eqP_sound P.padN hEc
  have o1 := obN_sound P.padM (by decide) hm1
  have o2 := obN_sound P.padM (by decide) hm2
  simp only [Chk.Sem] at e1 e2 e3 e4 e5
  simp only [cutVal, HV.val_cst] at o1 o2
  simp only [ruleOk, decDag_ar, hr, eP0, eP1, eH, eC, eO1, eO2, s0, s1, h0, h1, c0, c1, q0, q1,
    qc, e1, e2, e3, e4, e5, decide_eq_true l0, decide_eq_true l1, o1, o2, beq_self_eq_true,
    Bool.and_self]

theorem rule2_ok (hr : (decStep sh w k).rule = 2)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 2 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, eP1, _, eH, eC, eO1, eO2, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hE0⟩, hE1⟩, hEc⟩, hφ⟩, ⟨f1, f2, f3⟩⟩, hLv⟩, ⟨l1', l2', l3'⟩⟩,
    hRv⟩, ⟨r1, r2, r3⟩⟩, hm1⟩, hm2⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  obtain ⟨l1, s1, h1, c1⟩ := prem_sound (Nat.le_of_lt hk) hp1
  have q0 := eqP_sound P.padN hE0
  have q1 := eqP_sound P.padN hE1
  have qc := eqP_sound P.padN hEc
  have vφ : viewAt (decAr sh w) ((eA (u + 2)).val w) =
      .tyop2 ((fA (u + 44)).val w) ((fB (u + 44)).val w) ((fC (u + 44)).val w) :=
    rdT_view P.padN (by decide) hφ
  have vL : viewAt (decAr sh w) ((eL (u + 30)).val w) =
      .app ((fA (u + 46)).val w) ((fB (u + 46)).val w) ((fC (u + 46)).val w) :=
    rdT_view P.padN (by decide) hLv
  have vR : viewAt (decAr sh w) ((eR (u + 30)).val w) =
      .app ((fA (u + 48)).val w) ((fB (u + 48)).val w) ((fC (u + 48)).val w) :=
    rdT_view P.padN (by decide) hRv
  have o1 := obN_sound P.padM (by decide) hm1
  have o2 := obN_sound P.padM (by decide) hm2
  simp only [Chk.Sem, HV.val_cst] at f1 f2 f3 l1' l2' l3' r1 r2 r3
  simp only [cutVal, HV.val_cst] at o1 o2
  simp only [ruleOk, decDag_ar, hr, eP0, eP1, eH, eC, eO1, eO2, s0, s1, h0, h1, c0, c1, q0, q1,
    qc, vφ, vL, vR, f1, f2, f3, l1', l2', l3', r1, r2, r3, decide_eq_true l0, decide_eq_true l1,
    o1, o2, beq_self_eq_true, Bool.and_self]

theorem rule3_ok (hr : (decStep sh w k).rule = 3)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 3 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, _, eAux, eH, eC, eO1, eO2, eO3, eO4⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hx⟩, hE0⟩, hEc⟩, hL⟩, hR⟩, hβ⟩, ⟨q1, q2, q3, q4, q5, q6, q7⟩⟩, hm1⟩,
    hm2⟩, hm3⟩, hm4⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  have qa := eqP_sound P.padN hE0
  have qc := eqP_sound P.padN hEc
  have vx : viewAt (decAr sh w) ((lo (oStx sh + 4 * k + 1)).val w) =
      .fvar ((fA (u + 1)).val w) ((fB (u + 1)).val w) := rdT_view P.padN (by decide) hx
  have vL : viewAt (decAr sh w) ((eL (u + 17)).val w) =
      .abs ((fA (u + 31)).val w) ((fB (u + 31)).val w) ((fC (u + 31)).val w) :=
    rdT_view P.padN (by decide) hL
  have vR : viewAt (decAr sh w) ((eR (u + 17)).val w) =
      .abs ((fA (u + 33)).val w) ((fB (u + 33)).val w) ((fC (u + 33)).val w) :=
    rdT_view P.padN (by decide) hR
  have vβ : viewAt (decAr sh w) ((eA (u + 17)).val w) =
      .tyop2 ((fA (u + 35)).val w) ((fB (u + 35)).val w) ((fC (u + 35)).val w) :=
    rdT_view P.padN (by decide) hβ
  have o1 := obD_sound P.padM (by decide) hm1
  have o2 := obD_sound P.padM (by decide) hm2
  have o3 := obN_sound P.padM (by decide) hm3
  have o4 := obN_sound P.padM (by decide) hm4
  simp only [Chk.Sem, HV.val_cst] at q1 q2 q3 q4 q5 q6 q7
  simp only [cutVal, HV.val_cst] at o1 o2 o3 o4
  simp only [ruleOk, decDag_ar, hr, eP0, eAux, eH, eC, eO1, eO2, eO3, eO4, s0, h0, c0, qa, qc,
    vx, vL, vR, vβ, q1, q2, q3, q4, q5, q6, q7, decide_eq_true l0, o1, o2, o3, o4,
    beq_self_eq_true, Bool.and_self]

omit hk in
theorem rule4_ok (hr : (decStep sh w k).rule = 4)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 4 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨_, _, _, _, eC, eO1, _, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hE, hL⟩, hab⟩, q1⟩, hφ⟩, ⟨f1, f2, f3⟩⟩, hm⟩ := hc
  have qc := eqP_sound P.padN hE
  have vL : viewAt (decAr sh w) ((eL u).val w) =
      .app ((fA (u + 14)).val w) ((fB (u + 14)).val w) ((fC (u + 14)).val w) :=
    rdT_view P.padN (by decide) hL
  have vab : viewAt (decAr sh w) ((fA (u + 14)).val w) =
      .abs ((fA (u + 16)).val w) ((fB (u + 16)).val w) ((fC (u + 16)).val w) :=
    rdT_view P.padN (by decide) hab
  have vφ : viewAt (decAr sh w) ((fC (u + 16)).val w) =
      .tyop2 ((fA (u + 18)).val w) ((fB (u + 18)).val w) ((fC (u + 18)).val w) :=
    rdT_view P.padN (by decide) hφ
  have o1 := obD_sound P.padM (by decide) hm
  simp only [Chk.Sem, HV.val_cst] at q1 f1 f2 f3
  simp only [cutVal, HV.val_cst] at o1
  simp only [ruleOk, decDag_ar, hr, eC, eO1, qc, vL, vab, vφ, q1, f1, f2, f3, o1,
    beq_self_eq_true, Bool.and_self]

omit hk in
theorem rule5_ok (hr : (decStep sh w k).rule = 5)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 5 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨_, _, _, eH, eC, eO1, _, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks] at hc
  have o1 := obN_sound P.padM (by decide) hc
  simp only [cutVal, HV.val_cst] at o1
  simp only [ruleOk, hr, eH, eC, eO1, o1]

theorem rule6_ok (hr : (decStep sh w k).rule = 6)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 6 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, eP1, _, eH, eC, eO1, eO2, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hE⟩, hα⟩, ⟨q1, q2, q3⟩⟩, hm1⟩, hm2⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  obtain ⟨l1, s1, h1, c1⟩ := prem_sound (Nat.le_of_lt hk) hp1
  have q0 := eqP_sound P.padN hE
  have vα : viewAt (decAr sh w) ((eA (u + 2)).val w) = .tyop0 ((fA (u + 16)).val w) :=
    rdT_view P.padN (by decide) hα
  have o1 := obN_sound P.padM (by decide) hm1
  have o2 := obN_sound P.padM (by decide) hm2
  simp only [Chk.Sem, HV.val_cst] at q1 q2 q3
  simp only [cutVal, HV.val_cst] at o1 o2
  simp only [ruleOk, decDag_ar, hr, eP0, eP1, eH, eC, eO1, eO2, s0, s1, h0, h1, c0, c1, q0, vα,
    q1, q2, q3, decide_eq_true l0, decide_eq_true l1, o1, o2, beq_self_eq_true, Bool.and_self]

theorem rule7_ok (hr : (decStep sh w k).rule = 7)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 7 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, eP1, _, eH, eC, eO1, eO2, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hE⟩, hβ⟩, ⟨q1, q2, q3⟩⟩, hm1⟩, hm2⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  obtain ⟨l1, s1, h1, c1⟩ := prem_sound (Nat.le_of_lt hk) hp1
  have qc := eqP_sound P.padN hE
  have vβ : viewAt (decAr sh w) ((eA (u + 2)).val w) = .tyop0 ((fA (u + 16)).val w) :=
    rdT_view P.padN (by decide) hβ
  have o1 := obN_sound P.padM (by decide) hm1
  have o2 := obN_sound P.padM (by decide) hm2
  simp only [Chk.Sem, HV.val_cst] at q1 q2 q3
  simp only [cutVal, sConcl_succ_mod] at o1 o2
  simp only [ruleOk, decDag_ar, hr, eP0, eP1, eH, eC, eO1, eO2, s0, s1, h0, h1, c0, c1, qc, vβ,
    q1, q2, q3, decide_eq_true l0, decide_eq_true l1, o1, o2, beq_self_eq_true, Bool.and_self]

theorem rule8_ok (hr : (decStep sh w k).rule = 8)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 8 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, _, eAux, eH, eC, eO1, eO2, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append] at hc
  obtain ⟨⟨hp0, hm1⟩, hm2⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  have o1 := obD_sound P.padM (by decide) hm1
  have o2 := obD_sound P.padM (by decide) hm2
  simp only [cutVal, HV.val_cst] at o1 o2
  simp only [ruleOk, hr, eP0, eAux, eH, eC, eO1, eO2, s0, h0, c0, decide_eq_true l0, o1, o2,
    Bool.and_self]

theorem rule9_ok (hr : (decStep sh w k).rule = 9)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 9 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨eP0, _, eAux, eH, eC, eO1, eO2, _, _⟩ := dS (sh := sh) (w := w) k
  simp only [ruleChks, holds_append] at hc
  obtain ⟨⟨hp0, hm1⟩, hm2⟩ := hc
  obtain ⟨l0, s0, h0, c0⟩ := prem_sound (Nat.le_of_lt hk) hp0
  have o1 := obD_sound P.padM (by decide) hm1
  have o2 := obD_sound P.padM (by decide) hm2
  simp only [cutVal, HV.val_cst] at o1 o2
  simp only [ruleOk, hr, eP0, eAux, eH, eC, eO1, eO2, s0, h0, c0, decide_eq_true l0, o1, o2,
    Bool.and_self]

omit hk in
theorem rule10_ok (hr : (decStep sh w k).rule = 10)
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k 10 ax (oStx sh + 4 * k) u (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨_, _, eAux, eH, eC, eO1, _, _, _⟩ := dS (sh := sh) (w := w) k
  cases hax : sh.axioms[ax]? with
  | none =>
    simp only [ruleChks, hax] at hc
    exact False.elim (hc Chk.fail (List.mem_singleton_self _))
  | some p =>
    obtain ⟨pa, pc⟩ := p
    simp only [ruleChks, hax, holds_append, holds_cons, holds_nil, and_true] at hc
    obtain ⟨⟨q1, q2⟩, hm⟩ := hc
    have o1 := obN_sound P.padM (by decide) hm
    simp only [Chk.Sem, HV.val_cst] at q1 q2
    simp only [cutVal, HV.val_cst] at o1
    simp only [ruleOk, hr, decDag_axs, eAux, eH, eC, eO1, q1, q2, List.getElem?_map, hax,
      Option.map_some, o1, beq_self_eq_true, Bool.and_self]

end Rules

theorem ruleOk_dec (P : Parts sh w) {k : Nat} (hk : k < nS sh) {u : Nat}
    (hc : Holds (tablesOf sh) w
      (ruleChks sh k (sh.steps.getD k (0, 0)).1 (sh.steps.getD k (0, 0)).2 (oStx sh + 4 * k) u
        (lo (oStep sh + k)) (hi (oStep sh + k)))) :
    ruleOk (decDag sh w) k (decStep sh w k) = true := by
  have hr : (decStep sh w k).rule = (sh.steps.getD k (0, 0)).1 := rfl
  generalize (sh.steps.getD k (0, 0)).2 = ax at hc
  generalize (sh.steps.getD k (0, 0)).1 = r at hc hr
  match r, hc, hr with
  | 0, hc, hr => exact rule0_ok P hr hc
  | 1, hc, hr => exact rule1_ok P hk hr hc
  | 2, hc, hr => exact rule2_ok P hk hr hc
  | 3, hc, hr => exact rule3_ok P hk hr hc
  | 4, hc, hr => exact rule4_ok P hr hc
  | 5, hc, hr => exact rule5_ok P hr hc
  | 6, hc, hr => exact rule6_ok P hk hr hc
  | 7, hc, hr => exact rule7_ok P hk hr hc
  | 8, hc, hr => exact rule8_ok P hk hr hc
  | 9, hc, hr => exact rule9_ok P hk hr hc
  | 10, hc, hr => exact rule10_ok P hr hc
  | n + 11, hc, _ =>
    have e : ruleChks sh k (n + 11) ax (oStx sh + 4 * k) u (lo (oStep sh + k))
        (hi (oStep sh + k)) = [.fail] := rfl
    rw [e] at hc
    exact False.elim (hc Chk.fail (List.mem_singleton_self _))

/-- **Steps.** Every step of the DAG a satisfied circuit denotes passes `stepOk`. -/
theorem stepOk_dec (P : Parts sh w) {k : Nat} (hk : k < nS sh) :
    stepOk (decDag sh w) k (decStep sh w k) = true := by
  obtain ⟨_, _, _, eH, eC, _⟩ := dS (sh := sh) (w := w) k
  have hc := P.step k hk
  simp only [stepChks, holds_append, holds_cons, holds_nil, and_true] at hc
  obtain ⟨⟨⟨⟨hCT, hT1⟩, hA6, hR0⟩, hL⟩, hrule⟩ := hc
  obtain ⟨_, htm, hty, hrng, _⟩ := rdCT_sound P.padN hCT
  have hv1 : viewAt (decAr sh w) ((tyOf (oBlkS sh + 128 * k)).val w) =
      .tyop0 ((fA (oBlkS sh + 128 * k + 6)).val w) := rdT_view P.padN (by decide) hT1
  obtain ⟨_, hls, _, _⟩ := rdC_sound P.padN (by decide) hL
  have hls' : (viewAt (decAr sh w) ((lo (oStep sh + k)).val w)).isList = true := hls
  simp only [Chk.Sem, HV.val_cst] at hA6 hR0
  have hR := ruleOk_dec P hk hrule
  simp only [stepOk, decDag_ar, eH, eC, htm, hty, hv1, hA6, hrng, hR0, hls', hR,
    beq_self_eq_true, Bool.and_self]

end

end PanZk.ZkHol.Slab
