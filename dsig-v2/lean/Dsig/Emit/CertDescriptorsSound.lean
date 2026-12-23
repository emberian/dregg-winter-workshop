import Dsig.Emit.CertDescriptors
import Dsig.Ir.LogUpBridge
import Dsig.Kripke.ParityProgress

/-! # Soundness of the `buchi_progress` certificate descriptor

## Packed-word Büchi progress-measure liveness (`compileBuchiProgressDescriptor_sound`)
Every assignment `(pub, w)` satisfying `compileBuchiProgressDescriptor logV logE logR` certifies
that `v0` lies in `even`'s winning region of the public 2-player Büchi game `buchiGame logV logE pub`
(`BuchiLive`), composing directly with `Dsig.Kripke.ParityProgress.prog_iff_word` and
`Dsig.Kripke.ParityProgress.progressMeasure_winning` to yield bounded-response liveness
`□◇_{< 2^logR} F`, `no_odd_limsup`, and even maximum priority on every consistent cycle.

Falsifier:
* `falsifier_buchi_odd_loop_rejected_and_fair_loop_accepted`: a non-accepting self-loop at `v0` has
  no satisfying witness whatsoever, whereas a 2-state fair accepting loop has a concrete satisfying
  witness.
-/

namespace Dsig.Emit.Certs.Sound
open Dsig.Piop Dsig.Ir Dsig.Emit.Certs
open Dsig.Kripke.ParityProgress
set_option autoImplicit false

/-! ## Common field & list helpers -/

private theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x :=
  Fp61.ext (Nat.mod_eq_of_lt x.isLt)

private theorem fp1_mul (x : Fp61) : CommRingOps.mul (Fp61.ofNat 1) x = x := LawfulCommRing.one_mul x

private theorem val_le_one_of_bool {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0) : x.val ≤ 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · have : x.val = 0 := congrArg Fp61.val h0
    omega
  · have : Fp61.ofNat 1 = x := LawfulCommRing.eq_of_sub_eq_zero h1
    have : x.val = 1 := (congrArg Fp61.val this).symm
    omega

theorem one_le_T (logRows : Nat) : 1 ≤ 1 <<< logRows := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow

/-! ## Packed-word Büchi progress-measure liveness (`compileBuchiProgressDescriptor_sound`) -/

section BuchiSound

abbrev buchiD (logV logE logR : Nat) : CanonicalDescriptor :=
  compileBuchiProgressDescriptor logV logE logR

def buchiNodeTable (logV : Nat) : EmitTable :=
  { name := "node", logRows := logV
    columns := [.preprocessedIndex "v", .pubCol "acc", .pubCol "owner",
      .committed "win", .committed "rank", .committed "nxt", .committed "nxt_rank",
      .committed "even_win", .committed "even_dec",
      .committed "m_start", .committed "m_nxt", .committed "m_esrc", .committed "m_edst"] }

def buchiEdgeTable (logE : Nat) : EmitTable :=
  { name := "edge", logRows := logE
    columns := [.pubCol "src", .pubCol "dst",
      .committed "s_win", .committed "s_acc", .committed "s_owner", .committed "s_rank",
      .committed "d_win", .committed "d_rank", .committed "odd_act", .committed "odd_dec",
      .committed "m_eve"] }

def buchiStartTable : EmitTable :=
  { name := "start", logRows := 1
    columns := [.preprocessedValues "on" [1, 0], .pubCol "v0", .committed "r0"] }

def buchiRngTable (logR : Nat) : EmitTable :=
  { name := "rng", logRows := logR
    columns := [.preprocessedIndex "val",
      .committed "m_rank", .committed "m_edec", .committed "m_odec"] }

/-- The public 2-player Büchi / max-parity (`d = 3`: accepting `2`, non-accepting `1`) game
    carried on the public columns of `compileBuchiProgressDescriptor`. -/
def buchiGame (logV logE : Nat) (pub : TableAssignment) : ParityGame (Fin (1 <<< logV)) 3 where
  owner v := if (pub "node" "owner" v.val).val == 0 then .even else .odd
  prio v := if (pub "node" "acc" v.val).val == 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
  succ v :=
    (List.range (1 <<< logE)).filterMap fun e =>
      if (pub "edge" "src" e).val == v.val then
        if h : (pub "edge" "dst" e).val < 1 <<< logV then some ⟨(pub "edge" "dst" e).val, h⟩
        else none
      else none

/-- **Büchi liveness certificate**: `even` has a memoryless winning strategy `σ` and closed winning
    region `W` containing `v0` such that every consistent play from `v0` visits an accepting state
    within every window of `R` steps (`□◇_{< R} F`, hence `□◇ F`), has no odd limsup, and every
    consistent cycle through `W` has even maximum priority. -/
def BuchiLive {V : Type} (G : ParityGame V 3) (v0 : V) (R : Nat) : Prop :=
  ∃ (σ : V → V) (W : V → Prop),
    W v0 ∧
    (∀ v, W v → G.owner v = .even → σ v ∈ G.succ v) ∧
    (∀ v u, W v → Step G σ v u → W u) ∧
    (∀ π : Nat → V, π 0 = v0 → (∀ k, Step G σ (π k) (π (k + 1))) →
      (∀ N, ∃ k, N ≤ k ∧ k < N + R ∧ (G.prio (π k)).val = 2) ∧
      (∀ p, p % 2 = 1 →
        ¬ ((∀ N, ∃ k, N ≤ k ∧ (G.prio (π k)).val = p) ∧
            ∃ N, ∀ k, N ≤ k → (G.prio (π k)).val ≤ p))) ∧
    (∀ (c : List V) (hpos : 0 < c.length), W c[0] →
      (∀ (i : Nat) (hi : i < c.length),
        Step G σ c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ hpos))) →
      maxPrio G c % 2 = 0)

private theorem buchi_node_gate {logV logE logR : Nat} {pub w : TableAssignment}
    (hSat : Sat (buchiD logV logE logR) pub w) {g : EmitPolyGate}
    (hg : g ∈ (buchiD logV logE logR).polyGates) (ht : g.table = "node")
    {v : Nat} (hv : v < 1 <<< logV) :
    evalEmitExpr (evalEmitColAt (d := buchiD logV logE logR) pub w (buchiNodeTable logV) v) g.expr =
      Fp61.ofNat 0 := by
  have h := hSat.1 g hg
  unfold polyGateSat at h
  rw [ht] at h
  exact eq_of_beq (List.all_eq_true.mp h v (List.mem_range.mpr hv))

private theorem buchi_edge_gate {logV logE logR : Nat} {pub w : TableAssignment}
    (hSat : Sat (buchiD logV logE logR) pub w) {g : EmitPolyGate}
    (hg : g ∈ (buchiD logV logE logR).polyGates) (ht : g.table = "edge")
    {e : Nat} (he : e < 1 <<< logE) :
    evalEmitExpr (evalEmitColAt (d := buchiD logV logE logR) pub w (buchiEdgeTable logE) e) g.expr =
      Fp61.ofNat 0 := by
  have h := hSat.1 g hg
  unfold polyGateSat at h
  rw [ht] at h
  exact eq_of_beq (List.all_eq_true.mp h e (List.mem_range.mpr he))

private theorem occ_all_one {V : Type} (G : ParityGame V 3) (π : Nat → V) (N : Nat) :
    ∀ L, (∀ k, N ≤ k → k < N + L → (G.prio (π k)).val = 1) → occ G π 1 N L = L
  | 0, _ => rfl
  | L + 1, h => by
    show occ G π 1 N L + (if (G.prio (π (N + L))).val = 1 then 1 else 0) = L + 1
    rw [occ_all_one G π N L (fun k h1 h2 => h k h1 (by omega)),
      ite_eq_left (h (N + L) (by omega) (by omega))]

/-- **Soundness of `compileBuchiProgressDescriptor`**: every satisfying assignment `(pub, w)`
    certifies `BuchiLive (buchiGame logV logE pub) v0 (1 <<< logR)`, proved directly through
    `ParityProgress.prog_iff_word` and `ParityProgress.progressMeasure_winning`. -/
theorem compileBuchiProgressDescriptor_sound (logV logE logR : Nat)
    (hV : 1 <<< logV < p61) (hE : 1 <<< logE < p61) (hR : 2 * (1 <<< logR) < p61)
    (pub w : TableAssignment)
    (hSat : Sat (compileBuchiProgressDescriptor logV logE logR) pub w) :
    ∃ hv0 : (pub "start" "v0" 0).val < 1 <<< logV,
      BuchiLive (buchiGame logV logE pub) ⟨(pub "start" "v0" 0).val, hv0⟩ (1 <<< logR) := by
  let V := 1 <<< logV
  let E := 1 <<< logE
  let R := 1 <<< logR
  let G := buchiGame logV logE pub
  have hRpos : 1 ≤ R := one_le_T logR
  -- 1. Booleanity & product gates on `"node"`
  have hBoolWin : ∀ v < V, (w "node" "win" v).val ≤ 1 := fun v hv =>
    val_le_one_of_bool (buchi_node_gate hSat (g := mkBoolGate "bool_win" "node" "win")
      (by simp [buchiD, compileBuchiProgressDescriptor]) rfl hv)
  have hBoolAcc : ∀ v < V, (pub "node" "acc" v).val ≤ 1 := fun v hv =>
    val_le_one_of_bool (buchi_node_gate hSat (g := mkBoolGate "bool_acc" "node" "acc")
      (by simp [buchiD, compileBuchiProgressDescriptor]) rfl hv)
  have hBoolOwn : ∀ v < V, (pub "node" "owner" v).val ≤ 1 := fun v hv =>
    val_le_one_of_bool (buchi_node_gate hSat (g := mkBoolGate "bool_owner" "node" "owner")
      (by simp [buchiD, compileBuchiProgressDescriptor]) rfl hv)
  have hEvenWin : ∀ v < V, (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      w "node" "even_win" v = Fp61.ofNat 1 := by
    intro v hv hwin hown
    let gEW : EmitPolyGate := EmitPolyGate.mk "def_even_win" "node"
      (.sub (.col "even_win") (.mul [.col "win", .sub (.const 1) (.col "owner")]))
    have h0 := buchi_node_gate hSat (g := gEW)
      (by simp [gEW, buchiD, compileBuchiProgressDescriptor]) rfl hv
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "node" "even_win" v = CommRingOps.mul (w "node" "win" v)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "node" "owner" v)) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, ← ofNat_val (w "node" "win" v), hwin,
      ← ofNat_val (pub "node" "owner" v), hown]
    decide
  have hEvenDec : ∀ v < V, (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      (pub "node" "acc" v).val = 0 → w "node" "even_dec" v = Fp61.ofNat 1 := by
    intro v hv hwin hown hacc
    let gED : EmitPolyGate := EmitPolyGate.mk "def_even_dec" "node"
      (.sub (.col "even_dec") (.mul [.col "even_win", .sub (.const 1) (.col "acc")]))
    have h0 := buchi_node_gate hSat (g := gED)
      (by simp [gED, buchiD, compileBuchiProgressDescriptor]) rfl hv
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "node" "even_dec" v = CommRingOps.mul (w "node" "even_win" v)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "node" "acc" v)) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, hEvenWin v hv hwin hown,
      ← ofNat_val (pub "node" "acc" v), hacc]
    decide
  -- 2. Product & closure gates on `"edge"`
  have hOddAct : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      w "edge" "odd_act" e = Fp61.ofNat 1 := by
    intro e he hsw hso
    let gOA : EmitPolyGate := EmitPolyGate.mk "def_odd_act" "edge"
      (.sub (.col "odd_act") (.mul [.col "s_win", .col "s_owner"]))
    have h0 := buchi_edge_gate hSat (g := gOA)
      (by simp [gOA, buchiD, compileBuchiProgressDescriptor]) rfl he
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "edge" "odd_act" e = CommRingOps.mul (w "edge" "s_win" e)
      (CommRingOps.mul (w "edge" "s_owner" e) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, ← ofNat_val (w "edge" "s_win" e), hsw,
      ← ofNat_val (w "edge" "s_owner" e), hso]
    decide
  have hOddDec : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      (w "edge" "s_acc" e).val = 0 → w "edge" "odd_dec" e = Fp61.ofNat 1 := by
    intro e he hsw hso hsa
    let gOD : EmitPolyGate := EmitPolyGate.mk "def_odd_dec" "edge"
      (.sub (.col "odd_dec") (.mul [.col "odd_act", .sub (.const 1) (.col "s_acc")]))
    have h0 := buchi_edge_gate hSat (g := gOD)
      (by simp [gOD, buchiD, compileBuchiProgressDescriptor]) rfl he
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "edge" "odd_dec" e = CommRingOps.mul (w "edge" "odd_act" e)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "edge" "s_acc" e)) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, hOddAct e he hsw hso,
      ← ofNat_val (w "edge" "s_acc" e), hsa]
    decide
  have hOddClosed : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      (w "edge" "d_win" e).val = 1 := by
    intro e he hsw hso
    let gOC : EmitPolyGate := EmitPolyGate.mk "odd_closed" "edge"
      (.mul [.col "odd_act", .sub (.const 1) (.col "d_win")])
    have h0 := buchi_edge_gate hSat (g := gOC)
      (by simp [gOC, buchiD, compileBuchiProgressDescriptor]) rfl he
    change CommRingOps.mul (w "edge" "odd_act" e)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "edge" "d_win" e)) CommRingOps.one) = _ at h0
    rw [LawfulCommRing.mul_one, hOddAct e he hsw hso, fp1_mul] at h0
    exact congrArg Fp61.val (LawfulCommRing.eq_of_sub_eq_zero h0).symm
  -- 3. LogUp pulls
  have hStart : ∃ hv0 : (pub "start" "v0" 0).val < V, (w "node" "win" (pub "start" "v0" 0).val).val = 1 := by
    let pStart : EmitLogUpPull := EmitLogUpPull.mk "pull_start" "start" "node" (.col "on") "m_start"
      [.col "v0", .const 1, .col "r0"] [.col "v", .col "win", .col "rank"] []
    have hP := hSat.2.1 pStart (by simp [pStart, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiStartTable)
      (tgt := buchiNodeTable logV) rfl rfl (by decide) hP 0 (by decide) rfl
    simp only [pStart, evalEmitTuple, List.map, List.cons.injEq] at hTup
    have hJv : j = (pub "start" "v0" 0).val := by
      have h1 : Fp61.ofNat j = pub "start" "v0" 0 := hTup.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hV)] using h2
    subst hJv
    exact ⟨hj, congrArg Fp61.val hTup.2.1⟩
  have hRankLt : ∀ v < V, (w "node" "rank" v).val < R := by
    intro v hv
    let pRng : EmitLogUpPull := EmitLogUpPull.mk "pull_rank_rng" "node" "rng" (.const 1) "m_rank"
      [.col "rank"] [.col "val"] []
    have hP := hSat.2.1 pRng (by simp [pRng, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiRngTable logR) rfl rfl hV hP v hv rfl
    have hjR : j < R := hj
    have h1 : Fp61.ofNat j = w "node" "rank" v := (List.cons.inj hTup).1
    have h2 := congrArg Fp61.val h1
    have hRLt : R < p61 := by omega
    rw [show (Fp61.ofNat j).val = j from Nat.mod_eq_of_lt (Nat.lt_trans hjR hRLt)] at h2
    omega
  have hEdgeSrc : ∀ e < E,
      (pub "edge" "src" e).val < V ∧
      w "edge" "s_win" e = w "node" "win" (pub "edge" "src" e).val ∧
      w "edge" "s_acc" e = pub "node" "acc" (pub "edge" "src" e).val ∧
      w "edge" "s_owner" e = pub "node" "owner" (pub "edge" "src" e).val ∧
      w "edge" "s_rank" e = w "node" "rank" (pub "edge" "src" e).val := by
    intro e he
    let pESrc : EmitLogUpPull := EmitLogUpPull.mk "pull_edge_src" "edge" "node" (.const 1) "m_esrc"
      [.col "src", .col "s_win", .col "s_acc", .col "s_owner", .col "s_rank"]
      [.col "v", .col "win", .col "acc", .col "owner", .col "rank"] []
    have hP := hSat.2.1 pESrc (by simp [pESrc, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiEdgeTable logE)
      (tgt := buchiNodeTable logV) rfl rfl hE hP e he rfl
    simp only [pESrc, evalEmitTuple, List.map, List.cons.injEq] at hTup
    have hJv : j = (pub "edge" "src" e).val := by
      have h1 : Fp61.ofNat j = pub "edge" "src" e := hTup.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hV)] using h2
    subst hJv
    exact ⟨hj, hTup.2.1.symm, hTup.2.2.1.symm, hTup.2.2.2.1.symm, hTup.2.2.2.2.1.symm⟩
  have hEdgeDst : ∀ e < E,
      (pub "edge" "dst" e).val < V ∧
      w "edge" "d_win" e = w "node" "win" (pub "edge" "dst" e).val ∧
      w "edge" "d_rank" e = w "node" "rank" (pub "edge" "dst" e).val := by
    intro e he
    let pEDst : EmitLogUpPull := EmitLogUpPull.mk "pull_edge_dst" "edge" "node" (.const 1) "m_edst"
      [.col "dst", .col "d_win", .col "d_rank"]
      [.col "v", .col "win", .col "rank"] []
    have hP := hSat.2.1 pEDst (by simp [pEDst, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiEdgeTable logE)
      (tgt := buchiNodeTable logV) rfl rfl hE hP e he rfl
    simp only [pEDst, evalEmitTuple, List.map, List.cons.injEq] at hTup
    have hJv : j = (pub "edge" "dst" e).val := by
      have h1 : Fp61.ofNat j = pub "edge" "dst" e := hTup.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hV)] using h2
    subst hJv
    exact ⟨hj, hTup.2.1.symm, hTup.2.2.1.symm⟩
  have hEveStep : ∀ (v : Nat) (hv : v < V), (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      ∃ u : Fin V, u ∈ G.succ ⟨v, hv⟩ ∧
        (w "node" "win" u.val).val = 1 ∧
        w "node" "nxt_rank" v = w "node" "rank" u.val := by
    intro v hv hwin hown
    have hEW := hEvenWin v hv hwin hown
    let pEveEdge : EmitLogUpPull := EmitLogUpPull.mk "pull_eve_edge" "node" "edge" (.col "even_win") "m_eve"
      [.col "v", .col "nxt"] [.col "src", .col "dst"] []
    have hP1 := hSat.2.1 pEveEdge (by simp [pEveEdge, compileBuchiProgressDescriptor])
    obtain ⟨e, he, hTup1, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiEdgeTable logE) rfl rfl hV hP1 v hv hEW
    let pEveNxt : EmitLogUpPull := EmitLogUpPull.mk "pull_eve_nxt" "node" "node" (.col "even_win") "m_nxt"
      [.col "nxt", .const 1, .col "nxt_rank"] [.col "v", .col "win", .col "rank"] []
    have hP2 := hSat.2.1 pEveNxt (by simp [pEveNxt, compileBuchiProgressDescriptor])
    obtain ⟨u, hu, hTup2, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiNodeTable logV) rfl rfl hV hP2 v hv hEW
    simp only [pEveEdge, pEveNxt, evalEmitTuple, List.map, List.cons.injEq] at hTup1 hTup2
    have hSrcEq : (pub "edge" "src" e).val = v := by
      have h1 : pub "edge" "src" e = Fp61.ofNat v := hTup1.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv hV)] using h2
    have hDstEq : (pub "edge" "dst" e).val = u := by
      have h1 : pub "edge" "dst" e = Fp61.ofNat u := hTup1.2.1.trans hTup2.1.symm
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu hV)] using h2
    have hUwin : (w "node" "win" u).val = 1 := congrArg Fp61.val hTup2.2.1
    have huV : u < 1 <<< logV := hu
    refine ⟨⟨u, huV⟩, ?_, hUwin, hTup2.2.2.1.symm⟩
    refine List.mem_filterMap.mpr ⟨e, List.mem_range.mpr he, ?_⟩
    simp only [hSrcEq, beq_self_eq_true, ↓reduceIte, hDstEq, huV, ↓reduceDIte]
  -- 4. BeforeBounds: strict rank decrease on non-accepting winning vertices
  have hEveDec : ∀ v < V, (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      (pub "node" "acc" v).val = 0 →
      (w "node" "nxt_rank" v).val < (w "node" "rank" v).val := by
    intro v hv hwin hown hacc
    let bbED : EmitBeforeBound := EmitBeforeBound.mk "bb_even_dec" "node" (.col "even_dec")
      (.col "nxt_rank") (.col "rank") "rng" "val" "m_edec"
    have hBB := hSat.2.2.2 bbED (by simp [bbED, compileBuchiProgressDescriptor])
    obtain ⟨gap, hgap, hEq⟩ := beforeBoundSat_sound_row (src := buchiNodeTable logV)
      (rng := buchiRngTable logR) rfl rfl (fun _ _ => rfl) hV hBB v hv (hEvenDec v hv hwin hown hacc)
    have hgapR : gap < R := hgap
    let pEveNxt : EmitLogUpPull := EmitLogUpPull.mk "pull_eve_nxt" "node" "node" (.col "even_win") "m_nxt"
      [.col "nxt", .const 1, .col "nxt_rank"] [.col "v", .col "win", .col "rank"] []
    have hP2 := hSat.2.1 pEveNxt (by simp [pEveNxt, compileBuchiProgressDescriptor])
    obtain ⟨u, hu, hTup2, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiNodeTable logV) rfl rfl hV hP2 v hv (hEvenWin v hv hwin hown)
    simp only [pEveNxt, evalEmitTuple, List.map, List.cons.injEq] at hTup2
    have hNxtLt : (w "node" "nxt_rank" v).val < R := by
      have : w "node" "nxt_rank" v = w "node" "rank" u := hTup2.2.2.1.symm
      rw [this]; exact hRankLt u hu
    have hCurLt : (w "node" "rank" v).val < R := hRankLt v hv
    change CommRingOps.sub (CommRingOps.sub (w "node" "rank" v) (w "node" "nxt_rank" v))
      (Fp61.ofNat 1) = Fp61.ofNat gap at hEq
    rw [← ofNat_val (w "node" "rank" v), ← ofNat_val (w "node" "nxt_rank" v)] at hEq
    exact nat_lt_of_fp61_gap (Nat.le_of_lt hNxtLt) (Nat.le_of_lt hCurLt) hgapR (by omega) hEq
  have hOddEdgeDec : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      (w "edge" "s_acc" e).val = 0 →
      (w "edge" "d_rank" e).val < (w "edge" "s_rank" e).val := by
    intro e he hsw hso hsa
    let bbOD : EmitBeforeBound := EmitBeforeBound.mk "bb_odd_dec" "edge" (.col "odd_dec")
      (.col "d_rank") (.col "s_rank") "rng" "val" "m_odec"
    have hBB := hSat.2.2.2 bbOD (by simp [bbOD, compileBuchiProgressDescriptor])
    obtain ⟨gap, hgap, hEq⟩ := beforeBoundSat_sound_row (src := buchiEdgeTable logE)
      (rng := buchiRngTable logR) rfl rfl (fun _ _ => rfl) hE hBB e he (hOddDec e he hsw hso hsa)
    have hgapR : gap < R := hgap
    obtain ⟨hsLt, _, _, _, hsRank⟩ := hEdgeSrc e he
    obtain ⟨hdLt, _, hdRank⟩ := hEdgeDst e he
    have hSLt : (w "edge" "s_rank" e).val < R := by rw [hsRank]; exact hRankLt _ hsLt
    have hDLt : (w "edge" "d_rank" e).val < R := by rw [hdRank]; exact hRankLt _ hdLt
    change CommRingOps.sub (CommRingOps.sub (w "edge" "s_rank" e) (w "edge" "d_rank" e))
      (Fp61.ofNat 1) = Fp61.ofNat gap at hEq
    rw [← ofNat_val (w "edge" "s_rank" e), ← ofNat_val (w "edge" "d_rank" e)] at hEq
    exact nat_lt_of_fp61_gap (Nat.le_of_lt hDLt) (Nat.le_of_lt hSLt) hgapR (by omega) hEq
  -- 5. Restrict G to the winning region `WinV` and apply `ParityProgress.prog_iff_word` + `progressMeasure_winning`
  let WinV := { v : Fin V // (w "node" "win" v.val).val = 1 }
  have hOddSuccWin : ∀ (v : WinV), G.owner v.val = .odd → ∀ u ∈ G.succ v.val,
      (w "node" "win" u.val).val = 1 ∧
      ((G.prio v.val).val = 1 → (w "node" "rank" u.val).val < (w "node" "rank" v.val.val).val) := by
    intro v hown u hu
    obtain ⟨e, heR, heSpec⟩ := List.mem_filterMap.mp hu
    have he := List.mem_range.mp heR
    by_cases hsrc : (pub "edge" "src" e).val == v.val.val
    · simp only [hsrc, ↓reduceIte] at heSpec
      have hsrcEq : (pub "edge" "src" e).val = v.val.val := eq_of_beq hsrc
      split at heSpec
      · rename_i hdstLt
        have huEq : u.val = (pub "edge" "dst" e).val := (congrArg Fin.val (Option.some.inj heSpec)).symm
        obtain ⟨_, hsWin, hsAcc, hsOwn, hsRank⟩ := hEdgeSrc e he
        obtain ⟨_, hdWin, hdRank⟩ := hEdgeDst e he
        have hOwnNe : (pub "node" "owner" v.val.val).val ≠ 0 := by
          intro h0
          have : G.owner v.val = .even := by simp [G, buchiGame, h0]
          rw [hown] at this; cases this
        have hOwn1 : (pub "node" "owner" v.val.val).val = 1 := by
          have := hBoolOwn v.val.val v.val.isLt; omega
        have hsw1 : (w "edge" "s_win" e).val = 1 := by rw [hsWin, hsrcEq]; exact v.property
        have hso1 : (w "edge" "s_owner" e).val = 1 := by rw [hsOwn, hsrcEq]; exact hOwn1
        refine ⟨?_, ?_⟩
        · rw [huEq, ← hdWin]; exact hOddClosed e he hsw1 hso1
        · intro hPrio1
          have hAccNe : (pub "node" "acc" v.val.val).val ≠ 1 := by
            intro h1
            have : (G.prio v.val).val = 2 := by simp [G, buchiGame, h1]
            omega
          have hAcc0 : (pub "node" "acc" v.val.val).val = 0 := by
            have := hBoolAcc v.val.val v.val.isLt; omega
          have hsa0 : (w "edge" "s_acc" e).val = 0 := by rw [hsAcc, hsrcEq]; exact hAcc0
          have hDec := hOddEdgeDec e he hsw1 hso1 hsa0
          rwa [hdRank, hsRank, hsrcEq, ← huEq] at hDec
      · cases heSpec
    · simp only [hsrc, Bool.false_eq_true, ↓reduceIte] at heSpec; cases heSpec
  let Gwin : ParityGame WinV 3 := {
    owner := fun v => G.owner v.val
    prio := fun v => G.prio v.val
    succ := fun v =>
      (G.succ v.val).filterMap fun u =>
        if hu : (w "node" "win" u.val).val = 1 then some ⟨u, hu⟩ else none
  }
  let ρ : WinV → ProgressVal (3 / 2) (fun _ => R - 1) := fun v =>
    some ⟨fun _ => (w "node" "rank" v.val.val).val, fun _ _ => by
      have := hRankLt v.val.val v.val.isLt; omega⟩
  have hProgOfLt : ∀ (a b : Tuple (3 / 2) (fun _ => R - 1)) (p : Nat) (hp : p ≤ 3),
      (p = 1 → b.val 0 < a.val 0) → (p = 1 ∨ p = 2) → Prog p (some a) (some b) := by
    intro a b p hp hlt h12
    have hW : (R - 1 + 1) ^ ((3 + 1) / 2) < 2 ^ (2 * logR + 1) := by
      have hRR : R - 1 + 1 = R := by omega
      rw [hRR]
      show (1 <<< logR) ^ 2 < 2 ^ (2 * logR + 1)
      rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_mul, Nat.mul_comm logR 2, Nat.pow_succ]
      have : 0 < 2 ^ (2 * logR) := Nat.pos_of_ne_zero (Nat.ne_of_gt Nat.one_le_two_pow)
      omega
    have hPIW := (prog_iff_word (d := 3) (m := R - 1) (W := 2 * logR + 1) (n := fun _ => R - 1)
      (fun _ _ => Nat.le_refl _) hW a b p hp).2.2
    rw [hPIW]
    have hWa : word (R - 1 + 1) 3 a.val = a.val 0 := by simp [word, packR]
    have hWb : word (R - 1 + 1) 3 b.val = b.val 0 := by simp [word, packR]
    rcases h12 with rfl | rfl
    · simp only [Nat.one_mod, ↓reduceIte, hWa, hWb]
      rw [show (1 : Nat) / 2 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.div_one]
      exact hlt rfl
    · simp only [Nat.mod_self, Nat.zero_ne_one, ↓reduceIte, hWa, hWb]
      have haLt : a.val 0 < R - 1 + 1 := by have := a.bound 0 (by decide); omega
      have hbLt : b.val 0 < R - 1 + 1 := by have := b.bound 0 (by decide); omega
      have hPow1 : (R - 1 + 1) ^ (2 / 2) = R - 1 + 1 := Nat.pow_one _
      rw [hPow1, Nat.div_eq_of_lt hbLt, Nat.div_eq_of_lt haLt]
      exact Nat.le_refl 0
  have hPrio12 : ∀ v : Fin V, (G.prio v).val = 1 ∨ (G.prio v).val = 2 := by
    intro v; dsimp only [G, buchiGame]; split <;> simp
  have hValid : Valid Gwin ρ := by
    constructor
    · intro v hown
      have hOwn0 : (pub "node" "owner" v.val.val).val = 0 := by
        unfold Gwin G buchiGame at hown
        apply Decidable.byContradiction
        intro hne
        have hbf : ((pub "node" "owner" v.val.val).val == 0) = false := beq_eq_false_iff_ne.mpr hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hown
        cases hown
      obtain ⟨u, huSucc, huWin, huRank⟩ := hEveStep v.val.val v.val.isLt v.property hOwn0
      refine ⟨⟨u, huWin⟩, List.mem_filterMap.mpr ⟨u, huSucc, by simp [huWin]⟩, ?_⟩
      refine hProgOfLt _ _ (G.prio v.val).val (by have := (G.prio v.val).isLt; omega) ?_ (hPrio12 v.val)
      intro hPrio1
      have hAcc0 : (pub "node" "acc" v.val.val).val = 0 := by
        have hne : (pub "node" "acc" v.val.val).val ≠ 1 := by
          intro h1
          have : (G.prio v.val).val = 2 := by simp [G, buchiGame, h1]
          omega
        have := hBoolAcc v.val.val v.val.isLt; omega
      have hDec := hEveDec v.val.val v.val.isLt v.property hOwn0 hAcc0
      rwa [huRank] at hDec
    · intro v hown u hu
      obtain ⟨u', hu'Succ, hu'Spec⟩ := List.mem_filterMap.mp hu
      split at hu'Spec
      · rename_i hu'Win
        have huEq : u = ⟨u', hu'Win⟩ := (Option.some.inj hu'Spec).symm
        subst huEq
        obtain ⟨_, hDec⟩ := hOddSuccWin v hown u' hu'Succ
        exact hProgOfLt _ _ (G.prio v.val).val (by have := (G.prio v.val).isLt; omega)
          hDec (hPrio12 v.val)
      · cases hu'Spec
  obtain ⟨σwin, hLegalW, _, hNoOddW, hOccW, hCycW⟩ := progressMeasure_winning Gwin ρ hValid
  let σ : Fin V → Fin V := fun v =>
    if hv : (w "node" "win" v.val).val = 1 then (σwin ⟨v, hv⟩).val else v
  let W : Fin V → Prop := fun v => (w "node" "win" v.val).val = 1
  have hStepLift : ∀ (a b : Fin V) (ha : W a), Step G σ a b →
      ∃ hb : W b, Step Gwin σwin ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hSt
    cases ho : G.owner a with
    | even =>
      have hbEq : b = (σwin ⟨a, ha⟩).val := by
        have h1 := hSt.1 ho
        dsimp only [σ] at h1
        rw [dite_eq_left ha] at h1
        exact h1
      have hb : W b := by rw [hbEq]; exact (σwin ⟨a, ha⟩).property
      refine ⟨hb, ⟨fun _ => Subtype.ext hbEq,
        fun hodd => (by rw [show Gwin.owner ⟨a, ha⟩ = G.owner a from rfl, ho] at hodd; cases hodd)⟩⟩
    | odd =>
      have huSucc : b ∈ G.succ a := hSt.2 ho
      have hb : W b := (hOddSuccWin ⟨a, ha⟩ ho b huSucc).1
      refine ⟨hb, ⟨fun hev => (by rw [show Gwin.owner ⟨a, ha⟩ = G.owner a from rfl, ho] at hev; cases hev),
        fun _ => List.mem_filterMap.mpr ⟨b, huSucc, by rw [dite_eq_left hb]⟩⟩⟩
  obtain ⟨hv0, hv0Win⟩ := hStart
  refine ⟨hv0, σ, W, hv0Win, ?_, ?_, ?_, ?_⟩
  · intro v hv hown
    have hLeg := hLegalW ⟨v, hv⟩ hown (fun hn => by cases hn)
    obtain ⟨u, huSucc, huSpec⟩ := List.mem_filterMap.mp hLeg
    split at huSpec
    · have hEqU : (σwin ⟨v, hv⟩).val = u := congrArg Subtype.val (Option.some.inj huSpec).symm
      dsimp only [σ]
      rw [dite_eq_left hv, hEqU]
      exact huSucc
    · cases huSpec
  · intro v u hv hSt
    exact (hStepLift v u hv hSt).1
  · intro π hπ0 hSteps
    have hWinPlay : ∀ k, W (π k) := by
      intro k
      induction k with
      | zero => rw [hπ0]; exact hv0Win
      | succ k ih => exact (hStepLift (π k) (π (k + 1)) ih (hSteps k)).1
    let πw : Nat → WinV := fun k => ⟨π k, hWinPlay k⟩
    have hStepsW : ∀ k, Step Gwin σwin (πw k) (πw (k + 1)) := fun k =>
      (hStepLift (π k) (π (k + 1)) (hWinPlay k) (hSteps k)).2
    refine ⟨?_, ?_⟩
    · intro N
      match hf : (List.range R).find? (fun d => decide ((G.prio (π (N + d))).val = 2)) with
      | some d =>
        have hd : d < R := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hp2 : (G.prio (π (N + d))).val = 2 :=
          of_decide_eq_true (List.find?_some (p := fun d => decide ((G.prio (π (N + d))).val = 2)) hf)
        exact ⟨N + d, by omega, by omega, hp2⟩
      | none =>
        exfalso
        have hAll1 : ∀ k, N ≤ k → k < N + R → (Gwin.prio (πw k)).val = 1 := by
          intro k h1 h2
          rcases hPrio12 (π k) with hp1 | hp2
          · exact hp1
          · have hNone := List.find?_eq_none.mp hf (k - N) (List.mem_range.mpr (by omega))
            have hNk : N + (k - N) = k := by omega
            rw [hNk] at hNone
            exact absurd (decide_eq_true hp2) hNone
        have hLt := (hOccW πw 1 (by decide) N R (fun hn => by cases hn)
          (fun k _ _ => hStepsW k) (fun k h1 h2 => by rw [hAll1 k h1 h2]; exact Nat.le_refl 1)).2
        have hOccEq : occ Gwin πw 1 N R = R := occ_all_one Gwin πw N R hAll1
        have hRad : radixProd (rad (fun _ => R - 1)) (1 / 2) (3 / 2 - 1 / 2) = R := by
          simp [radixProd, rad]; omega
        omega
    · exact fun p hp => hNoOddW πw (fun hn => by cases hn) hStepsW p hp
  · intro c hpos hc0 hCyc
    have hAllW : ∀ i (hi : i < c.length), W c[i] := by
      intro i
      induction i with
      | zero => intro _; exact hc0
      | succ i ih =>
        intro hi
        have hSt := hCyc i (by omega)
        have hMod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hi
        have hEq : c[(i + 1) % c.length]'(Nat.mod_lt _ hpos) = c[i + 1] := by simp [hMod]
        rw [hEq] at hSt
        exact (hStepLift c[i] c[i + 1] (ih (by omega)) hSt).1
    let cw : List WinV := (List.range c.length).map fun i =>
      if hi : i < c.length then ⟨c[i], hAllW i hi⟩ else ⟨c[0], hc0⟩
    have hCwLen : cw.length = c.length := by simp [cw]
    have hCwGet : ∀ (i : Nat) (hi : i < c.length), cw[i]'(by omega) = ⟨c[i], hAllW i hi⟩ := by
      intro i hi; simp [cw, hi]
    have hMax : maxPrio Gwin cw = maxPrio G c := by
      have hMap : cw.map Subtype.val = c := by
        apply List.ext_getElem (by simp [cw])
        intro i h1 h2
        simp [cw, h2]
      have go : ∀ l : List WinV, maxPrio Gwin l = maxPrio G (l.map Subtype.val) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          show max (Gwin.prio x).val (maxPrio Gwin xs) = max (G.prio x.val).val (maxPrio G (xs.map Subtype.val))
          rw [ih]
      rw [go cw, hMap]
    rw [← hMax]
    refine (hCycW cw (by omega) (fun hn => by cases hn) ?_).2
    intro i hi
    have hi' : i < c.length := by omega
    have hNextLt : (i + 1) % cw.length < c.length := by rw [hCwLen]; exact Nat.mod_lt _ hpos
    rw [hCwGet i hi', hCwGet ((i + 1) % cw.length) hNextLt]
    have hSt := hCyc i hi'
    have hIdxEq : (i + 1) % cw.length = (i + 1) % c.length := by rw [hCwLen]
    have hSub : c[(i + 1) % cw.length]'hNextLt = c[(i + 1) % c.length]'(Nat.mod_lt _ hpos) := by
      simp [hIdxEq]
    rw [← hSub] at hSt
    exact (hStepLift _ _ (hAllW i hi') hSt).2

theorem buchiProgress_sound (pub w : TableAssignment) (h : Sat buchiProgressDescriptor pub w) :
    ∃ hv0 : (pub "start" "v0" 0).val < 16,
      BuchiLive (buchiGame 4 5 pub) ⟨(pub "start" "v0" 0).val, hv0⟩ 64 :=
  compileBuchiProgressDescriptor_sound 4 5 6 (by decide) (by decide) (by decide) pub w h

/-! ### Falsifier for Büchi progress: odd self-loop rejected, fair accepting loop accepted -/

/-- Public 2-vertex graph where `v0 = 0` is non-accepting (`acc = 0`) and every edge is `(0, 0)`. -/
def oddLoopPub : TableAssignment := fun tbl col r =>
  if tbl == "start" && col == "v0" && r == 0 then Fp61.ofNat 0
  else Fp61.ofNat 0

/-- Public 2-vertex fair loop: `v0 = 0` (`acc = 0`, `even`), `1` (`acc = 1`, `even`),
    edges `(0, 1)` and `(1, 0)`. -/
def fairLoopPub : TableAssignment := fun tbl col r =>
  if tbl == "node" && col == "acc" && r == 1 then Fp61.ofNat 1
  else if tbl == "edge" && col == "src" && r == 1 then Fp61.ofNat 1
  else if tbl == "edge" && col == "dst" && r == 0 then Fp61.ofNat 1
  else Fp61.ofNat 0

/-- Honest witness for `fairLoopPub`: `win = [1, 1]`, `rank = [1, 0]`, `nxt = [1, 0]`, `nxt_rank = [0, 1]`. -/
def fairLoopWit : TableAssignment := fun tbl col r =>
  if tbl == "node" then
    if col == "win" then Fp61.ofNat 1
    else if col == "rank" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "nxt" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "nxt_rank" then Fp61.ofNat (if r == 0 then 0 else 1)
    else if col == "even_win" then Fp61.ofNat 1
    else if col == "even_dec" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "m_start" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "m_nxt" then Fp61.ofNat 1
    else if col == "m_esrc" then Fp61.ofNat 1
    else if col == "m_edst" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "edge" then
    if col == "s_win" then Fp61.ofNat 1
    else if col == "s_acc" then Fp61.ofNat (if r == 1 then 1 else 0)
    else if col == "s_rank" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "d_win" then Fp61.ofNat 1
    else if col == "d_rank" then Fp61.ofNat (if r == 0 then 0 else 1)
    else if col == "m_eve" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "start" then
    if col == "r0" && r == 0 then Fp61.ofNat 1 else Fp61.ofNat 0
  else if tbl == "rng" then
    if col == "m_rank" && (r == 0 || r == 1) then Fp61.ofNat 1
    else if col == "m_edec" && r == 0 then Fp61.ofNat 1
    else Fp61.ofNat 0
  else Fp61.ofNat 0

/-- **Büchi liveness falsifier**:
    (1) On `oddLoopPub` (non-accepting self-loop at `v0`), NO witness satisfies
        `compileBuchiProgressDescriptor 1 1 2`;
    (2) On `fairLoopPub` (`0 -> 1 -> 0` with `1` accepting), `fairLoopWit` satisfies
        `compileBuchiProgressDescriptor 1 1 2`. -/
theorem falsifier_buchi_odd_loop_rejected_and_fair_loop_accepted :
    (∀ w, ¬ Sat (compileBuchiProgressDescriptor 1 1 2) oddLoopPub w) ∧
    Sat (compileBuchiProgressDescriptor 1 1 2) fairLoopPub fairLoopWit := by
  refine ⟨fun w hSat => ?_, by decide⟩
  obtain ⟨hv0, σ, W, hWv0, hLegal, _, hPlay, _⟩ :=
    compileBuchiProgressDescriptor_sound 1 1 2 (by decide) (by decide) (by decide) oddLoopPub w hSat
  let v0 : Fin 2 := ⟨0, by decide⟩
  have hv0Eq : (⟨(oddLoopPub "start" "v0" 0).val, hv0⟩ : Fin 2) = v0 := rfl
  rw [hv0Eq] at hWv0 hPlay
  have hOwn0 : (buchiGame 1 1 oddLoopPub).owner v0 = .even := rfl
  have hSucc0 : (buchiGame 1 1 oddLoopPub).succ v0 = [v0, v0] := by decide
  have hσ0 : σ v0 = v0 := by
    have hMem := hLegal v0 hWv0 hOwn0
    rw [hSucc0] at hMem
    simp at hMem
    exact hMem
  have hStep0 : Step (buchiGame 1 1 oddLoopPub) σ v0 v0 :=
    ⟨fun _ => hσ0.symm, fun h => by rw [hOwn0] at h; cases h⟩
  obtain ⟨k, _, _, hAcc⟩ := (hPlay (fun _ => v0) rfl (fun _ => hStep0)).1 0
  have hPrio : ((buchiGame 1 1 oddLoopPub).prio v0).val = 1 := rfl
  omega

end BuchiSound

end Dsig.Emit.Certs.Sound
