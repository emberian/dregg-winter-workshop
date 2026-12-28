-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContractGates
import PanZk.ZkLean.HolographicRatchet
import PanZk.ZkLean.ParetoBountyAccount

/-!
# What the entry of a contract's book checks

* `kernel_run`: a run that begins in the kernel's root region is a run of the kernel's book (`zkLeanSemBook`), whose soundness is known;
* `derivedM_bwp`: so the lane that calls it has Lean's `Ratchets` of the two circuits in its goal, or a hash event;
* `Took`: what the region `25` establishes of the words that its lane carries, block by block of the heap; `entry_took` that it does.

What a move means, in terms of `ParetoBountyAccount.Contract`, is in `PanZk.Zkvm.SolanaSquaredContractSound`.
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean (Expr Level)
open PanZk.ZkLean.SemVmBook (Block64 Hash256 Sponge64 exprHash exprSummaryWord hashPair domExprNode domLvlNode domZoleanPre domZoleanGoal zkLeanSemBook lvlHash lvlListHash)
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks ScopedSemSponge lvlHashBlocks lvlListHashBlocks HashEvent readHash4 goalHashHi)
open PanZk.ZkLean.EntryBoundary (coreBook coreRegions core_callees core_entry bookSem_of_core evalSrc_calls)
open PanZk.ZkLean.HolographicEnv (statementBlocks holographicGoalHash)
open PanZk.ZkLean.HolographicRatchet (envRoot envDepth improvement_scoped improvementSettled entries)
open PanZk.ZkLean.KernelPrelude (k bitsE indexE)
open PanZk.ZkLean.RatchetFloorEnv (numE wireE gateE gatesE circuitE stepE goalE namedE names)
open PanZk.ZkLean.VaultFloor (bitsOf add_eq mul_eq)
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc gatesSat)
open PanZk.ZkLean.ParetoRatchetFloor (gateRows perRow cost Ratchets)

set_option autoImplicit false

/-! ## The kernel inside the book -/

theorem region_id {α : SemTy} (id : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α)) : (SemM.regionC id name cost ncarry prog).regionId = id := by
  rw [(semRegionC_no_slots id name cost ncarry prog).1]

theorem own_ids : ([entrySrc, bitsSrc, indexSrc, measureSrc, evalSrc_, finderSrc].map fun s => s.regionId) = [25, 26, 27, 28, 29, 30] := by
  simp only [List.map_cons, List.map_nil]
  unfold entrySrc bitsSrc indexSrc measureSrc evalSrc_ finderSrc
  simp only [region_id]
  rfl

/-- **A run of the contract's book that begins in the kernel's root region is a run of the kernel's.** -/
theorem kernel_run {mem : Heap} {sponge : SpongeRel} {r : SRec} (h : BookSem contractBook mem sponge r) : r.region ∈ coreRegions → BookSem coreBook mem sponge r := by
  induction h with
  | mk r calls hruns _ ih =>
    intro hr
    obtain ⟨src, hsrc, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ := hruns
    have hcore : src ∈ coreBook.srcs := by
      rcases List.mem_append.1 (show src ∈ zkLeanSemBook.srcs ++ [entrySrc, bitsSrc, indexSrc, measureSrc, evalSrc_, finderSrc] from hsrc) with hsrc | hsrc
      · have hx := List.all_eq_true.mp core_entry src hsrc
        rw [hreg] at hx
        exact List.mem_filter.mpr ⟨hsrc, by simpa [hr] using hx⟩
      · have m : src.regionId ∈ [25, 26, 27, 28, 29, 30] := own_ids ▸ List.mem_map_of_mem hsrc
        have no : ∀ i ∈ [25, 26, 27, 28, 29, 30], BitVec.ofNat 64 i ∉ coreRegions := by decide
        exact absurd (hreg ▸ hr) (no _ m)
    have hin := evalSrc_calls (List.all_eq_true.mp core_callees src hcore) r.arg0 r.arg1 r.fuelIn r.carry rs hcl
    rw [hcalls] at hin
    exact PanZk.Zkvm.ExecLookup.Derives.mk r calls ⟨src, hcore, hreg, hcl, rs, hret, hfo, hst, hcalls, hrep⟩ fun c hc => ih c hc (hin c hc)

theorem kernel_run' {mem : Heap} {sponge : SpongeRel} {r : SRec} (h : BookSem contractBook mem sponge r) (z : r.region = 0#64) : BookSem zkLeanSemBook mem sponge r :=
  bookSem_of_core (kernel_run h (by rw [z]; decide))

theorem HashEvent.mono {H : Sponge64} {Q Q' : Block64 → Prop} (h : ∀ x, Q x → Q' x) : HashEvent H Q → HashEvent H Q'
  | .inl ⟨a, b, p, q, r⟩ => .inl ⟨a, b, h _ p, h _ q, r⟩
  | .inr ⟨a, p, r⟩ => .inr ⟨a, h _ p, r⟩

theorem scoped_mono {H : Sponge64} {blocks : List Block64} {Q : Block64 → Prop} (h : ∀ x ∈ blocks, Q x) : IsComp (comp H) (asked Q) (ScopedSemSponge H (· ∈ blocks)) :=
  fun a b r s => let ⟨e, q⟩ := isComp_scoped H (· ∈ blocks) a b r s; ⟨e, h _ q⟩

/-! ## The constants that the entry checks -/

section Rules
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem plain_nm {c : Nat} {none_ : Dg} (hn : none_ = dg (lvlListHash H [])) (q₀ : Q (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64))
    (q : Q (blk ⟨domExprNode, 3#64, BitVec.ofNat 64 c, 0#64⟩ none_)) : Nm H Q (comp H ⟨domExprNode, 3#64, BitVec.ofNat 64 c, 0#64⟩ none_) (.const c []) := by
  subst hn
  constructor
  · rfl
  · intro x hx
    simp only [exprHashBlocks, lvlListHashBlocks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact q
    · exact q₀

theorem plainM_bwp (hs : IsComp (comp H) (asked Q) sponge) {expr three zero : W .u64} {none_ : DW} (he : V expr.id = domExprNode) (ht : V three.id = 3#64) (hz : V zero.id = 0#64)
    (hn : none_.v V = dg (lvlListHash H [])) (q₀ : Q (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)) : ∀ (l : List K) {n : Nat} {es : ESt}, expr.id < n → three.id < n → zero.id < n → none_.Lt n →
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (plainM expr three zero none_ l) (fun _ n' _ => n ≤ n' ∧
      ∀ c ∈ l, Nm H Q (recAt mem (BitVec.ofNat 64 (dict + 2 * c.at))) c.constE)
  | [], n, es, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | c :: l, n, es, h1, h2, h3, h4 => by
    unfold plainM
    bstep i e1
    bfrag hashD_bwp hs (by dlt) (by dlt) with x e2
    bfrag constV_bwp c with y e4
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, e5⟩
    have e5 := e5 rfl
    refine (plainM_bwp hs he ht hz hn q₀ l (by omega) (by omega) (by omega) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, rest⟩
    refine ⟨by omega, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · have e2 := e2
      simp only [dwv, he, ht, hz, e1] at e2
      rw [← e4, e5, e2.1]
      exact plain_nm hn q₀ e2.2
    · exact rest c' hc'

theorem plain_all (c : K) (h : c ≠ .eqBits) : c ∈ plain ∧ c.term = c.constE := by cases c <;> first | exact absurd rfl h | exact ⟨by decide, rfl⟩

set_option maxHeartbeats 1000000 in
theorem dictM_bwp (hs : IsComp (comp H) (asked Q) sponge) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es dictM (fun _ n' _ => n ≤ n' ∧ Dict H Q mem) := by
  unfold dictM
  bstep zero h0
  bstep one h1
  bstep three h3
  bstep five h5
  bstep six h6
  bstep lvl hl
  bstep expr he
  bfrag hashD_bwp hs (by dlt) (by dlt) with none_ hn
  simp only [dwv, h0, h5, hl] at hn
  have q₀ : Q (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64) := hn.2
  have hn' : none_.v V = dg (lvlListHash H []) := hn.1
  refine SemBWP.step (plainM_bwp hs he h3 h0 hn' q₀ plain (by wlt) (by wlt) (by wlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hp⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with l0 e0
  lts
  bfrag hashD_bwp hs (by dlt) (by dlt) with l1 e1
  bfrag hashD_bwp hs (by dlt) (by dlt) with p ep
  lts
  bfrag hashD_bwp hs (by dlt) (by dlt) with us eu
  lts
  bstep eq h7
  bfrag hashD_bwp hs (by dlt) (by dlt) with e ee
  bstep bits h8
  bfrag hashD_bwp hs (by dlt) (by dlt) with b eb
  bfrag appM_bwp hs (by dlt) (by dlt) with x ex
  bfrag constV_bwp .eqBits with y ey
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, exy⟩
  have exy := exy rfl
  simp only [dwv, h0, h1, h3, h6, hl, he, h7, h8] at e0 e1 eu ee eb
  have b0 : l0.v V = dg (lvlHash H .zero) := e0.1
  have b1 : l1.v V = dg (lvlHash H (.succ .zero)) := by
    rw [e1.1, show V l0.a.id = (l0.v V).a from rfl, show V l0.b.id = (l0.v V).b from rfl, show V l0.c.id = (l0.v V).c from rfl, show V l0.d.id = (l0.v V).d from rfl, b0]; rfl
  have b2 : p.v V = dg (hashPair H (lvlHash H (.succ .zero)) (lvlListHash H [])) := by rw [ep.1, b1, hn']; rfl
  have b3 : us.v V = dg (lvlListHash H [.succ .zero]) := by
    rw [eu.1, show V p.a.id = (p.v V).a from rfl, show V p.b.id = (p.v V).b from rfl, show V p.c.id = (p.v V).c from rfl, show V p.d.id = (p.v V).d from rfl, b2]; rfl
  have nEq : Nm H Q (e.v V) (.const 1 [.succ .zero]) := by
    refine ⟨by rw [ee.1, b3]; rfl, fun x hx => ?_⟩
    simp only [exprHashBlocks, lvlListHashBlocks, lvlHashBlocks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | (rfl | rfl) | rfl
    · have q := ee.2; rw [b3] at q; exact q
    · have q := eu.2
      rw [show V p.a.id = (p.v V).a from rfl, show V p.b.id = (p.v V).b from rfl, show V p.c.id = (p.v V).c from rfl, show V p.d.id = (p.v V).d from rfl, b2] at q; exact q
    · have q := ep.2; rw [b1, hn'] at q; exact q
    · have q := e1.2
      rw [show V l0.a.id = (l0.v V).a from rfl, show V l0.b.id = (l0.v V).b from rfl, show V l0.c.id = (l0.v V).c from rfl, show V l0.d.id = (l0.v V).d from rfl, b0] at q; exact q
    · exact e0.2
    · exact q₀
  have nBits : Nm H Q (b.v V) (.const 19 []) := by rw [eb.1]; exact plain_nm hn' q₀ eb.2
  refine ⟨by omega, fun c => ?_⟩
  by_cases h : c = .eqBits
  · subst h
    rw [← ey, exy]
    exact ex _ _ rfl rfl nEq nBits
  · obtain ⟨m, t⟩ := plain_all c h
    rw [t]; exact hp c m

/-! ## Circuits and what they cost -/

theorem circuitM_bwp (hs : IsComp (comp H) (asked Q) sponge) {rows : W .u64} {gs : DW} (hr : rows.id < n) (hg : gs.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (circuitM rows gs) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → Dict H Q mem → ∀ l : Gates, Nm H Q (gs.v V) (gatesE l) → Nm H Q (o.v V) (circuitE (.mk (V rows.id).toNat l)))) := by
  unfold circuitM
  bfrag constK_bwp (H := H) (Q := Q) .circuit with c e1
  bfrag numM_bwp hs (by wlt) with m e2
  bfrag appM_bwp hs (by dlt) (by dlt) with x e3
  refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e4⟩
  exact ⟨by omega, ho, fun t d l hl => e4 t _ _ (by show (true && Flat (numE _)) = true; rw [flat_num]; rfl) (flat_gates l) (e3 t _ _ (K.flat .circuit) (flat_num _) (e1 t d) (e2 t d)) hl⟩

theorem cost_mk (rows : Nat) (l : Gates) : cost (.mk rows l) = perRow gateRows l * rows := mul_eq _ _

theorem costM_bwp {p rows : W .u64} {gs : DW} (hp : p.id < n) (hr : rows.id < n) (hg : gs.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (costM p rows gs) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → Dict H Q mem → ∃ l : Gates, Nm H Q (gs.v V) (gatesE l) ∧ (V o.id).toNat = cost (.mk (V rows.id).toNat l))) := by
  obtain ⟨_, _, _, _⟩ := hg
  unfold costM
  bstep zero e1
  bstep k e2
  refine SemBWP.step (call_bwp measureId (by decide) e2 (by wlt) (by wlt) (by wlt) (by wall)) ?_
  intro r _ _ _ ⟨_, _, e3⟩
  refine SemBWP.step (mulW_bwp (by wlt) (by wlt)) ?_
  intro m _ _ _ ⟨_, ⟨_, _⟩, e4⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, e5⟩
  refine .pure fun _ _ _ => ⟨by omega, by wlt, fun t d => ?_⟩
  obtain ⟨l, hl, e⟩ := e3 t d (by show (V zero.id).toNat < lim; rw [e1]; decide)
  rw [ite_eq_left ((e5 t).trans e1)] at e4
  refine ⟨l, hl, ?_⟩
  have e : (V r.id).toNat = (V zero.id).toNat + perRow gateRows l := e
  rw [cost_mk, e4, e, e1]; show (0 + _) * _ = _; rw [Nat.zero_add]

/-! ## The derivation -/

/-- The words of the terms that name the statement are those of `Ratchets`. -/
structure EnvIs (H : Sponge64) (Q : Block64 → Prop) (er : Dg) (e4 e5 depth : Word) : Prop where
  root : er = dg (envRoot H).lo
  w4 : e4 = (envRoot H).w4
  w5 : e5 = (envRoot H).w5
  depth : depth = w64 envDepth
  asked : ∀ x ∈ PanZk.ZkLean.SemVmBookSound.envStatementBlocks H .empty envDepth entries (BitVec.ofNat 64 entries.length), Q x

theorem dg_inj {a b : Hash256} (h : dg a = dg b) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [dg, Dg.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

set_option maxHeartbeats 1000000 in
theorem derivedM_bwp {blocks : List Block64} (hQ : ∀ x ∈ blocks, Q x) {hdr e4 e5 depth : W .u64} {er goal : DW} (h1 : hdr.id < n) (h2 : er.Lt n) (h3 : e4.id < n) (h4 : e5.id < n)
    (h5 : depth.id < n) (h6 : goal.Lt n) :
    SemBWP mem (ScopedSemSponge H (· ∈ blocks)) (Known H Q (ScopedSemSponge H (· ∈ blocks)) mem) V g gVal n es (derivedM hdr er e4 e5 depth goal) (fun _ n' _ => n ≤ n' ∧ True ∧
      (gVal = true → ∀ (s : PanZk.ZkLean.ParetoRatchetFloor.Step) (f : List Bool), Nm H Q (goal.v V) (namedE s f) → EnvIs H Q (er.v V) (V e4.id) (V e5.id) (V depth.id) →
        HashEvent H Q ∨ Ratchets s)) := by
  have hs := scoped_mono (H := H) hQ
  unfold derivedM
  lts
  bstep zero z0
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
  intro r _ _ _ ⟨_, _, c, _⟩
  bfrag readD_bwp (by wlt) with root i1
  bstep d1 i2
  bstep d2 i3
  bfrag hashD_bwp hs (by dlt) (by dlt) with hi j1
  lts
  bstep d3 i4
  bfrag hashD_bwp hs (by dlt) (by dlt) with p j2
  bfrag hashD_bwp hs (by dlt) (by dlt) with bp j3
  bfrag hashD_bwp hs (by dlt) (by dlt) with bph j4
  bfrag hashD_bwp hs (by dlt) (by dlt) with bg j5
  bfrag hashD_bwp hs (by dlt) (by dlt) with top j6
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, e⟩
  refine ⟨by omega, trivial, fun t s f hg he => ?_⟩
  obtain ⟨j1, q1⟩ := j1 t
  obtain ⟨j2, q2⟩ := j2 t
  obtain ⟨j3, q3⟩ := j3 t
  obtain ⟨j4, q4⟩ := j4 t
  obtain ⟨j5, q5⟩ := j5 t
  obtain ⟨j6, q6⟩ := j6 t
  have e := e t
  rw [i1 t] at e
  have run := kernel_run' (c t).1 z0
  have wa : ∀ x : DW, V x.a.id = (x.v V).a := fun _ => rfl
  have wb : ∀ x : DW, V x.b.id = (x.v V).b := fun _ => rfl
  have wc : ∀ x : DW, V x.c.id = (x.v V).c := fun _ => rfl
  have wd : ∀ x : DW, V x.d.id = (x.v V).d := fun _ => rfl
  simp only [dwv, z0, i2, i3, i4, he.w4, he.w5, he.depth, wa, wb, wc, wd, he.root, hg.eq] at j1 q1 j2 q2 j3 q3 j4 q4 j5 q5
  rw [j2] at j3 q3
  rw [j3] at j4 q4
  rw [j1] at j5 q5
  rw [j4, j5] at j6 q6
  have settled : readHash4 mem (V r.id) = improvementSettled H s f 0#64 := dg_inj (by
    show recAt mem (V r.id) = _
    rw [e, j6]; rfl)
  refine (improvement_scoped run z0 rfl s f (by dsimp only; rw [z0]; exact settled)).imp_left (HashEvent.mono fun x hx => ?_)
  dsimp only at hx
  rw [z0] at hx
  rcases hx with hx | hx
  · exact hQ x hx
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact he.asked x hx
      · exact hg.asked x hx
    · simp only [PanZk.ZkLean.SemVmBookSound.zlSettledBlocks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact q2
      · exact q3
      · exact q4
      · exact q5
      · exact q6

theorem goalM_bwp (hs : IsComp (comp H) (asked Q) sponge) {circuit c' other : DW} (h1 : circuit.Lt n) (h2 : c'.Lt n) (h3 : other.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (goalM circuit c' other) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → Dict H Q mem → ∀ a b : CircuitDesc, Nm H Q (circuit.v V) (circuitE a) → Nm H Q (c'.v V) (circuitE b) → Nm H Q (o.v V) (namedE (.mk a b) (bitsAt 256 (other.v V))))) := by
  unfold goalM
  bstep zero z0
  bfrag constK_bwp (H := H) (Q := Q) .step with kStep e1
  bfrag appM_bwp hs (by dlt) (by dlt) with s1 e2
  bfrag appM_bwp hs (by dlt) (by dlt) with step e3
  bstep m e4
  bstep k e5
  have ⟨_, _, _, _⟩ := h3
  refine SemBWP.step (call_bwp finderId (by decide) e5 (by wlt) (by wlt) (by wlt) (by wall)) ?_
  intro r _ _ _ ⟨_, _, e6⟩
  bfrag readD_bwp (by wlt) with f e7
  bfrag constK_bwp (H := H) (Q := Q) .eqBits with kEq e8
  bfrag appM_bwp hs (by dlt) (by dlt) with e₁ e9
  bfrag appM_bwp hs (by dlt) (by dlt) with same e10
  bfrag constK_bwp (H := H) (Q := Q) .ratchets with kR e11
  bfrag appM_bwp hs (by dlt) (by dlt) with ratchets e12
  bfrag constK_bwp (H := H) (Q := Q) .and with kAnd e13
  bfrag appM_bwp hs (by dlt) (by dlt) with a1 e14
  refine (appM_bwp hs (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e15⟩
  refine ⟨by omega, ho, fun t d a b ha hb => ?_⟩
  have fa := flat_circuit a
  have fb := flat_circuit b
  have x1 := e2 t _ _ (K.flat .step) fa (e1 t d) ha
  have f1 : Flat (.app K.step.term (circuitE a)) = true := by show (true && _) = true; rw [fa]; rfl
  have x2 := e3 t _ _ f1 fb x1 hb
  have f2 : Flat (.app (.app K.step.term (circuitE a)) (circuitE b)) = true := by show (_ && _) = true; rw [f1, fb]; rfl
  have hf : Nm H Q (f.v V) (names.address (bitsAt 256 (other.v V))) := by
    rw [e7 t]
    have := e6 t d
    rwa [e4] at this
  have ff := flat_address (bitsAt 256 (other.v V))
  have x3 := e9 t _ _ (K.flat .eqBits) ff (e8 t d) hf
  have f3 : Flat (.app K.eqBits.term (names.address (bitsAt 256 (other.v V)))) = true := by show (true && _) = true; rw [ff]; rfl
  have x4 := e10 t _ _ f3 ff x3 hf
  have x5 := e12 t _ _ (K.flat .ratchets) f2 (e11 t d) x2
  have f5 : Flat (.app K.ratchets.term (.app (.app K.step.term (circuitE a)) (circuitE b))) = true := by show (true && _) = true; rw [f2]; rfl
  have x6 := e14 t _ _ (K.flat .and) f5 (e13 t d) x5
  have f6 : Flat (.app K.and.term (.app K.ratchets.term (.app (.app K.step.term (circuitE a)) (circuitE b)))) = true := by show (true && _) = true; rw [f5]; rfl
  have f7 : Flat (.app (.app K.eqBits.term (names.address (bitsAt 256 (other.v V)))) (names.address (bitsAt 256 (other.v V)))) = true := by show (_ && _) = true; rw [f3, ff]; rfl
  exact e15 t _ _ f6 f7 x6 x4

theorem prizeM_bwp {reward saved bounty : W .u64} (h1 : reward.id < n) (h2 : saved.id < n) (h3 : bounty.id < n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (prizeM reward saved bounty) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V o.id).toNat = min (V bounty.id).toNat ((V reward.id).toNat * (V saved.id).toNat)) := by
  unfold prizeM
  refine SemBWP.step (mulW_bwp (by wlt) (by wlt)) ?_
  intro m _ _ _ ⟨_, ⟨_, _⟩, e1⟩
  bfrag isZeroW_bwp (by wlt) with small e2
  bstep less e3
  bstep all e4
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, e5⟩
  refine ⟨by omega, ho, ?_⟩
  rw [e5, e4, e2, e3, BitVec.getLsbD_and, bit_mask, bit_mask]
  have := (V bounty.id).isLt
  by_cases z : V m.2.id = 0#64
  · rw [ite_eq_left z] at e1
    by_cases l : (V m.1.id).toNat < (V bounty.id).toNat
    · simp only [z, l, decide_true, Bool.and_self, ↓reduceIte]; omega
    · simp only [z, l, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [ite_eq_right z] at e1
    simp only [z, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

/-- What an improvement from the circuit `c` to `c'` that the account `f` found has: the two circuits, the statement about them, and the prize. -/
def Bettered (H : Sponge64) (Q : Block64 → Prop) (c c' : Dg) (reward bounty prize : Word) : Prop :=
  ∃ a b : CircuitDesc, Nm H Q c (circuitE a) ∧ Nm H Q c' (circuitE b) ∧ (HashEvent H Q ∨ Ratchets (.mk a b)) ∧ prize.toNat = min bounty.toNat (reward.toNat * (cost a - cost b))

set_option maxHeartbeats 1000000 in
theorem betterM_bwp {blocks : List Block64} (hQ : ∀ x ∈ blocks, Q x)
    {reward bounty hdr e4 e5 depth : W .u64} {er circuit other new newGates old oldGates : DW} (h1 : reward.id < n) (h2 : bounty.id < n) (h3 : hdr.id < n) (h4 : er.Lt n) (h5 : e4.id < n)
    (h6 : e5.id < n) (h7 : depth.id < n) (h8 : circuit.Lt n) (h9 : other.Lt n) (h10 : new.Lt n) (h11 : newGates.Lt n) (h12 : old.Lt n) (h13 : oldGates.Lt n) :
    SemBWP mem (ScopedSemSponge H (· ∈ blocks)) (Known H Q (ScopedSemSponge H (· ∈ blocks)) mem) V g gVal n es (betterM reward bounty hdr er e4 e5 depth circuit other new newGates old oldGates)
      (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.id < n') ∧ (gVal = true → Dict H Q mem → EnvIs H Q (er.v V) (V e4.id) (V e5.id) (V depth.id) →
        Bettered H Q (circuit.v V) (o.1.v V) (V reward.id) (V bounty.id) (V o.2.id))) := by
  have hs := scoped_mono (H := H) hQ
  have ⟨_, _, _, _⟩ := h10
  have ⟨_, _, _, _⟩ := h12
  unfold betterM
  bfrag circuitM_bwp hs (by wlt) (by dlt) with c' e1
  bfrag circuitM_bwp hs (by wlt) (by dlt) with c e2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  bfrag costM_bwp (by wlt) (by wlt) (by dlt) with before i4
  bfrag costM_bwp (by wlt) (by wlt) (by dlt) with after i5
  refine SemBWP.step (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, e6⟩
  bfrag goalM_bwp hs (by dlt) (by dlt) (by dlt) with goal e7
  refine SemBWP.step (derivedM_bwp hQ (by wlt) (by dlt) (by wlt) (by wlt) (by wlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, e8⟩
  bstep saved e9
  bfrag prizeM_bwp (by wlt) (by wlt) (by wlt) with prize e10
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, fun t d env => ?_⟩
  obtain ⟨lo, ho, co⟩ := i4 t d
  obtain ⟨ln, hn, cn⟩ := i5 t d
  have ha : Nm H Q (circuit.v V) (circuitE (.mk (V old.a.id).toNat lo)) := by rw [e3 t]; exact e2 t d lo ho
  have hb := e1 t d ln hn
  have lt := e6 t
  refine ⟨_, _, ha, hb, e8 t _ _ (e7 t d _ _ ha hb) env, ?_⟩
  rw [e10, e9]
  have : (V before.id - V after.id).toNat = cost (.mk (V old.a.id).toNat lo) - cost (.mk (V new.a.id).toNat ln) := by
    rw [← co, ← cn, BitVec.toNat_sub]
    have := (V before.id).isLt; have := (V after.id).isLt
    omega
  rw [this]

/-! ## A payment -/

/-- What a payment has that takes the count from `before` to `after`: gates of the hash `gs` that accept every row, in the circuit with the hash `c`. -/
def PaidBy (H : Sponge64) (Q : Block64 → Prop) (c : Dg) (before after : Word) : Prop :=
  ∃ (rows : Nat) (d : Dg) (l : Gates), rows ≠ 0 ∧ Nm H Q c (circuitE (.mk rows l)) ∧ Nm H Q d (gatesE l) ∧ Rows H Q d rows before.toNat after.toNat

set_option maxHeartbeats 1000000 in
theorem acceptM_bwp (hs : IsComp (comp H) (asked Q) sponge) {y before after : W .u64} {circuit first new newGates : DW} (h2 : y.id < n)
    (h4 : before.id < n) (h5 : after.id < n) (h6 : circuit.Lt n) (h7 : first.Lt n) (h11 : new.Lt n) (h12 : newGates.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (acceptM y before after circuit first new newGates) (fun _ n' _ => n ≤ n' ∧ True ∧
      (gVal = true → Dict H Q mem → PaidBy H Q (if V y.id = 0#64 then circuit.v V else first.v V) (V before.id) (V after.id))) := by
  have ⟨_, _, _, _⟩ := h11
  have ⟨_, _, _, _⟩ := h12
  unfold acceptM
  bfrag circuitM_bwp hs (by wlt) (by dlt) with c e3
  bstep byFirst e4
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with c' e5
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e6⟩
  bstep some_ e11
  refine SemBWP.step (SemBWP.of_semWP (wp_requireW (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, e12⟩
  refine SemBWP.step (bwp_consReadW (by wlt)) ?_
  intro row _ _ _ ⟨_, _, _, _, _⟩
  bstep k e13
  bstep q e14
  refine SemBWP.step (call_bwp evalId (by decide) e13 (by wlt) (by wlt) (by wlt) (by wall)) ?_
  intro r _ _ _ ⟨_, _, e15⟩
  refine .pure fun _ _ _ => ⟨by omega, trivial, fun t d => ?_⟩
  have e12 := e12 t
  rw [e11, bit_mask] at e12
  have nr : V new.a.id ≠ 0#64 := by simpa using e12
  obtain ⟨l, hash, sat, rest⟩ := e15 t d nr
  have hash : Nm H Q (newGates.v V) (gatesE l) := hash
  refine ⟨(V new.a.id).toNat, newGates.v V, l, fun h => nr (BitVec.eq_of_toNat_eq h), ?_, hash, ?_⟩
  · have := e3 t d l hash
    rw [e6 t, e5, e4, bit_mask] at this
    by_cases y0 : V y.id = 0#64
    · simpa [y0] using this
    · simpa [y0] using this
  · have pos : (V new.a.id).toNat = (V new.a.id).toNat - 1 + 1 := by
      have : (V new.a.id).toNat ≠ 0 := fun h => nr (BitVec.eq_of_toNat_eq h)
      omega
    rw [pos]
    exact .row l _ hash sat rest

theorem payM_bwp (hs : IsComp (comp H) (asked Q) sponge) {x y before after : W .u64} {circuit first owner other new newGates : DW} (h1 : x.id < n) (h2 : y.id < n)
    (h4 : before.id < n) (h5 : after.id < n) (h6 : circuit.Lt n) (h7 : first.Lt n) (h8 : owner.Lt n) (h9 : other.Lt n) (h11 : new.Lt n) (h12 : newGates.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (payM x y before after circuit first owner other new newGates) (fun _ n' _ => n ≤ n' ∧ True ∧
      (gVal = true → Dict H Q mem → V x.id ≠ 0#64 ∧ other.v V = owner.v V ∧
        PaidBy H Q (if V y.id = 0#64 then circuit.v V else first.v V) (V before.id) (V after.id))) := by
  unfold payM
  bstep nz e1
  refine SemBWP.step (SemBWP.of_semWP (wp_requireW (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, e2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  refine (acceptM_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, e4⟩
  refine ⟨by omega, trivial, fun t d => ?_⟩
  have e2 := e2 t
  rw [e1, bit_mask] at e2
  exact ⟨by simpa using e2, e3 t, e4 t d⟩

/-! ## Money that comes in -/

/-- The principal is a whole number of payments of some size, and the circuit with the hash `c` or the one with the hash `first` accepts one of them after `released`. -/
def Whole (H : Sponge64) (Q : Block64 → Prop) (c first : Dg) (released principal : Word) : Prop :=
  ∃ (q y : Word) (k : Nat), k * q.toNat = principal.toNat ∧ q.toNat < lim ∧ (released + principal).toNat < lim ∧
    PaidBy H Q (if y = 0#64 then c else first) released (released + q)

/-- The bounty is no more than what all rows of the circuit with the hash `c` earn. -/
def Earned (H : Sponge64) (Q : Block64 → Prop) (c : Dg) (reward bounty : Word) : Prop :=
  ∃ a : CircuitDesc, Nm H Q c (circuitE a) ∧ bounty.toNat ≤ reward.toNat * cost a

theorem wholeM_bwp (hs : IsComp (comp H) (asked Q) sponge) {q k y released principal : W .u64} {circuit first new newGates : DW} (h1 : q.id < n) (h2 : k.id < n) (h3 : y.id < n) (h4 : released.id < n)
    (h5 : principal.id < n) (h6 : circuit.Lt n) (h7 : first.Lt n) (h8 : new.Lt n) (h9 : newGates.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (wholeM q k y released principal circuit first new newGates) (fun _ n' _ => n ≤ n' ∧ True ∧
      (gVal = true → Dict H Q mem → Whole H Q (circuit.v V) (first.v V) (V released.id) (V principal.id))) := by
  unfold wholeM
  bstep zero e1
  refine SemBWP.step (mulW_bwp (by wlt) (by wlt)) ?_
  intro m _ _ _ ⟨_, ⟨_, _⟩, e2⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, e3⟩
  refine SemBWP.step (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))) ?_
  intro _ _ _ _ ⟨_, _, e4⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e5⟩
  bstep last sum
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, room⟩
  bstep after e6
  refine (acceptM_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, e7⟩
  refine ⟨by omega, trivial, fun t d => ⟨V q.id, V y.id, (V k.id).toNat, ?_, e5 t, by rw [← sum]; exact room t, ?_⟩⟩
  · rw [ite_eq_left ((e3 t).trans e1)] at e2
    rw [← e4 t]; exact e2.symm
  · have e7 := e7 t d
    rwa [e6] at e7

theorem earnedM_bwp (hs : IsComp (comp H) (asked Q) sponge) {reward bounty : W .u64} {circuit old oldGates : DW} (h1 : reward.id < n) (h2 : bounty.id < n) (h3 : circuit.Lt n) (h4 : old.Lt n)
    (h5 : oldGates.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (earnedM reward bounty circuit old oldGates) (fun _ n' _ => n ≤ n' ∧ True ∧
      (gVal = true → Dict H Q mem → Earned H Q (circuit.v V) (V reward.id) (V bounty.id))) := by
  have ⟨_, _, _, _⟩ := h4
  unfold earnedM
  bfrag circuitM_bwp hs (by wlt) (by dlt) with c e1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  bfrag costM_bwp (by wlt) (by wlt) (by dlt) with rows e3
  bfrag prizeM_bwp (by wlt) (by wlt) (by wlt) with most e4
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, e5⟩
  refine ⟨by omega, trivial, fun t d => ?_⟩
  obtain ⟨l, hl, el⟩ := e3 t d
  refine ⟨.mk (V old.a.id).toNat l, by rw [e2 t]; exact e1 t d l hl, ?_⟩
  rw [e5 t, el] at e4
  rw [e4]; exact Nat.min_le_right _ _

theorem fundM_bwp (hs : IsComp (comp H) (asked Q) sponge) {reward p b q k y released principal bounty : W .u64} {circuit first new newGates old oldGates : DW} (h1 : reward.id < n) (h2 : p.id < n)
    (h3 : b.id < n) (h4 : q.id < n) (h5 : k.id < n) (h6 : y.id < n) (h7 : released.id < n) (h8 : principal.id < n) (h9 : bounty.id < n) (h10 : circuit.Lt n) (h11 : first.Lt n) (h12 : new.Lt n)
    (h13 : newGates.Lt n) (h14 : old.Lt n) (h15 : oldGates.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g gVal n es (fundM reward p b q k y released principal bounty circuit first new newGates old oldGates) (fun _ n' _ => n ≤ n' ∧ True ∧
      (gVal = true → Dict H Q mem → (V p.id ≠ 0#64 → Whole H Q (circuit.v V) (first.v V) (V released.id) (V principal.id + V p.id)) ∧
        (V b.id ≠ 0#64 → Earned H Q (circuit.v V) (V reward.id) (V bounty.id + V b.id)))) := by
  unfold fundM
  bstep principal' e1
  bstep bounty' e2
  bstep someP e3
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => Dict H Q mem → Whole H Q (circuit.v V) (first.v V) (V released.id) (V principal'.id)) (by wlt)
    fun _ _ _ _ _ _ => wholeM_bwp hs (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, e4⟩
  bstep someB e5
  refine (withG_bwp (fun _ _ => True) (fun _ => Dict H Q mem → Earned H Q (circuit.v V) (V reward.id) (V bounty'.id)) (by wlt)
    fun _ _ _ _ _ _ => earnedM_bwp hs (by wlt) (by wlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, e6⟩
  refine ⟨by omega, trivial, fun t d => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← e1]; exact e4 t (by rw [e3, bit_mask]; simpa using h) d
  · rw [← e2]; exact e6 t (by rw [e5, bit_mask]; simpa using h) d

/-! ## The list of outputs -/

theorem spine_succ (mem : Heap) (p : Word) : ∀ j, spinePtr mem p (j + 1) = spinePtr mem (mem p).2 j
  | 0 => rfl
  | j + 1 => by show (mem (spinePtr mem p (j + 1))).2 = _; rw [spine_succ mem p j]; rfl

theorem listM_bwp {t : W .u64} : ∀ (l : List (W .u64)) {n : Nat} {es : ESt}, t.id < n → (∀ x ∈ l, x.id < n) →
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (listM t l) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ ∀ (j : Nat) (x : W .u64), l[j]? = some x → spineWord mem (V o.id) j = V x.id)
  | [], n, es, ht, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, ht, fun _ _ h => by simp at h⟩
  | x :: l, n, es, ht, hl => by
    unfold listM
    refine SemBWP.step (listM_bwp l ht fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
    intro r n₁ _ _ ⟨_, _, e1⟩
    have := hl x List.mem_cons_self
    refine SemBWP.step (bwp_consAllocW (by omega) (by omega)) ?_
    intro c _ _ _ ⟨_, _, e2, _⟩
    have e2 := e2 rfl
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun j y hj => ?_⟩
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hj
      show (mem (V c.id)).1 = _
      rw [e2]
    | succ j =>
      have := e1 j y hj
      unfold spineWord at this ⊢
      show (mem (spinePtr mem (V c.id) (j + 1))).1 = _
      rw [spine_succ, e2]; exact this

#assert_std_axioms dictM_bwp betterM_bwp payM_bwp fundM_bwp listM_bwp

end Rules

end PanZk.Zkvm.SolanaSquared.Contract
