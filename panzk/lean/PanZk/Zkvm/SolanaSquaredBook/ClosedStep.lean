-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedRules

/-! # The closed step book's entry, and the step book's regions in it -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-! ## The step book's regions keep their contracts

A region's proof takes its calls to meet the step book's contracts. Here a call to a new region meets that region's; but a new region takes eight carried
words, fifteen or twenty-nine, and no call of the step book passes as many. -/

/-- The op makes no call of eight, fifteen or twenty-nine carried words, and reads no lane. -/
def oldCall : SOp → Bool
  | .call _ _ _ _ cs _ | .callRow0 _ _ _ _ cs => cs.length != 8 && cs.length != 15 && cs.length != 29
  | .look .. | .peek .. => false
  | _ => true

theorem estep_calls {es : ESt} {op : SOp} (h : oldCall op = true) (all : ∀ qr ∈ es.log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29)) :
    ∀ qr ∈ (estep es op).log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29) := by
  have one : ∀ {q : Query} {r : Reply} {l : List (Query × Reply)}, l = es.log ++ [(q, r)] → (∀ c, callRec (q, r) = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29)) →
      ∀ qr ∈ l, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29) := by
    rintro q r l rfl hq qr m
    rcases List.mem_append.1 m with m | m
    · exact all qr m
    · rw [List.mem_singleton.1 m]; exact hq
  have none_ : ∀ {q : Query} {r : Reply}, callRec (q, r) = none → ∀ c, callRec (q, r) = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29) := fun e c h => by rw [e] at h; cases h
  cases op <;> simp only [oldCall, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true] at h
  case call =>
    simp only [estep, callOp]
    split
    · refine one (q := .call _ _ _ _ _) rfl fun c e => ?_
      simp only [callRec, Option.some.injEq] at e
      subst e; simpa using h
    · exact all
  case callRow0 =>
    simp only [estep, callOp]
    split
    · refine one (q := .call _ _ _ _ _) rfl fun c e => ?_
      simp only [callRec, Option.some.injEq] at e
      subst e; simpa using h
    · exact all
  all_goals first
    | exact all
    | (simp only [estep, trapOp]; split <;> exact all)
    | (simp only [estep, readOp]; split <;> first | exact all | exact one rfl (none_ rfl))
    | (simp only [estep, allocOp]; split <;> first | exact all | exact one rfl (none_ rfl))
    | (simp only [estep, hashOp]; split <;> first | exact all | exact one rfl (none_ rfl))
    | (simp only [estep, treadOp]; split <;> first | exact all | exact one rfl (none_ rfl))
    | (simp only [estep, twistRdOp]; split <;> first | exact all | exact one rfl (none_ rfl))
    | exact one rfl (none_ rfl)
    | skip
  case hashRead =>
    simp only [estep, hashReadOp]
    split
    · intro qr m
      simp only [ESt.pushAll, ESt.ask, List.mem_append, List.mem_singleton] at m
      rcases m with (m | rfl) | rfl
      · exact all qr m
      · exact none_ rfl
      · exact none_ rfl
    · exact all

theorem estepX_calls {p : ESt × List Dsig.BinField.BinExt320} {op : SOp} (h : oldCall op = true)
    (all : ∀ qr ∈ p.1.log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29)) : ∀ qr ∈ (estepX p op).1.log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29) := by
  cases op <;> first | exact all | exact estep_calls h all

theorem evalSrc_calls (src : SemSrc) (h : src.ops.all oldCall = true) (a0 a1 fuel : Word) (cs : List Word) (rs : List Reply) :
    ∀ qr ∈ (evalSrc src a0 a1 fuel cs rs).log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29) := by
  have go : ∀ (ops : List SOp) (p : ESt × List Dsig.BinField.BinExt320), ops.all oldCall = true → (∀ qr ∈ p.1.log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29)) →
      ∀ qr ∈ (ops.foldl estepX p).1.log, ∀ c, callRec qr = some c → ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29) := by
    intro ops
    induction ops with
    | nil => exact fun _ _ a => a
    | cons op ops ih =>
      intro p h a
      rw [List.all_cons, Bool.and_eq_true] at h
      exact ih _ h.2 (estepX_calls h.1 a)
  exact go src.ops _ h fun _ m => absurd m List.not_mem_nil

/-- What the closed book says of a call that passes other than eight words, fifteen or twenty-nine is what the step book says. -/
theorem call_lifts {mem : Heap} {c : SRec} (h : ContractCallOk (closedContracts H Q P) mem c) (n : ((c.carry.length ≠ 8 ∧ c.carry.length ≠ 15) ∧ c.carry.length ≠ 29)) :
    ContractCallOk (stepContracts H Q) mem c := by
  intro ok
  have h := h ok
  dsimp only [closedContracts] at h
  split at h
  · exact absurd h.1 n.1.1
  split at h
  · exact h
  split at h
  · exact absurd h.1 n.1.1
  split at h
  · exact absurd h.1 n.2
  · exact absurd h.1 n.1.2

/-- **A region of the step book meets its contract among the closed book's.** -/
theorem region_lifts {src : SemSrc} (low : 0 < src.regionId ∧ src.regionId < rEntry) (calls : src.ops.all oldCall = true)
    (h : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) src) :
    RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) src := by
  intro mem a0 a1 fuel cs rs hcs st log
  have := h mem a0 a1 fuel cs rs hcs st fun qr m => ⟨(log qr m).1, fun c e => call_lifts ((log qr m).2 c e) (evalSrc_calls src calls a0 a1 fuel cs rs qr m c e)⟩
  dsimp only [closedContracts]
  rw [ite_eq_right (by omega), ite_eq_left low.2]
  exact this

theorem steps_calls : stepSrcs.all (fun s => decide (0 < s.regionId ∧ s.regionId < rEntry) && s.ops.all oldCall) = true := by decide +kernel
theorem open_calls : openSrc.ops.all oldCall = true := by decide +kernel

theorem step_regions (hs : IsComp H Q sponge) : ∀ src ∈ stepSrcs, RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) src := by
  intro src m
  have c := List.all_eq_true.1 steps_calls src m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  exact region_lifts c.1 c.2 (solanaSquaredStepBook_regions hs src (List.mem_cons_of_mem _ m))

/-- The step book's entry, at region `19`. -/
theorem open_region (hs : IsComp H Q sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) openSrc := by
  intro mem a0 a1 fuel cs rs hcs st log
  have h := entry_region hs mem a0 a1 fuel cs rs hcs st fun qr m =>
    ⟨(log qr m).1, fun c e => call_lifts ((log qr m).2 c e) (evalSrc_calls openSrc open_calls a0 a1 fuel cs rs qr m c e)⟩
  exact ⟨hcs, h⟩

/-! ## The entry -/

set_option maxHeartbeats 1000000 in
theorem close_region (hperm : IsPerm P sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) closeSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ closeProg (fun r _ _ => cs.length = 8 ∧ Closes H Q P mem (dgAt cs 0) (dgAt cs 4) (V r.id))
  rw [← hp, ← hi]
  unfold closeProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep k h1
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_) ?_
  · rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 2) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 6) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
  intro r _ _ _ ⟨_, _, step, _⟩
  have step := step rfl rfl
  dsimp only at step
  rw [h1] at step
  have step : Entry H Q mem (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) (V r.id) := step.2
  obtain ⟨x, bs, hin, out⟩ := entry_step step
  bstep c0 e0
  bstep c1 e1
  bstep c2 e2
  bstep c3 e3
  bstep c4 e4
  bstep c5 e5
  bstep nine h9
  bstep t e6
  refine SemBWP.step (hereM_bwp hperm (by wlt) (by dlt) (by wlt) h0) ?_
  intro here _ _ _ ⟨_, ⟨_, _, _⟩, names⟩
  refine SemBWP.step (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  bstep s4 f4
  bstep s3 f3
  bstep s2 f2
  bstep s1 f1
  bstep s0 f0
  bstep ret f
  dsimp only [W.toConsPtr] at e0 e1 e2 e3 e4 e5
  refine .pure fun _ _ _ => ⟨hcs, x, ?_, hin, ?_, ?_⟩
  · rw [f]; exact e0.1 ▸ bs
  · -- The four words after the first are the digest of the claims.
    have claims : DW.v V ⟨c2.1, c3.1, c4.1, c5.1⟩ = chain H x.claims := by
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.cons.injEq] at out
      obtain ⟨_, o₁, o₂, o₃, o₄, _⟩ := out
      refine Dg.ext ?_ ?_ ?_ ?_
      all_goals simp only [DW.v, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
      · exact o₁
      · exact o₂
      · exact o₃
      · exact o₄
    rw [dw0 h0, claims] at rest; exact ⟨_, names, rest⟩
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.cons.injEq] at out ⊢
    obtain ⟨o₀, _, _, _, _, o₅⟩ := out
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [f, f0, f1, f2, f3, f4, h0, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
    · exact o₀
    · rfl
    · rfl
    · rfl
    · rfl
    · exact o₅

#assert_std_axioms step_regions open_region close_region

end PanZk.Zkvm.SolanaSquared.Book
