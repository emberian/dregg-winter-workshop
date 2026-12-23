import PanZk.Zkvm.SemVmLinkChecks

/-!
# `LinksWF` read off a book's operations

`SemVmLinks.trace_sound` asks for `LinksWF b`: the ports of every compiled region have the widths
of the links that check them. The property is decidable, but deciding it compiles every region in
the kernel, which a book of large regions does not survive.

The widths are visible in the operations. A region's record is its eight words and its `ncarry`
carried inputs (`CompiledSemRegion.record`); a call port reads the callee's eight words and the
`carry` the call passes (`CallPort.vals`); a hash port of the lookup is its inputs and four outputs.
`wfOp b src` asks, of one operation of region `src`: a hash takes eight words; an adjacent call
passes `src.ncarry` words; a call anchored at row 0 of region `t`, and a static read of region `t`
(keyed with carried inputs `cs`, or by position with `n` carried words), names a region of the
book, and every region of the book with that id carries as many words as the port reads
(`carriesAt`). A public table read asks nothing: the region normalizes the table to the width of
its oracle words (`normTbl`). Aligned hashes, pointer calls, hosted circuits (`block`), the read and
write of a memory access (`twistRd`, `twistWr`) and the extension-field operations ask nothing:
no port whose width `LinksWF` constrains reads their effects (a Twist port's lane width is its
own digit layout, checked by the Twist argument). `linksWF_of_ops` concludes `LinksWF` from a
linear scan of the operation lists: no region is compiled.
-/

namespace PanZk.Zkvm.SemVmLinks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine

set_option autoImplicit false

/-- Some region of `b` has id `t`, and every region of `b` with that id carries `n` words: the
condition under which a port that reads a lane of region `t` with `n` carried words has the width
of that region's record. -/
def carriesAt (b : SemBook) (t n : Nat) : Bool :=
  b.srcs.any (fun s => s.regionId == t) && b.srcs.all (fun s => s.regionId != t || s.ncarry == n)

theorem carriesAt_spec {b : SemBook} {t n : Nat} (h : carriesAt b t n = true) :
    (∃ s ∈ b.srcs, s.regionId = t) ∧ ∀ s ∈ b.srcs, s.regionId = t → s.ncarry = n := by
  simp only [carriesAt, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨s, hs, hst⟩, hall⟩ := h
  exact ⟨⟨s, hs, hst⟩, fun s' hs' hst' => (hall s' hs').resolve_left (fun hn => hn hst')⟩

/-- An operation of region `src` of book `b` whose ports have their links' widths. -/
def wfOp (b : SemBook) (src : SemSrc) : SOp → Bool
  | .hash _ ins => ins.length == 8
  | .call _ _ _ _ cs adj => !adj || cs.length == src.ncarry
  | .callRow0 _ t _ _ cs => carriesAt b t cs.length
  | .look _ t _ _ _ cs => carriesAt b t cs.length
  | .peek _ t _ n => carriesAt b t n
  | _ => true

/-- The same property of a compiled effect. -/
def WfEffect (b : SemBook) (src : SemSrc) : Effect → Prop
  | .call p => (p.adj = true → p.carry.length = src.ncarry) ∧
      (p.adj = false → ∀ t, p.row0 = some t →
        (∃ s ∈ b.srcs, s.regionId = t) ∧ ∀ s ∈ b.srcs, s.regionId = t → s.ncarry = p.carry.length)
  | .hash _ ins outs => ins.length + outs.length = 12
  | .look p => (∃ s ∈ b.srcs, s.regionId = p.src) ∧ ∀ s ∈ b.srcs, s.regionId = p.src → 6 + s.ncarry = p.vals.length
  | .tread p => ∀ row ∈ p.tbl, row.length = p.vals.length
  | _ => True

section Wf

variable (b : SemBook) (src : SemSrc)

/-- Every effect emitted so far has its links' widths. -/
def WfSt (st : RSt) : Prop := ∀ e ∈ st.effects, WfEffect b src e

variable {b src}

theorem WfSt.of_eq {st st' : RSt} (h : WfSt b src st) (he : st'.effects = st.effects) : WfSt b src st' := by
  unfold WfSt; rw [he]; exact h

theorem WfSt.cons {st st' : RSt} (h : WfSt b src st) {es : List Effect}
    (he : st'.effects = es ++ st.effects) (hes : ∀ e ∈ es, WfEffect b src e) : WfSt b src st' := by
  unfold WfSt; rw [he]
  intro e hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hes e hm
  · exact h e hm

end Wf

/-! The helpers that commit a value leave the effects alone. -/

theorem materialize_effects_eq (l : WordLin) (st : RSt) : (materialize l st).2.effects = st.effects := by
  unfold materialize
  split
  · rfl
  · split <;> rfl

theorem asMask_effects_eq (c : WordLin) (st : RSt) : (asMask c st).2.effects = st.effects := by
  unfold asMask
  repeat' split
  all_goals first
    | rfl
    | exact materialize_effects_eq c st
    | exact (materialize_effects_eq _ _).trans (materialize_effects_eq c st)

theorem asId_effects_eq (l : WordLin) (st : RSt) : (asId l st).2.effects = st.effects := by
  unfold asId
  split
  · rfl
  · exact materialize_effects_eq l st

theorem enable_effects_eq (c : WordLin) (st : RSt) : (enable c st).2.effects = st.effects := by
  have h1 := asMask_effects_eq c st
  unfold enable
  generalize asMask c st = r1 at h1 ⊢
  dsimp only
  split
  · exact (materialize_effects_eq _ _).trans h1
  · split
    · exact h1
    · first | exact h1 | exact (materialize_effects_eq _ _).trans h1

theorem matList_effects_eq : ∀ (ls : List WordLin) (st : RSt), (matList ls st).2.effects = st.effects
  | [], _ => rfl
  | l :: ls, st => (matList_effects_eq ls _).trans (materialize_effects_eq l st)

theorem wfSt_stepOp {b : SemBook} {src : SemSrc} (st : RSt) (op : SOp) (hop : wfOp b src op = true)
    (h : WfSt b src st) : WfSt b src (stepOp st op) := by
  have M := fun l s => materialize_effects_eq l s
  have A := fun l s => asMask_effects_eq l s
  have I := fun l s => asId_effects_eq l s
  have E := fun l s => enable_effects_eq l s
  have L := fun l s => matList_effects_eq l s
  cases op <;> try (simp [wfOp] at hop; done)
  case shift a op =>
    simp only [stepOp, opShift]
    split
    · exact h.of_eq rfl
    · exact h.of_eq (M _ _)
  case hash c ins =>
    refine h.cons (es := [_]) (by simp only [stepOp, opHash, pushVal, List.foldl, L, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    have hl : ins.length = 8 := by simpa [wfOp] using hop
    simp [WfEffect, matList_length, hl]
  case call c k a0 a1 cs adj =>
    refine h.cons (es := [_]) (by simp only [stepOp, opCall, callState, pushVal, M, L, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    simp only [wfOp, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hop
    refine ⟨fun hadj => ?_, fun _ t ht => by simp at ht⟩
    simp only [matList_length, List.length_map]
    rcases hop with hop | hop
    · simp_all
    · exact hop
  case callRow0 c t a0 a1 cs =>
    refine h.cons (es := [_]) (by simp only [stepOp, opCall, callState, pushVal, M, L, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨hex, hall⟩ := carriesAt_spec hop
    refine ⟨fun hadj => by simp at hadj, fun _ t' ht => ?_⟩
    simp only [Option.some.injEq] at ht
    subst ht
    simp only [matList_length, List.length_map]
    exact ⟨hex, hall⟩
  case look c t pos a0 a1 cs =>
    refine h.cons (es := [_]) (by simp only [stepOp, opLook, pushVals, M, L, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨hex, hall⟩ := carriesAt_spec hop
    refine ⟨hex, fun s hs hst => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, matList_length, List.length_map,
      hall s hs hst]
  case peek c t pos n =>
    refine h.cons (es := [_]) (by simp only [stepOp, opPeek, pushVals, M, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨hex, hall⟩ := carriesAt_spec hop
    refine ⟨hex, fun s hs hst => ?_⟩
    simp only [List.length_map, List.length_range, hall s hs hst]
  case tread c key tbl pos n =>
    refine h.cons (es := [_]) (by simp only [stepOp, opTread, pushVals, M, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    intro row hrow
    simp only [normTbl, List.mem_map] at hrow
    obtain ⟨r, _, rfl⟩ := hrow
    simp only [normRow_length, List.length_map, List.length_range]
  case hashAl ins nout =>
    exact h.cons (es := [_]) (by simp only [stepOp, opHashAl, L]; rfl) (by simp [WfEffect])
  case mul a c =>
    exact h.cons (es := [_]) (by simp only [stepOp, opMul, pushVal, M]; rfl) (by simp [WfEffect])
  case consRead c p =>
    exact h.cons (es := [_]) (by simp only [stepOp, opRead, pushVal, M, E]; rfl) (by simp [WfEffect])
  case consAlloc c f g =>
    exact h.cons (es := [_]) (by simp only [stepOp, opAlloc, pushVal, M, E]; rfl) (by simp [WfEffect])
  case hashRead c p =>
    exact h.cons (es := [_, _]) (by simp only [stepOp, opHashRead, pushVal, M, E]; rfl) (by simp [WfEffect])
  case hashAlloc c v0 v1 v2 v3 =>
    exact h.cons (es := [_]) (by simp only [stepOp, opHashAlloc, pushVal, L, E]; rfl) (by simp [WfEffect])
  case block c ins =>
    exact h.cons (es := [_]) (by simp only [stepOp, opBlock, L]; rfl) (by simp [WfEffect])
  case twistRd p cell c a =>
    exact h.cons (es := [_]) (by simp only [stepOp, opTwistRd, pushVal, M, E]; rfl) (by simp [WfEffect])
  case twistWr cell v =>
    exact h.cons (es := [_]) (by simp only [stepOp, opTwistWr, M]; rfl) (by simp [WfEffect])
  case and a b =>
    refine h.of_eq ?_
    simp only [stepOp, opAnd]
    split <;> rfl
  all_goals
    exact h.of_eq (by simp only [stepOp, opOr, opAdd, opLtu, opZero, opBit0, opMux, opTrap,
      trapState, pushVal, A, I, M])

/-- The extension-field operations add field rows and no port. -/
theorem wfSt_stepX {b : SemBook} {src : SemSrc} (sb : Nat) (p : RSt × XSt) (op : SOp)
    (hop : wfOp b src op = true) (h : WfSt b src p.1) : WfSt b src (stepX sb p op).1 := by
  cases op
  case extLin c ts => exact h
  case extMul x y => exact h.cons (es := [_]) rfl (by simp [WfEffect])
  case extFromWords ws => exact h.of_eq rfl
  case extToWords x =>
    unfold stepX
    split
    · exact h.of_eq rfl
    · exact h.cons (es := [_]) rfl (by simp [WfEffect])
  all_goals exact wfSt_stepOp p.1 _ hop h

theorem wfSt_foldl {b : SemBook} {src : SemSrc} (sb : Nat) : ∀ (ops : List SOp) (p : RSt × XSt),
    ops.all (wfOp b src) = true → WfSt b src p.1 → WfSt b src (ops.foldl (stepX sb) p).1
  | [], _, _, h => h
  | op :: ops, p, hops, h => by
    rw [List.all_cons, Bool.and_eq_true] at hops
    exact wfSt_foldl sb ops _ hops.2 (wfSt_stepX sb p op hops.1 h)

/-- Every effect of a compiled region whose operations pass the scan has its links' widths. -/
theorem compile_wf (b : SemBook) (src : SemSrc) (hops : src.ops.all (wfOp b src) = true) :
    ∀ e ∈ (compile src).effects, WfEffect b src e := by
  have h0 : WfSt b src (runOps src) :=
    wfSt_foldl src.slotBase src.ops _ hops (by intro e he; exact absurd he (by simp [initSt]))
  intro e he
  have he' : e ∈ (materialize (runOps src).status (runOps src)).2.effects := List.mem_reverse.mp he
  rw [materialize_effects_eq] at he'
  exact h0 e he'

theorem compile_src (src : SemSrc) : (compile src).src = src := rfl

theorem record_length (src : SemSrc) : (compile src).record.length = 8 + src.ncarry := by
  unfold CompiledSemRegion.record
  rw [compile_src]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]

theorem callPort_vals_length (p : CallPort) : p.vals.length = 8 + p.carry.length := by
  unfold CallPort.vals
  simp only [List.length_append, List.length_cons, List.length_nil]

/-- **A region whose operations pass the scan has its links' widths.** -/
theorem regionWF_of_ops (b : SemBook) (src : SemSrc) (hops : src.ops.all (wfOp b src) = true) :
    RegionWF b (compile src) := by
  have h := compile_wf b src hops
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun e he tp htp => ?_, fun e he kp hkp => ?_⟩
  · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    have hW := h e he
    cases e <;> simp only [Effect.adjPorts, List.not_mem_nil] at hpe
    case call cp =>
      split at hpe
      · rename_i hadj
        rw [List.mem_singleton] at hpe
        subst hpe
        show cp.vals.length = _
        rw [record_length, callPort_vals_length, hW.1 hadj]
      · exact absurd hpe List.not_mem_nil
  · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    have hW := h e he
    cases e <;> simp_all [Effect.lookupHashPorts, WfEffect]
  · have hW := h e he
    cases e <;> simp_all [treadOf, WfEffect]
  · have hW := h e he
    cases e
    case call cp =>
      simp only [staticPortOf] at hkp
      split at hkp
      · exact absurd hkp (by simp)
      · rename_i hadj
        cases hr : cp.row0 with
        | none => rw [hr] at hkp; exact absurd hkp (by simp)
        | some t =>
          rw [hr] at hkp
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hkp
          subst hkp
          obtain ⟨hex, hall⟩ := hW.2 (by simpa using hadj) t hr
          refine ⟨hex, fun s hs hst => ?_⟩
          show (compile s).record.length = cp.vals.length
          rw [record_length, callPort_vals_length, hall s hs hst]
    case look lp =>
      simp only [staticPortOf, Option.mem_def, Option.some.injEq] at hkp
      subst hkp
      obtain ⟨hex, hall⟩ := hW
      refine ⟨hex, fun s hs hst => ?_⟩
      show (compile s).record.length = lp.portVals.length
      have := hall s hs hst
      rw [record_length]
      simp only [LookPort.portVals, List.length_append, List.length_cons, List.length_nil]
      omega
    all_goals simp_all [staticPortOf, WfEffect]

/-- **A book whose operations pass the scan meets `LinksWF`**, `trace_sound`'s `hwf`. -/
theorem linksWF_of_ops (b : SemBook) (h : b.srcs.all (fun s => s.ops.all (wfOp b s)) = true) :
    LinksWF b :=
  fun src hsrc => regionWF_of_ops b src (List.all_eq_true.mp h src hsrc)

#assert_std_axioms wfSt_stepOp wfSt_stepX compile_wf regionWF_of_ops linksWF_of_ops

end PanZk.Zkvm.SemVmLinks
