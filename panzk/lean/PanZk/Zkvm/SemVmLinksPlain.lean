import PanZk.Zkvm.SemVmLinkChecks

/-!
# `LinksWF` read off a book's operations

`SemVmLinks.trace_sound` asks for `LinksWF b`: the ports of every compiled region have the widths
of the links that check them. The property is decidable, but deciding it compiles every region in
the kernel, which a book of large regions does not survive.

Most regions use one kind of exec port, the call through a pointer, and one kind of hash port, eight
words in and four out. `plainOp` says so of an operation, `linksWF_of_plain` concludes `LinksWF`
from a linear scan of the operation lists: no region is compiled.
-/

namespace PanZk.Zkvm.SemVmLinks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine

set_option autoImplicit false

/-- An operation whose ports have their links' widths whatever the book: every call goes through a
pointer, every hash takes eight words, and there is no static, table, field, block or memory port. -/
def plainOp : SOp → Bool
  | .hash _ ins => ins.length == 8
  | .call _ _ _ _ _ adj => !adj
  | .callRow0 .. | .look .. | .peek .. | .tread .. => false
  | .extLin .. | .extMul .. | .extFromWords .. | .extToWords .. => false
  | .hashAl .. | .block .. | .twistRd .. | .twistWr .. => false
  | _ => true

/-- The same property of a compiled effect. -/
def PlainEffect : Effect → Prop
  | .call p => p.adj = false ∧ p.row0 = none
  | .hash _ ins outs => ins.length + outs.length = 12
  | .look _ | .tread _ => False
  | _ => True

/-- Every effect emitted so far is plain. -/
def PlainSt (st : RSt) : Prop := ∀ e ∈ st.effects, PlainEffect e

theorem PlainSt.of_eq {st st' : RSt} (h : PlainSt st) (he : st'.effects = st.effects) : PlainSt st' := by
  unfold PlainSt; rw [he]; exact h

theorem PlainSt.cons {st st' : RSt} (h : PlainSt st) {es : List Effect}
    (he : st'.effects = es ++ st.effects) (hes : ∀ e ∈ es, PlainEffect e) : PlainSt st' := by
  unfold PlainSt; rw [he]
  intro e hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hes e hm
  · exact h e hm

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

theorem plainSt_stepOp (st : RSt) (op : SOp) (hop : plainOp op = true) (h : PlainSt st) :
    PlainSt (stepOp st op) := by
  have M := fun l s => materialize_effects_eq l s
  have A := fun l s => asMask_effects_eq l s
  have I := fun l s => asId_effects_eq l s
  have E := fun l s => enable_effects_eq l s
  have L := fun l s => matList_effects_eq l s
  cases op <;> try (simp [plainOp] at hop; done)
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
    have hl : ins.length = 8 := by simpa [plainOp] using hop
    simp [PlainEffect, matList_length, hl]
  case call c k a0 a1 cs adj =>
    refine h.cons (es := [_]) (by simp only [stepOp, opCall, callState, pushVal, M, L, E]; rfl) ?_
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨by simpa [plainOp] using hop, rfl⟩
  case mul a b =>
    exact h.cons (es := [_]) (by simp only [stepOp, opMul, pushVal, M]; rfl) (by simp [PlainEffect])
  case consRead c p =>
    exact h.cons (es := [_]) (by simp only [stepOp, opRead, pushVal, M, E]; rfl) (by simp [PlainEffect])
  case consAlloc c f g =>
    exact h.cons (es := [_]) (by simp only [stepOp, opAlloc, pushVal, M, E]; rfl) (by simp [PlainEffect])
  case hashRead c p =>
    exact h.cons (es := [_, _]) (by simp only [stepOp, opHashRead, pushVal, M, E]; rfl) (by simp [PlainEffect])
  case hashAlloc c v0 v1 v2 v3 =>
    exact h.cons (es := [_]) (by simp only [stepOp, opHashAlloc, pushVal, L, E]; rfl) (by simp [PlainEffect])
  all_goals
    exact h.of_eq (by simp only [stepOp, opAnd, opOr, opAdd, opLtu, opZero, opBit0, opMux, opTrap,
      trapState, pushVal, A, I, E])

theorem plainSt_foldl (sb : Nat) : ∀ (ops : List SOp) (p : RSt × XSt), ops.all plainOp = true →
    PlainSt p.1 → PlainSt (ops.foldl (stepX sb) p).1
  | [], _, _, h => h
  | op :: ops, p, hops, h => by
    rw [List.all_cons, Bool.and_eq_true] at hops
    refine plainSt_foldl sb ops _ hops.2 ?_
    have hs := plainSt_stepOp p.1 op hops.1 h
    cases op <;> first | exact hs | (have := hops.1; simp [plainOp] at this; done)

/-- Every effect of a compiled region of plain operations is plain. -/
theorem compile_plain (src : SemSrc) (hops : src.ops.all plainOp = true) :
    ∀ e ∈ (compile src).effects, PlainEffect e := by
  have h0 : PlainSt (runOps src) :=
    plainSt_foldl src.slotBase src.ops _ hops (by intro e he; exact absurd he (by simp [initSt]))
  intro e he
  have he' : e ∈ (materialize (runOps src).status (runOps src)).2.effects := List.mem_reverse.mp he
  rw [materialize_effects_eq] at he'
  exact h0 e he'

/-- **A region of plain operations has its links' widths**, in every book. -/
theorem regionWF_of_plain (b : SemBook) (src : SemSrc) (hops : src.ops.all plainOp = true) :
    RegionWF b (compile src) := by
  have h := compile_plain src hops
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun e he tp htp => ?_, fun e he kp hkp => ?_⟩
  · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    have hP := h e he
    cases e <;> simp_all [Effect.adjPorts, PlainEffect]
  · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    have hP := h e he
    cases e <;> simp_all [Effect.lookupHashPorts, PlainEffect]
  · have hP := h e he
    cases e <;> simp_all [treadOf, PlainEffect]
  · have hP := h e he
    cases e <;> simp_all [staticPortOf, PlainEffect]

/-- **A book of plain operations meets `LinksWF`**, `trace_sound`'s `hwf`. -/
theorem linksWF_of_plain (b : SemBook) (h : b.srcs.all (fun s => s.ops.all plainOp) = true) :
    LinksWF b :=
  fun src hsrc => regionWF_of_plain b src (List.all_eq_true.mp h src hsrc)

#assert_std_axioms regionWF_of_plain linksWF_of_plain

end PanZk.Zkvm.SemVmLinks
