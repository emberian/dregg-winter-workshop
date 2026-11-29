import PanZk.Compile.Correct

/-! # Recognising the fragment in crepLang

`FStmt.ofCrep` and `MSt.ofCrep` read a crepLang program and state as a fragment statement and a
fragment state, when they are ones. Both are inverse to `toCrep`, so `recognized_sound` and
`recognized_complete` state the compiler's correctness about the crepLang program and state
that were read. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir

set_option autoImplicit false

deriving instance DecidableEq for WordLab

def FExp.ofCrep : Crep.Exp → Option FExp
  | .Const w => some (.const w)
  | .Var i => some (.var i)
  | .Load a => (FExp.ofCrep a).map .load
  | .Op o [a, b] =>
    match FExp.ofCrep a, FExp.ofCrep b with
    | some a', some b' => some (.op o a' b')
    | _, _ => none
  | .CrepopMul [a, b] =>
    match FExp.ofCrep a, FExp.ofCrep b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none
  | .Cmp c a b =>
    match FExp.ofCrep a, FExp.ofCrep b with
    | some a', some b' => some (.cmp c a' b')
    | _, _ => none
  | .Shift s a n => (FExp.ofCrep a).map (fun a' => .shift s a' n)
  | _ => none

theorem FExp.toCrep_ofCrep : ∀ (e : Crep.Exp) (f : FExp), FExp.ofCrep e = some f → f.toCrep = e
  | .Const w, f, h => by simp only [FExp.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Var i, f, h => by simp only [FExp.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Load a, f, h => by
    simp only [FExp.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp [FExp.toCrep, FExp.toCrep_ofCrep a a' ha]
  | .Op o [a, b], f, h => by
    simp only [FExp.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hb : FExp.ofCrep b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FExp.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep b _ hb]
  | .CrepopMul [a, b], f, h => by
    simp only [FExp.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hb : FExp.ofCrep b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FExp.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep b _ hb]
  | .Cmp c a b, f, h => by
    simp only [FExp.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hb : FExp.ofCrep b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FExp.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep b _ hb]
  | .Shift s a n, f, h => by
    simp only [FExp.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp [FExp.toCrep, FExp.toCrep_ofCrep a a' ha]
  | .Op _ [], _, h | .Op _ [_], _, h | .Op _ (_ :: _ :: _ :: _), _, h
  | .CrepopMul [], _, h | .CrepopMul [_], _, h | .CrepopMul (_ :: _ :: _ :: _), _, h
  | .Load32 _, _, h | .LoadByte _, _, h | .LoadGlob _, _, h | .BaseAddr, _, h | .TopAddr, _, h => by
    simp [FExp.ofCrep] at h

/-- Read a crepLang program as a fragment statement, giving every loop the bound `bound`. -/
def FStmt.ofCrep (bound : Nat) : Crep.Prog → Option FStmt
  | .Skip => some .skip
  | .Assign i e => (FExp.ofCrep e).map (.assign i)
  | .Store a v =>
    match FExp.ofCrep a, FExp.ofCrep v with
    | some a', some v' => some (.store a' v')
    | _, _ => none
  | .Seq a b =>
    match FStmt.ofCrep bound a, FStmt.ofCrep bound b with
    | some a', some b' => some (.seq a' b')
    | _, _ => none
  | .If c t e =>
    match FExp.ofCrep c, FStmt.ofCrep bound t, FStmt.ofCrep bound e with
    | some c', some t', some e' => some (.ite c' t' e')
    | _, _, _ => none
  | .While c b =>
    match FExp.ofCrep c, FStmt.ofCrep bound b with
    | some c', some b' => some (.while bound c' b')
    | _, _ => none
  | _ => none

theorem FStmt.toCrep_ofCrep (bound : Nat) :
    ∀ (p : Crep.Prog) (f : FStmt), FStmt.ofCrep bound p = some f → f.toCrep = p
  | .Skip, f, h => by simp only [FStmt.ofCrep, Option.some.injEq] at h; subst h; rfl
  | .Assign i e, f, h => by
    simp only [FStmt.ofCrep, Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp [FStmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Store a v, f, h => by
    simp only [FStmt.ofCrep] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FStmt.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep v _ hv]
  | .Seq a b, f, h => by
    simp only [FStmt.ofCrep] at h
    cases ha : FStmt.ofCrep bound a <;> cases hb : FStmt.ofCrep bound b <;> rw [ha, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FStmt.toCrep, FStmt.toCrep_ofCrep bound a _ ha, FStmt.toCrep_ofCrep bound b _ hb]
  | .If c t e, f, h => by
    simp only [FStmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases ht : FStmt.ofCrep bound t <;>
      cases he : FStmt.ofCrep bound e <;> rw [hc, ht, he] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FStmt.toCrep, FExp.toCrep_ofCrep c _ hc, FStmt.toCrep_ofCrep bound t _ ht,
      FStmt.toCrep_ofCrep bound e _ he]
  | .While c b, f, h => by
    simp only [FStmt.ofCrep] at h
    cases hc : FExp.ofCrep c <;> cases hb : FStmt.ofCrep bound b <;> rw [hc, hb] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [FStmt.toCrep, FExp.toCrep_ofCrep c _ hc, FStmt.toCrep_ofCrep bound b _ hb]
  | .Dec _ _ _, _, h | .Store32 _ _, _, h | .StoreByte _ _, _, h | .StoreGlob _ _, _, h
  | .Break, _, h | .Continue, _, h | .Call _ _ _, _, h | .ExtCall _ _ _ _ _, _, h
  | .Raise _, _, h | .Return _, _, h | .ShMem _ _ _, _, h | .Tick, _, h => by
    simp [FStmt.ofCrep] at h

def wordOf : WordLab → Word
  | .Word w => w

/-- Read a crepLang state as a fragment state over cells from the first memory address: its
locals must be exactly the variables `0, 1, …`, its memory exactly the word cells at consecutive
word addresses, and its clock a word. -/
def MSt.ofCrep (cs : CrepState) : Option (Word × MSt) :=
  let vars := cs.locals.map (fun p => wordOf p.2)
  let mem := cs.memory.map (fun p => wordOf p.2)
  let base := cs.memaddrs.headD 0
  if cs.locals = localsFrom 0 vars ∧ cs.memaddrs = addrsFrom base mem.length ∧
      cs.memory = memFrom base mem ∧ cs.clock < 2 ^ 64 then
    some (base, ⟨vars, mem, BitVec.ofNat 64 cs.clock, true⟩)
  else none

theorem MSt.toCrep_ofCrep {cs : CrepState} {base : Word} {s : MSt}
    (h : MSt.ofCrep cs = some (base, s)) : s.toCrep cs base = cs := by
  unfold MSt.ofCrep at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases cs
    simp only [MSt.toCrep] at *
    simp only [← h1, ← h2, ← h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
  · cases h

/-- The layout a recognised state is shaped for. -/
def layoutOf (base : Word) (s : MSt) : Layout := ⟨s.vars.length, s.mem.length, base⟩

/-- **Soundness for a recognised program.** If the descriptor compiled from the crepLang
program `prog` is satisfiable with the words of the crepLang state `cs` as public input and the
words of `sOut` with `ok = 1` as public output, then `prog` evaluates from `cs` to the crepLang
state of `sOut` and ends normally. -/
theorem recognized_sound (prog : Crep.Prog) (cs : CrepState) (bound : Nat) (p : FStmt)
    (base : Word) (sIn sOut : MSt) (hp : FStmt.ofCrep bound prog = some p)
    (hs : MSt.ofCrep cs = some (base, sIn)) (hwf : p.WF (layoutOf base sIn))
    (hb : p.BoundsWord) (hout : sOut.Shaped (layoutOf base sIn))
    (hfit : compileCost (layoutOf base sIn) p ≤ 2 ^ 24) (wit : TableAssignment)
    (hsat : Sat (compileDescriptor (layoutOf base sIn) p)
      (statementOf (layoutOf base sIn) p sIn sOut) wit) :
    Crep.evaluate prog cs = .ok (none, sOut.toCrep cs base) := by
  have h := compile_sound (layoutOf base sIn) cs p sIn sOut hwf hb ⟨rfl, rfl⟩ hout hfit wit hsat
  rwa [FStmt.toCrep_ofCrep bound prog p hp, show (layoutOf base sIn).base = base from rfl,
    MSt.toCrep_ofCrep hs] at h

/-- **Completeness for a recognised program.** If `prog` evaluates from `cs` normally and the
clock of `cs` is at most the loop bound, the final state is the crepLang state of some `sOut`
for which the honest witness satisfies the descriptor. -/
theorem recognized_complete (prog : Crep.Prog) (cs cs' : CrepState) (bound : Nat) (p : FStmt)
    (base : Word) (sIn : MSt) (hp : FStmt.ofCrep bound prog = some p)
    (hs : MSt.ofCrep cs = some (base, sIn)) (hwf : p.WF (layoutOf base sIn))
    (hb : p.BoundsWord) (hclock : p.Fits sIn.clock.toNat)
    (hfit : compileCost (layoutOf base sIn) p ≤ 2 ^ 24)
    (h : Crep.evaluate prog cs = .ok (none, cs')) :
    ∃ sOut : MSt, sOut.Shaped (layoutOf base sIn) ∧ cs' = sOut.toCrep cs base ∧
      Sat (compileDescriptor (layoutOf base sIn) p) (statementOf (layoutOf base sIn) p sIn sOut)
        (Dsig.Compiler.RegionDescriptor.regionWitness (fragRegion (layoutOf base sIn) p)
          (inputWords (layoutOf base sIn) sIn)) := by
  have h' : Crep.evaluate p.toCrep (sIn.toCrep cs (layoutOf base sIn).base) = .ok (none, cs') := by
    rw [FStmt.toCrep_ofCrep bound prog p hp, show (layoutOf base sIn).base = base from rfl,
      MSt.toCrep_ofCrep hs]
    exact h
  exact compile_complete (layoutOf base sIn) cs p sIn hwf hb ⟨rfl, rfl⟩ hclock hfit cs' h'

end PanZk.Compile
