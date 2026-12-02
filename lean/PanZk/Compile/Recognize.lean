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

/-! ## Per-loop bounds (killing `clock^depth` unrolling blowup)

`FStmt.ofCrepAt bounds idx prog` assigns each `While` loop in pre-order traversal its own tight
trip bound `bounds i`, avoiding stamping `initial.clock` onto every nested loop. -/

/-- Read a crepLang program as a fragment statement, assigning each `While` loop in pre-order
traversal its own per-loop bound `bounds i`, returning the statement and the next loop index. -/
def FStmt.ofCrepAt (bounds : Nat → Nat) (idx : Nat) : Crep.Prog → Option (FStmt × Nat)
  | .Skip => some (.skip, idx)
  | .Assign i e => (FExp.ofCrep e).map fun e' => (.assign i e', idx)
  | .Store a v =>
    match FExp.ofCrep a, FExp.ofCrep v with
    | some a', some v' => some (.store a' v', idx)
    | _, _ => none
  | .Seq a b =>
    match FStmt.ofCrepAt bounds idx a with
    | some (a', idx1) =>
      match FStmt.ofCrepAt bounds idx1 b with
      | some (b', idx2) => some (.seq a' b', idx2)
      | none => none
    | none => none
  | .If c t e =>
    match FExp.ofCrep c, FStmt.ofCrepAt bounds idx t with
    | some c', some (t', idx1) =>
      match FStmt.ofCrepAt bounds idx1 e with
      | some (e', idx2) => some (.ite c' t' e', idx2)
      | none => none
    | _, _ => none
  | .While c b =>
    match FExp.ofCrep c, FStmt.ofCrepAt bounds (idx + 1) b with
    | some c', some (b', idx1) => some (.while (bounds idx) c' b', idx1)
    | _, _ => none
  | _ => none

/-- Read a crepLang program with explicit per-loop bounds (in pre-order DFS order) and a fallback
`defaultBound` for any additional loops. -/
def FStmt.ofCrepWith (bounds : List Nat) (defaultBound : Nat) (p : Crep.Prog) : Option FStmt :=
  (FStmt.ofCrepAt (fun i => bounds.getD i defaultBound) 0 p).map Prod.fst

theorem FStmt.toCrep_ofCrepAt (bounds : Nat → Nat) :
    ∀ (p : Crep.Prog) (idx : Nat) (f : FStmt) (idx' : Nat),
      FStmt.ofCrepAt bounds idx p = some (f, idx') → f.toCrep = p
  | .Skip, _, f, _, h => by
    simp only [FStmt.ofCrepAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | .Assign i e, _, f, _, h => by
    simp only [FStmt.ofCrepAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he, rfl, _⟩ := h
    simp [FStmt.toCrep, FExp.toCrep_ofCrep e e' he]
  | .Store a v, _, f, _, h => by
    simp only [FStmt.ofCrepAt] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [FStmt.toCrep, FExp.toCrep_ofCrep a _ ha, FExp.toCrep_ofCrep v _ hv]
  | .Seq a b, idx, f, idx', h => by
    simp only [FStmt.ofCrepAt] at h
    cases ha : FStmt.ofCrepAt bounds idx a with
    | none => simp [ha] at h
    | some pa =>
      obtain ⟨a', idx1⟩ := pa; simp only [ha] at h
      cases hb : FStmt.ofCrepAt bounds idx1 b with
      | none => simp [hb] at h
      | some pb =>
        obtain ⟨b', idx2⟩ := pb; simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp [FStmt.toCrep, FStmt.toCrep_ofCrepAt bounds a idx a' idx1 ha,
          FStmt.toCrep_ofCrepAt bounds b idx1 b' idx2 hb]
  | .If c t e, idx, f, idx', h => by
    simp only [FStmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases ht : FStmt.ofCrepAt bounds idx t with
      | none => simp [hc, ht] at h
      | some pt =>
        obtain ⟨t', idx1⟩ := pt; simp only [hc, ht] at h
        cases he : FStmt.ofCrepAt bounds idx1 e with
        | none => simp [he] at h
        | some pe =>
          obtain ⟨e', idx2⟩ := pe; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp [FStmt.toCrep, FExp.toCrep_ofCrep c c' hc,
            FStmt.toCrep_ofCrepAt bounds t idx t' idx1 ht,
            FStmt.toCrep_ofCrepAt bounds e idx1 e' idx2 he]
  | .While c b, idx, f, idx', h => by
    simp only [FStmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases hb : FStmt.ofCrepAt bounds (idx + 1) b with
      | none => simp [hc, hb] at h
      | some pb =>
        obtain ⟨b', idx1⟩ := pb; simp only [hc, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        simp [FStmt.toCrep, FExp.toCrep_ofCrep c c' hc,
          FStmt.toCrep_ofCrepAt bounds b (idx + 1) b' idx1 hb]
  | .Dec _ _ _, _, _, _, h | .Store32 _ _, _, _, _, h | .StoreByte _ _, _, _, _, h
  | .StoreGlob _ _, _, _, _, h | .Break, _, _, _, h | .Continue, _, _, _, h
  | .Call _ _ _, _, _, _, h | .ExtCall _ _ _ _ _, _, _, _, h | .Raise _, _, _, _, h
  | .Return _, _, _, _, h | .ShMem _ _ _, _, _, _, h | .Tick, _, _, _, h => by
    simp [FStmt.ofCrepAt] at h

theorem FStmt.toCrep_ofCrepWith (bounds : List Nat) (defaultBound : Nat) (p : Crep.Prog) (f : FStmt)
    (h : FStmt.ofCrepWith bounds defaultBound p = some f) : f.toCrep = p := by
  simp only [FStmt.ofCrepWith, Option.map_eq_some_iff] at h
  obtain ⟨⟨f', idx'⟩, hf, rfl⟩ := h
  exact FStmt.toCrep_ofCrepAt _ p 0 f' idx' hf

theorem FStmt.boundsWord_ofCrepAt (bounds : Nat → Nat)
    (hb : ∀ i, bounds i < Dsig.Compiler.PanCatenaWeld.W64) :
    ∀ (p : Crep.Prog) (idx : Nat) (f : FStmt) (idx' : Nat),
      FStmt.ofCrepAt bounds idx p = some (f, idx') → f.BoundsWord
  | .Skip, _, f, _, h => by
    simp only [FStmt.ofCrepAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; trivial
  | .Assign _ e, _, f, _, h => by
    simp only [FStmt.ofCrepAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h; trivial
  | .Store a v, _, f, _, h => by
    simp only [FStmt.ofCrepAt] at h
    cases ha : FExp.ofCrep a <;> cases hv : FExp.ofCrep v <;> rw [ha, hv] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, _⟩ := h; trivial
  | .Seq a b, idx, f, _, h => by
    simp only [FStmt.ofCrepAt] at h
    cases ha : FStmt.ofCrepAt bounds idx a with
    | none => simp [ha] at h
    | some pa =>
      obtain ⟨a', idx1⟩ := pa; simp only [ha] at h
      cases hbr : FStmt.ofCrepAt bounds idx1 b with
      | none => simp [hbr] at h
      | some pb =>
        obtain ⟨b', idx2⟩ := pb; simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨FStmt.boundsWord_ofCrepAt bounds hb a idx a' idx1 ha,
          FStmt.boundsWord_ofCrepAt bounds hb b idx1 b' idx2 hbr⟩
  | .If c t e, idx, f, _, h => by
    simp only [FStmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases ht : FStmt.ofCrepAt bounds idx t with
      | none => simp [hc, ht] at h
      | some pt =>
        obtain ⟨t', idx1⟩ := pt; simp only [hc, ht] at h
        cases he : FStmt.ofCrepAt bounds idx1 e with
        | none => simp [he] at h
        | some pe =>
          obtain ⟨e', idx2⟩ := pe; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact ⟨FStmt.boundsWord_ofCrepAt bounds hb t idx t' idx1 ht,
            FStmt.boundsWord_ofCrepAt bounds hb e idx1 e' idx2 he⟩
  | .While c b, idx, f, _, h => by
    simp only [FStmt.ofCrepAt] at h
    cases hc : FExp.ofCrep c with
    | none => simp [hc] at h
    | some c' =>
      cases hbr : FStmt.ofCrepAt bounds (idx + 1) b with
      | none => simp [hc, hbr] at h
      | some pb =>
        obtain ⟨b', idx1⟩ := pb; simp only [hc, hbr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨hb idx, FStmt.boundsWord_ofCrepAt bounds hb b (idx + 1) b' idx1 hbr⟩
  | .Dec _ _ _, _, _, _, h | .Store32 _ _, _, _, _, h | .StoreByte _ _, _, _, _, h
  | .StoreGlob _ _, _, _, _, h | .Break, _, _, _, h | .Continue, _, _, _, h
  | .Call _ _ _, _, _, _, h | .ExtCall _ _ _ _ _, _, _, _, h | .Raise _, _, _, _, h
  | .Return _, _, _, _, h | .ShMem _ _ _, _, _, _, h | .Tick, _, _, _, h => by
    simp [FStmt.ofCrepAt] at h

/-- **Soundness for a recognised program with tight per-loop bounds.** -/
theorem recognized_sound_with (prog : Crep.Prog) (cs : CrepState) (bounds : List Nat)
    (defaultBound : Nat) (p : FStmt) (base : Word) (sIn sOut : MSt)
    (hp : FStmt.ofCrepWith bounds defaultBound prog = some p)
    (hs : MSt.ofCrep cs = some (base, sIn)) (hwf : p.WF (layoutOf base sIn))
    (hb : p.BoundsWord) (hout : sOut.Shaped (layoutOf base sIn))
    (hfit : compileCost (layoutOf base sIn) p ≤ 2 ^ 24) (wit : TableAssignment)
    (hsat : Sat (compileDescriptor (layoutOf base sIn) p)
      (statementOf (layoutOf base sIn) p sIn sOut) wit) :
    Crep.evaluate prog cs = .ok (none, sOut.toCrep cs base) := by
  have h := compile_sound (layoutOf base sIn) cs p sIn sOut hwf hb ⟨rfl, rfl⟩ hout hfit wit hsat
  rwa [FStmt.toCrep_ofCrepWith bounds defaultBound prog p hp,
    show (layoutOf base sIn).base = base from rfl, MSt.toCrep_ofCrep hs] at h

/-- **Per-loop tight completeness for a recognised program.** -/
theorem recognized_complete_with (prog : Crep.Prog) (cs cs' : CrepState) (bounds : List Nat)
    (defaultBound : Nat) (p : FStmt) (base : Word) (sIn : MSt)
    (hp : FStmt.ofCrepWith bounds defaultBound prog = some p)
    (hs : MSt.ofCrep cs = some (base, sIn)) (hwf : p.WF (layoutOf base sIn))
    (hb : p.BoundsWord) (hfitExec : p.FitsExec (layoutOf base sIn) (accepted sIn))
    (hfit : compileCost (layoutOf base sIn) p ≤ 2 ^ 24)
    (h : Crep.evaluate prog cs = .ok (none, cs')) :
    ∃ sOut : MSt, sOut.Shaped (layoutOf base sIn) ∧ cs' = sOut.toCrep cs base ∧
      Sat (compileDescriptor (layoutOf base sIn) p) (statementOf (layoutOf base sIn) p sIn sOut)
        (Dsig.Compiler.RegionDescriptor.regionWitness (fragRegion (layoutOf base sIn) p)
          (inputWords (layoutOf base sIn) sIn)) := by
  have h' : Crep.evaluate p.toCrep (sIn.toCrep cs (layoutOf base sIn).base) = .ok (none, cs') := by
    rw [FStmt.toCrep_ofCrepWith bounds defaultBound prog p hp,
      show (layoutOf base sIn).base = base from rfl, MSt.toCrep_ofCrep hs]
    exact h
  exact compile_complete_tight (layoutOf base sIn) cs p sIn hwf hb ⟨rfl, rfl⟩ hfitExec hfit cs' h'

/-! ### Concrete nested-loop and sequential-loop cost win (`O(b1 * b2)` / `O(b1 + b2)` vs `O(clock^depth)`) -/

/-- Nested loop: `while x0 < 3 { x1 := 0; while x1 < 2 { x2 := x2 + 1; x1 := x1 + 1 }; x0 := x0 + 1 }`. -/
def nestedLoopCrep : Crep.Prog :=
  .While (.Cmp .Lower (.Var 0) (.Const 3#64))
    (.Seq (.Assign 1 (.Const 0#64))
      (.Seq (.While (.Cmp .Lower (.Var 1) (.Const 2#64))
          (.Seq (.Assign 2 (.Op .Add [.Var 2, .Const 1#64]))
            (.Assign 1 (.Op .Add [.Var 1, .Const 1#64]))))
        (.Assign 0 (.Op .Add [.Var 0, .Const 1#64]))))

/-- Sequential loops: `while x0 < 3 { x0 := x0 + 1 }; while x1 < 2 { x1 := x1 + 1 }`. -/
def seqLoopCrep : Crep.Prog :=
  .Seq (.While (.Cmp .Lower (.Var 0) (.Const 3#64)) (.Assign 0 (.Op .Add [.Var 0, .Const 1#64])))
    (.While (.Cmp .Lower (.Var 1) (.Const 2#64)) (.Assign 1 (.Op .Add [.Var 1, .Const 1#64])))

/-- **Nested loop cost win.** With `clock = 50`, stamping `clock` on both loops gives `50 * 50 = 2500`
inner iterations (`O(clock^2)`), whereas per-loop bounds `[3, 2]` give `3 * 2 = 6` inner iterations
(`O(b1 * b2)` — over 100x fewer rows!) and still fit the concrete run (`FitsExec`). -/
theorem nested_loop_per_bound_win :
    ∃ pTight pUniform : FStmt,
      FStmt.ofCrepWith [3, 2] 50 nestedLoopCrep = some pTight ∧
      FStmt.ofCrep 50 nestedLoopCrep = some pUniform ∧
      pTight.FitsExec ⟨3, 0, 0#64⟩ ⟨[0#64, 0#64, 0#64], [], 50#64, true⟩ ∧
      100 * compileCost ⟨3, 0, 0#64⟩ pTight < compileCost ⟨3, 0, 0#64⟩ pUniform := by
  refine ⟨_, _, rfl, rfl, ?_, by decide +kernel⟩
  -- 3 outer iterations × 2 inner iterations: unfold `FitsExec` finitely.
  simp [FStmt.FitsExec, FitsLoop, FExp.eval, mexec, mloop, wordCmp, binopW, boolWord]

/-- **Sequential loop cost win.** With `clock = 50`, uniform bounds give `50 + 50 = 100` copies,
whereas per-loop bounds `[3, 2]` give `3 + 2 = 5` copies (over 10x fewer rows!) and satisfy `FitsExec`. -/
theorem seq_loop_per_bound_win :
    ∃ pTight pUniform : FStmt,
      FStmt.ofCrepWith [3, 2] 50 seqLoopCrep = some pTight ∧
      FStmt.ofCrep 50 seqLoopCrep = some pUniform ∧
      pTight.FitsExec ⟨2, 0, 0#64⟩ ⟨[0#64, 0#64], [], 50#64, true⟩ ∧
      10 * compileCost ⟨2, 0, 0#64⟩ pTight < compileCost ⟨2, 0, 0#64⟩ pUniform := by
  refine ⟨_, _, rfl, rfl, ?_, by decide +kernel⟩
  simp [FStmt.FitsExec, FitsLoop, FExp.eval, mexec, mloop, wordCmp, binopW, boolWord]

end PanZk.Compile
