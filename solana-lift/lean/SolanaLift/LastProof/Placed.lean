-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Whole
import SolanaLift.LastProof.GenLogic

/-!
# `SolanaLift.LastProof.Placed` — every step of the main program calls the function it means

`main_facts` takes as a premise that each step of `mainG` that calls a function of the program's own finds there the function it means
(`Step.Placed`): a sum-check's round finds `roundF` of its degree, the shift finds `shiftF`, the rows of round `i` find `queriesF` of the very
arguments the step has, and a part of the check made a function of its own (`inFunction`) finds its steps' code, which are none of them
parts. `mainSteps_placed` proves it for every plan, every circuit's commitment and either kind of program, from how `mainG` makes its steps.

The argument is an invariant of the builds (`OuterL`): every step made so far is one of those kinds with its function's number (`Step.Good`),
the rows' steps made so far are of rounds `0, 1, …` in order, and the functions they mean are the list of them `openingG` keeps. Every piece
of the generator keeps it (`KeepsG`): the pieces that make steps of the plain kinds (`Step.Plain`) keep any invariant that only asks of
those steps that they be plain and of the builds' other fields nothing (`Stable`); `inFunction` keeps it where its body keeps the plain
invariant of a function's body (`Inner`); and `openingG`'s loop takes it one round further at each turn (`openingG_holds`). The kernel
does not evaluate `mainG`'s steps in reasonable room: they are pushed onto an array one by one, and it reads such an array back in time
and memory quadratic in its length.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## What a step asks of the functions -/

/-- A step of the kinds that are neither a function of its own nor the rows of a round, whose function, where it is not one of the
program's fixed ones, is the one it means: a round of the degree it is called with, and the shift. -/
def Step.Plain (p : Plan) : Step → Prop
  | .round f deg .. => (f = fRound2 ∧ deg = 2) ∨ (f = fRound4 ∧ deg = 4) ∨ (f = fRound6 ∧ deg = 6) ∨ (f = fRound5 p ∧ deg = 5) ∨
      (f = fRoundW p ∧ deg = p.nch + 1)
  | .shift f .. => f = fShift p
  | .queries .. => False
  | .part .. => False
  | _ => True

/-- A step of the main program, where the functions of the parts so far are `P`, the first of them function `A`. -/
def Step.Good (p : Plan) (P : List Code) (A : Nat) : Step → Prop
  | .queries f i .. => f = fQueries + i
  | .part f body => A ≤ f ∧ P[f - A]? = some (.all (body.map Step.code)) ∧ ∀ x ∈ body, x.Plain p
  | st => st.Plain p

/-- The rows' steps, in order: the round each reads and the function it means. -/
def qsOf (p : Plan) (l : List Step) : List (Nat × Code) :=
  l.filterMap fun
    | .queries _ i cap at_ final w second => some (i, queriesF p i cap at_ final w second)
    | _ => none

/-- **The invariant of the main program's builds**: its steps are good, its rows' steps are of rounds `0, 1, …` in order and mean the
functions `F`, `n` of them, and its parts begin at `fParts p`. -/
structure OuterL (p : Plan) (F : List Code) (n : Nat) (b : Build) : Prop where
  good : ∀ st ∈ b.steps.toList, st.Good p b.parts.toList b.partsAt
  order : ∀ j (x : Nat × Code), (qsOf p b.steps.toList)[j]? = some x → x.1 = j
  codes : (qsOf p b.steps.toList).map Prod.snd = F
  len : F.length = n
  at_ : b.partsAt = fParts p
  parts : ∀ c ∈ b.parts.toList, ∃ l : List Step, c = .all (l.map Step.code)

/-- The invariant of a part's builds: the parts are `P` from function `A`, and its steps are plain. -/
structure Inner (p : Plan) (P : List Code) (A : Nat) (b : Build) : Prop where
  parts : b.parts.toList = P
  at_ : b.partsAt = A
  plain : ∀ st ∈ b.steps.toList, st.Plain p

/-- An invariant that asks nothing of the builds but their steps and parts, and holds after a plain step. -/
structure Stable (p : Plan) (I : Build → Prop) : Prop where
  congr : ∀ b b' : Build, b'.steps = b.steps → b'.parts = b.parts → b'.partsAt = b.partsAt → I b → I b'
  push : ∀ (b : Build) (s : Step), s.Plain p → I b → I { b with steps := b.steps.push s }

/-- A piece of the generator keeps `I`. -/
structure KeepsG (I : Build → Prop) {α : Type} (g : Gen α) : Prop where
  run : ∀ b, I b → I (g.run b).2

/-- From a build where `I` holds, a piece of the generator returns what `Q` says of what it returns and of the build it leaves. -/
structure HoldsG {α : Type} (g : Gen α) (I : Build → Prop) (Q : α → Build → Prop) : Prop where
  run : ∀ b, I b → Q (g.run b).1 (g.run b).2

/-! ## The invariants are stable -/

section stable
variable {p : Plan}

theorem qsOf_append (l l' : List Step) : qsOf p (l ++ l') = qsOf p l ++ qsOf p l' := by
  simp only [qsOf, List.filterMap_append]

theorem plain_qs {s : Step} (h : s.Plain p) : qsOf p [s] = [] := by
  cases s <;> first | rfl | exact (h : False).elim

theorem plain_good {P : List Code} {A : Nat} {s : Step} (h : s.Plain p) : s.Good p P A := by
  cases s <;> first | exact h | exact (h : False).elim

theorem plain_part {s : Step} (h : s.Plain p) : s.isPart = false := by
  cases s <;> first | rfl | exact (h : False).elim

theorem good_append {P X : List Code} {A : Nat} {s : Step} (h : s.Good p P A) : s.Good p (P ++ X) A := by
  cases s
  case part f body =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, h3⟩
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp h2
    rw [List.getElem?_append_left hl]
    exact h2
  all_goals exact h

theorem toList_put (b : Build) (s : Step) : ({ b with steps := b.steps.push s } : Build).steps.toList = b.steps.toList ++ [s] :=
  Array.toList_push

theorem outer_stable (F : List Code) (n : Nat) : Stable p (OuterL p F n) where
  congr b b' hs hp ha h := ⟨by rw [hs, hp, ha]; exact h.good, by rw [hs]; exact h.order, by rw [hs]; exact h.codes, h.len,
    by rw [ha]; exact h.at_, by rw [hp]; exact h.parts⟩
  push b s hs h := by
    have e : qsOf p ({ b with steps := b.steps.push s } : Build).steps.toList = qsOf p b.steps.toList := by
      rw [toList_put, qsOf_append, plain_qs hs, List.append_nil]
    refine ⟨fun st hst => ?_, by rw [e]; exact h.order, by rw [e]; exact h.codes, h.len, h.at_, h.parts⟩
    rw [toList_put] at hst
    rcases List.mem_append.mp hst with h1 | h1
    · exact h.good st h1
    · rw [List.mem_singleton.mp h1]; exact plain_good hs

theorem inner_stable (P : List Code) (A : Nat) : Stable p (Inner p P A) where
  congr b b' hs hp ha h := ⟨by rw [hp]; exact h.parts, by rw [ha]; exact h.at_, by rw [hs]; exact h.plain⟩
  push b s hs h := ⟨h.parts, h.at_, fun st hst => by
    rw [toList_put] at hst
    rcases List.mem_append.mp hst with h1 | h1
    · exact h.plain st h1
    · rw [List.mem_singleton.mp h1]; exact hs⟩

/-- The rows' step of round `i` takes the invariant one round further. -/
theorem outer_queries {F : List Code} {i cap at_ final : Nat} {w : Places} {second : Option Second} {b : Build} (h : OuterL p F i b) :
    OuterL p (F ++ [queriesF p i cap at_ final w second]) (i + 1)
      { b with steps := b.steps.push (.queries (fQueries + i) i cap at_ final w second) } := by
  have e : qsOf p ({ b with steps := b.steps.push (.queries (fQueries + i) i cap at_ final w second) } : Build).steps.toList =
      qsOf p b.steps.toList ++ [(i, queriesF p i cap at_ final w second)] := by
    rw [toList_put, qsOf_append]; rfl
  have hl : (qsOf p b.steps.toList).length = i := by
    rw [← h.len, ← h.codes, List.length_map]
  refine ⟨fun st hst => ?_, fun j x hx => ?_, ?_, by rw [List.length_append, h.len]; rfl, h.at_, h.parts⟩
  · rw [toList_put] at hst
    rcases List.mem_append.mp hst with h1 | h1
    · exact h.good st h1
    · rw [List.mem_singleton.mp h1]; rfl
  · rw [e] at hx
    by_cases hj : j < (qsOf p b.steps.toList).length
    · rw [List.getElem?_append_left hj] at hx
      exact h.order j x hx
    · rw [List.getElem?_append_right (by omega)] at hx
      cases hk : j - (qsOf p b.steps.toList).length with
      | zero =>
        rw [hk] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        rw [← hx]
        show i = j
        omega
      | succ k => rw [hk] at hx; simp at hx
  · rw [e, List.map_append, h.codes]; rfl

end stable

/-! ## The rules of the generator -/

section rules
variable {p : Plan} {I : Build → Prop}

theorem keeps_pure {α : Type} {a : α} : KeepsG I (pure a : Gen α) := ⟨fun _ h => h⟩
theorem keeps_get : KeepsG I (get : Gen Build) := ⟨fun _ h => h⟩
theorem keeps_bind {α β : Type} {x : Gen α} {f : α → Gen β} (hx : KeepsG I x) (hf : ∀ a, KeepsG I (f a)) : KeepsG I (x >>= f) :=
  ⟨fun b h => (hf _).run _ (hx.run b h)⟩
theorem keeps_ite {α : Type} {c : Prop} [Decidable c] {x y : Gen α} (hx : KeepsG I x) (hy : KeepsG I y) :
    KeepsG I (if c then x else y) := by
  split
  · exact hx
  · exact hy
theorem keeps_room (S : Stable p I) {n : Nat} : KeepsG I (room n) := ⟨fun b h => S.congr b _ rfl rfl rfl h⟩
theorem keeps_put (S : Stable p I) {s : Step} (hs : s.Plain p) : KeepsG I (put s) := ⟨fun b h => S.push b s hs h⟩
theorem keeps_mark (S : Stable p I) : KeepsG I mark := by
  unfold mark
  exact keeps_bind keeps_get fun _ => keeps_ite (keeps_put S trivial) keeps_pure
theorem keeps_cutAt (S : Stable p I) {q : Plan} {c : Cut} : KeepsG I (cutAt q c) := by
  unfold cutAt
  exact keeps_ite ⟨fun b h => S.congr b _ rfl rfl rfl h⟩ keeps_pure

theorem keeps_forIn_list {β γ : Type} {l : List β} {init : γ} {f : β → γ → Gen (ForInStep γ)} (h : ∀ x r, KeepsG I (f x r)) :
    KeepsG I (forIn l init f) := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil]; exact keeps_pure
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine keeps_bind (h x init) fun r => ?_
    cases r with
    | done r => exact keeps_pure
    | yield r => exact ih

theorem keeps_forIn_range {γ : Type} {r : Std.Legacy.Range} {init : γ} {f : Nat → γ → Gen (ForInStep γ)} (h : ∀ i x, KeepsG I (f i x)) :
    KeepsG I (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact keeps_forIn_list h

theorem keeps_withRooms (S : Stable p I) {α : Type} {g : Gen α} (hg : KeepsG I g) : KeepsG I (withRooms g) :=
  ⟨fun b h => S.congr (g.run b).2 _ rfl rfl rfl (hg.run b h)⟩

theorem keeps_withRoomsAt (S : Stable p I) {α : Type} {at_ count : Nat} {g : Gen α} (hg : KeepsG I g) : KeepsG I (withRoomsAt at_ count g) := by
  refine ⟨fun b h => ?_⟩
  have h2 := hg.run _ (S.congr b { b with next := at_ } rfl rfl rfl h)
  unfold withRoomsAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases e : StateT.run g { b with next := at_ } with ⟨a, b'⟩
  rw [e] at h2
  dsimp only
  split
  · exact S.congr b' _ rfl rfl rfl h2
  · exact (keeps_withRooms S hg).run b h

/-- A part: where its body keeps the plain invariant of a part's body, the main program's invariant is kept. -/
theorem keeps_inFunction {α : Type} {F : List Code} {n : Nat} {g : Gen α} (hg : ∀ P A, KeepsG (Inner p P A) g) :
    KeepsG (OuterL p F n) (inFunction g) := by
  refine ⟨fun b h => ?_⟩
  have h2 := (hg b.parts.toList b.partsAt).run { b with steps := #[] } ⟨rfl, rfl, fun st hst => by simp at hst⟩
  suffices key : ∀ b2 : Build, Inner p b.parts.toList b.partsAt b2 → OuterL p F n { b2 with
      steps := b.steps.push (.part (b2.partsAt + b2.parts.size) b2.steps.toList),
      parts := b2.parts.push (.all (b2.steps.toList.map Step.code)) } from key _ h2
  intro b2 h2
  obtain ⟨hp, ha, hb⟩ := h2
  have e : qsOf p (b.steps.push (.part (b2.partsAt + b2.parts.size) b2.steps.toList)).toList = qsOf p b.steps.toList := by
    rw [Array.toList_push, qsOf_append, show qsOf p [Step.part (b2.partsAt + b2.parts.size) b2.steps.toList] = [] from rfl, List.append_nil]
  have hP : ∀ c ∈ (b2.parts.push (.all (b2.steps.toList.map Step.code))).toList, ∃ l : List Step, c = .all (l.map Step.code) := by
    intro c hc
    rw [Array.toList_push, hp] at hc
    rcases List.mem_append.mp hc with h1 | h1
    · exact h.parts c h1
    · exact ⟨_, List.mem_singleton.mp h1⟩
  refine ⟨fun st hst => ?_, by rw [e]; exact h.order, by rw [e]; exact h.codes, h.len, by rw [ha]; exact h.at_, hP⟩
  show st.Good p (b2.parts.push _).toList b2.partsAt
  rw [Array.toList_push, hp, ha]
  rw [Array.toList_push] at hst
  rcases List.mem_append.mp hst with h1 | h1
  · exact good_append (h.good st h1)
  · rw [List.mem_singleton.mp h1]
    have hs : b2.parts.size = b.parts.toList.length := by rw [← hp, Array.length_toList]
    refine ⟨by omega, ?_, hb⟩
    rw [hs, ha, Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

theorem holds_bind {α β : Type} {x : Gen α} {f : α → Gen β} {I : Build → Prop} {R : α → Build → Prop} {Q : β → Build → Prop}
    (hx : HoldsG x I R) (hf : ∀ a, HoldsG (f a) (R a) Q) : HoldsG (x >>= f) I Q := ⟨fun b h => (hf _).run _ (hx.run b h)⟩
theorem holds_keeps_bind {α β : Type} {x : Gen α} {f : α → Gen β} {I : Build → Prop} {Q : β → Build → Prop}
    (hx : KeepsG I x) (hf : ∀ a, HoldsG (f a) I Q) : HoldsG (x >>= f) I Q := ⟨fun b h => (hf _).run _ (hx.run b h)⟩
theorem holds_pure {α : Type} {a : α} {I : Build → Prop} {Q : α → Build → Prop} (h : ∀ b, I b → Q a b) : HoldsG (pure a : Gen α) I Q := ⟨h⟩
theorem holds_ite {α : Type} {c : Prop} [Decidable c] {x y : Gen α} {I : Build → Prop} {Q : α → Build → Prop} (hx : HoldsG x I Q)
    (hy : HoldsG y I Q) : HoldsG (if c then x else y) I Q := by
  split
  · exact hx
  · exact hy

theorem holds_put_queries {β : Type} {F : List Code} {i cap at_ final : Nat} {w : Places} {second : Option Second} {f : Unit → Gen β}
    {Q : β → Build → Prop} (hf : HoldsG (f ()) (OuterL p (F ++ [queriesF p i cap at_ final w second]) (i + 1)) Q) :
    HoldsG (put (.queries (fQueries + i) i cap at_ final w second) >>= f) (OuterL p F i) Q :=
  ⟨fun b h => hf.run _ (outer_queries h)⟩

theorem holds_forIn_range' {γ : Type} {f : Nat → γ → Gen (ForInStep γ)} {Inv : Nat → γ → Build → Prop}
    (hf : ∀ i r, HoldsG (f i r) (Inv i r) fun res b => ∃ r', res = .yield r' ∧ Inv (i + 1) r' b) :
    ∀ (m s : Nat) (init : γ), HoldsG (forIn (List.range' s m) init f) (Inv s init) fun r b => Inv (s + m) r b
  | 0, s, init => ⟨fun b h => by rw [List.range'_zero, List.forIn_nil]; exact h⟩
  | m + 1, s, init => ⟨fun b h => by
      rw [List.range'_succ, List.forIn_cons, run_bind]
      obtain ⟨r', e, h1⟩ := (hf s init).run b h
      have h2 := (holds_forIn_range' hf m (s + 1) r').run _ h1
      rw [show s + (m + 1) = s + 1 + m by omega, e]
      exact h2⟩

/-- `openingG`'s loop: each turn takes the invariant one round further. -/
theorem holds_forIn_queries {β γ : Type} {n : Nat} {init : List Code × γ} {f : Nat → List Code × γ → Gen (ForInStep (List Code × γ))}
    {g : List Code × γ → Gen β} {Q : β → Build → Prop}
    (hf : ∀ i r, HoldsG (f i r) (OuterL p r.1 i) fun res b => ∃ r', res = .yield r' ∧ OuterL p r'.1 (i + 1) b)
    (hg : ∀ r, HoldsG (g r) (OuterL p r.1 n) Q) : HoldsG (forIn [:n] init f >>= g) (OuterL p init.1 0) Q := by
  refine holds_bind (R := fun r b => OuterL p r.1 n b) ⟨fun b h => ?_⟩ hg
  rw [forIn_range_eq, Nat.sub_zero]
  have := (holds_forIn_range' (Inv := fun i r b => OuterL p r.1 i b) hf n 0 init).run b h
  rw [Nat.zero_add] at this
  exact this

end rules

/-! ## The pieces of the generator keep the invariants -/

/-! ## The tactics that follow the generator

`keeps S` proves `KeepsG I g`, where `S : Stable p I`, by `g`'s first piece: a bind, a choice, a loop or a `match` by their rules, a step by
`keeps_put` and that it is plain, a part by `keeps_inFunction` and the inner invariant, and any other function `X` of the generator by the
rule `keeps_X`. `holds` proves `HoldsG g (OuterL p F n) Q` the same way, with the rules of the opening, its loop and its rows' steps, and
every other first piece of a bind by `keeps`. -/

/-- The piece of the generator a goal is about. -/
def genOf (t : Lean.Expr) : Option Lean.Expr :=
  if t.isAppOfArity ``KeepsG 3 then some t.appArg!.headBeta
  else if t.isAppOfArity ``HoldsG 4 then some (t.getArg! 1).headBeta
  else none

open Lean Meta Elab Tactic in
/-- A goal whose piece is a `match`: reduced where its discriminant is a constructor, split by cases where it is a variable, else by
`split`. -/
def genMatch (t x : Expr) : TacticM Unit := do
  let g ← getMainGoal
  match ← reduceMatcher? x with
  | .reduced x' =>
    let i := if t.isAppOfArity ``KeepsG 3 then 2 else 1
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! i x'.headBeta))
    replaceMainGoal [g']
  | _ =>
    let some info ← getMatcherInfo? x.getAppFn.constName! | throwError "genMatch: not a match"
    let ds := (x.getAppArgs.extract (info.numParams + 1) (info.numParams + 1 + info.numDiscrs))
    if ds.size == 1 && ds[0]!.isFVar then
      let rs ← g.cases ds[0]!.fvarId!
      replaceMainGoal (rs.map (·.mvarId)).toList
    else evalTactic (← `(tactic| split))

/-- A step is plain. -/
macro "plain_step" : tactic => `(tactic| first
  | trivial
  | rfl
  | exact Or.inl ⟨rfl, rfl⟩
  | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

syntax "keeps " term : tactic
syntax "keeps_step " term : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| keeps_step $S) => do
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    if t.isForall then evalTactic (← `(tactic| intro _)); return
    let some x := genOf t | throwError "keeps_step: not a goal about the generator{indentExpr t}"
    let .const n _ := x.getAppFn | throwError "keeps_step: no rule for{indentExpr x}"
    if n == ``Bind.bind then evalTactic (← `(tactic| apply keeps_bind))
    else if n == ``Pure.pure then evalTactic (← `(tactic| exact keeps_pure))
    else if n == ``ite then evalTactic (← `(tactic| apply keeps_ite))
    else if n == ``ForIn.forIn then
      if (x.getArg! 1).isConstOf ``Std.Legacy.Range then evalTactic (← `(tactic| apply keeps_forIn_range))
      else evalTactic (← `(tactic| apply keeps_forIn_list))
    else if n == ``MonadState.get || n == ``MonadStateOf.get then evalTactic (← `(tactic| exact keeps_get))
    else if n == ``put then evalTactic (← `(tactic| (apply keeps_put $S; plain_step)))
    else if n == ``roundsG then evalTactic (← `(tactic| (apply $(mkIdent `SolanaLift.LastProof.keeps_roundsG) $S; plain_step)))
    else if n == ``inFunction then evalTactic (← `(tactic| (apply keeps_inFunction; intro P A; keeps (inner_stable P A))))
    else if (← isMatcher n) then genMatch t x
    else
      let last := match n with | .str _ s => s | _ => ""
      let rule := `SolanaLift.LastProof ++ Name.mkSimple ("keeps_" ++ last)
      unless (← getEnv).contains rule do throwError "keeps_step: no rule {rule} for{indentExpr x}"
      evalTactic (← `(tactic| apply $(mkIdent rule) $S))

macro_rules
  | `(tactic| keeps $S) => `(tactic| repeat' keeps_step $S)

section pieces
variable {p : Plan} {I : Build → Prop} (S : Stable p I)
include S

theorem keeps_mulTo {d a b : Nat} : KeepsG I (mulTo d a b) := by unfold mulTo; keeps S
theorem keeps_addTo {d a b : Nat} : KeepsG I (addTo d a b) := by unfold addTo; keeps S
theorem keeps_subTo {d a b : Nat} : KeepsG I (subTo d a b) := by unfold subTo; keeps S
theorem keeps_mulAddTo {d a b : Nat} : KeepsG I (mulAddTo d a b) := by unfold mulAddTo; keeps S
theorem keeps_copyTo {d a : Nat} : KeepsG I (copyTo d a) := by unfold copyTo; keeps S
theorem keeps_same {a b : Nat} : KeepsG I (same a b) := by unfold same; keeps S
theorem keeps_take {a len : Nat} : KeepsG I (take a len) := by unfold take; keeps S
theorem keeps_canonical {a count : Nat} : KeepsG I (canonical a count) := by unfold canonical; keeps S
theorem keeps_challengeTo {d : Nat} : KeepsG I (challengeTo d) := by unfold challengeTo; keeps S
theorem keeps_drawTo {d : Nat} : KeepsG I (drawTo d) := by unfold drawTo; keeps S
theorem keeps_constant {v : Nat} : KeepsG I (constant v) := by unfold constant; keeps S
theorem keeps_fMulNew {a b : Nat} : KeepsG I (fMulNew a b) := by unfold fMulNew; keeps S
theorem keeps_fAddNew {a b : Nat} : KeepsG I (fAddNew a b) := by unfold fAddNew; keeps S
theorem keeps_fSubNew {a b : Nat} : KeepsG I (fSubNew a b) := by unfold fSubNew; keeps S
theorem keeps_roundsG {f at_ rounds count claim z : Nat} (h : (Step.round f count 0 0 0).Plain p) :
    KeepsG I (roundsG f at_ rounds count claim z) := by
  unfold roundsG
  keeps S
  all_goals exact h
theorem keeps_eqOf {one a b count : Nat} : KeepsG I (eqOf one a b count) := by unfold eqOf; keeps S
theorem keeps_eqPowersExt {one z xb count : Nat} : KeepsG I (eqPowersExt one z xb count) := by unfold eqPowersExt; keeps S
theorem keeps_combineTo {d gamma : Nat} {values : List Nat} : KeepsG I (combineTo d gamma values) := by unfold combineTo; keeps S
theorem keeps_eqTableNew {x count : Nat} : KeepsG I (eqTableNew x count) := by unfold eqTableNew; keeps S
theorem keeps_comb3New {b128 b256 x0 x1 x2 : Nat} : KeepsG I (comb3New b128 b256 x0 x1 x2) := by unfold comb3New; keeps S
theorem keeps_xorNew {x y : Nat} : KeepsG I (xorNew x y) := by unfold xorNew; keeps S
theorem keeps_chiNew {b0 b1 b2 : Nat} : KeepsG I (chiNew b0 b1 b2) := by unfold chiNew; keeps S
theorem keeps_dotNew {a b count : Nat} : KeepsG I (dotNew a b count) := by unfold dotNew; keeps S
theorem keeps_shiftTo {one naught f table amount count : Nat} : KeepsG I (shiftTo p one naught f table amount count) := by
  unfold shiftTo; keeps S
theorem keeps_shiftTableG {one naught count : Nat} {a : Nat → Option Nat} {b : Nat → Nat} : KeepsG I (shiftTableG one naught count a b) := by
  unfold shiftTableG
  try dsimp only
  keeps S
theorem keeps_hashPubsG {one zw zp : Nat} : KeepsG I (hashPubsG one zw zp) := by
  unfold hashPubsG
  try dsimp only
  keeps S
theorem keeps_hashFormG {one lam : Nat} {w v : Nat → Nat} : KeepsG I (hashFormG one lam w v) := by
  unfold hashFormG
  try dsimp only
  keeps S
theorem keeps_hashWeightsG {one naught gamma x xb blocks zh kappa : Nat} :
    KeepsG I (hashWeightsG p one naught gamma x xb blocks zh kappa) := by
  unfold hashWeightsG
  try dsimp only
  keeps S
theorem keeps_pairsG {one x n : Nat} : KeepsG I (pairsG one x n) := by unfold pairsG; keeps S
theorem keeps_startG {name : List UInt64} {len pr : Nat} : KeepsG I (startG p name len pr) := by
  unfold startG
  try dsimp only
  keeps S
theorem keeps_cellsG {s : Begun} {pr claim : Nat} : KeepsG I (cellsG p s pr claim) := by
  unfold cellsG
  try dsimp only
  keeps S
theorem keeps_closingG {s : Begun} {o : Opened} {xb weight claim : Nat} : KeepsG I (closingG p s o xb weight claim) := by
  unfold closingG
  try dsimp only
  keeps S

end pieces

syntax "holds_step" : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| holds_step) => do
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    if t.isForall then evalTactic (← `(tactic| intro _)); return
    let some x := genOf t | throwError "holds_step: not a goal about the generator{indentExpr t}"
    let .const n _ := x.getAppFn | throwError "holds_step: no rule for{indentExpr x}"
    if n == ``Bind.bind then
      let a := (x.getArg! 4).headBeta
      let an := a.getAppFn.constName?
      if an == some ``openingG then evalTactic (← `(tactic| refine holds_bind ($(mkIdent `SolanaLift.LastProof.openingG_holds) _ _ _ _ _) ?_))
      else if an == some ``put && (a.getArg! 0).getAppFn.constName? == some ``Step.queries then
        evalTactic (← `(tactic| refine holds_put_queries ?_))
      else if an == some ``ForIn.forIn && (a.getArg! 4).isAppOfArity ``Prod 2 &&
          ((a.getArg! 4).getArg! 0).isAppOf ``List && (((a.getArg! 4).getArg! 0).getArg! 0).isConstOf ``Code then
        evalTactic (← `(tactic| refine holds_forIn_queries ?_ ?_))
      else evalTactic (← `(tactic| refine holds_keeps_bind (by keeps (outer_stable _ _)) ?_))
    else if n == ``Pure.pure then
      evalTactic (← `(tactic| (refine holds_pure ?_; intro _ h; first | exact h | exact ⟨_, rfl, h⟩)))
    else if n == ``ite then evalTactic (← `(tactic| refine holds_ite ?_ ?_))
    else if (← isMatcher n) then genMatch t x
    else throwError "holds_step: no rule for{indentExpr x}"

open Lean Elab Tactic in
/-- `holds`: `holds_step` on every goal until none is left; a goal it has no rule for is left as it is. -/
elab "holds" : tactic => do
  let mut stuck : List MVarId := []
  repeat
    match ← getGoals with
    | [] => break
    | g :: rest =>
      let ok ← try evalTactic (← `(tactic| holds_step)); pure true catch _ => pure false
      unless ok do
        stuck := g :: stuck
        setGoals rest
  setGoals stuck.reverse

set_option maxHeartbeats 4000000 in
/-- **The opening**: from a build with no rows' steps, it makes one for each round, in order, and returns the functions they mean. -/
theorem openingG_holds (p : Plan) (pr cap0 capAt claim : Nat) :
    HoldsG (openingG p pr cap0 capAt claim) (OuterL p [] 0) fun o b => OuterL p o.queries p.rounds.length b := by
  unfold openingG
  dsimp only
  holds

set_option maxHeartbeats 4000000 in
/-- **The main program's steps**: from the first build, the invariant, with the functions of the rows' steps those `mainG` returns. -/
theorem mainG_holds (p : Plan) (name : List UInt64) (capAt : Nat) :
    HoldsG (mainG p name capAt) (OuterL p [] 0) fun r b => OuterL p r.1 p.rounds.length b := by
  unfold mainG
  dsimp only
  holds

theorem built_outer (p : Plan) (cap : ByteArray) (marks : Bool) :
    OuterL p (built p cap marks).1.1 p.rounds.length (built p cap marks).2 := by
  have h0 : OuterL p [] 0 { marks, partsAt := fParts p } :=
    ⟨fun _ h => by simp at h, fun _ _ h => by simp [qsOf] at h, rfl, rfl, rfl, fun _ h => by simp at h⟩
  unfold built
  exact (mainG_holds p (circuitName p cap) rootTable.size).run { marks, partsAt := fParts p } h0

/-! ## Where the functions are -/

/-- The program's fixed functions after the main one. -/
def fixedFns (ends : Nat) : List Code :=
  [productF false, addF, subF, dotBaseF, dotExtF fMulAdd, canonF, tableF true fMul fSub, tableF false fMul fSub, hornerBaseF,
    eqPowersF fMul (.ofNat ends), takeF, nextF, challengeF, pathF, roundF 3, roundF 2, wordF, rootPowerF, productF true, roundF 6, mergeF,
    roundF 4]

theorem fixedFns_length (e : Nat) : (fixedFns e).length = 22 := rfl

/-- **The functions after the main one**, which are the same whether the check is in one call or in several. -/
theorem verifier_tail (p : Plan) (cap : ByteArray) (marks : Bool) :
    (verifier p cap marks).functions.tail = fixedFns (built p cap marks).1.2 ++ (built p cap marks).1.1 ++
      [roundF (p.nch + 1), roundF 5, shiftF] ++ (built p cap marks).2.parts.toList := by
  unfold built
  dsimp only [verifier]
  generalize (mainG p (circuitName p cap) rootTable.size).run { marks, partsAt := fParts p } = R
  obtain ⟨⟨qs, ends⟩, b⟩ := R
  rfl

section at_
variable {fs qs parts : List Code} {e : Nat}

theorem at_succ (k : Nat) : fs[k + 1]? = fs.tail[k]? := by rw [List.getElem?_tail]

theorem tail_fixed {suf : List Code} (hT : fs.tail = fixedFns e ++ qs ++ suf ++ parts) {k : Nat} (hk : k < 22) :
    fs[k + 1]? = (fixedFns e)[k]? := by
  rw [at_succ, hT, List.getElem?_append_left (by simp only [List.length_append, fixedFns_length]; omega), List.getElem?_append_left (by simp only [List.length_append, fixedFns_length]; omega),
    List.getElem?_append_left (by simp only [List.length_append, fixedFns_length]; omega)]

theorem tail_qs {suf : List Code} (hT : fs.tail = fixedFns e ++ qs ++ suf ++ parts) {i : Nat} (hi : i < qs.length) :
    fs[fQueries + i]? = qs[i]? := by
  rw [show fQueries + i = (22 + i) + 1 by unfold fQueries; omega, at_succ, hT, List.getElem?_append_left (by simp only [List.length_append, fixedFns_length]; omega),
    List.getElem?_append_left (by simp only [List.length_append, fixedFns_length]; omega), List.getElem?_append_right (by simp only [List.length_append, fixedFns_length]; omega),
    show 22 + i - (fixedFns e).length = i by simp only [fixedFns_length]; omega]

theorem tail_suf {suf : List Code} (hT : fs.tail = fixedFns e ++ qs ++ suf ++ parts) {j : Nat} (hj : j < suf.length) :
    fs[fQueries + qs.length + j]? = suf[j]? := by
  rw [show fQueries + qs.length + j = (22 + qs.length + j) + 1 by unfold fQueries; omega, at_succ, hT,
    List.getElem?_append_left (by simp only [List.length_append, fixedFns_length]; omega), List.getElem?_append_right (by simp only [List.length_append, fixedFns_length]; omega),
    show 22 + qs.length + j - (fixedFns e ++ qs).length = j by simp only [List.length_append, fixedFns_length]; omega]

theorem tail_parts {suf : List Code} (hT : fs.tail = fixedFns e ++ qs ++ suf ++ parts) (hs : suf.length = 3) {j : Nat} :
    fs[fQueries + qs.length + 3 + j]? = parts[j]? := by
  rw [show fQueries + qs.length + 3 + j = (22 + qs.length + 3 + j) + 1 by unfold fQueries; omega, at_succ, hT,
    List.getElem?_append_right (by simp only [List.length_append, fixedFns_length, hs]; omega),
    show 22 + qs.length + 3 + j - (fixedFns e ++ qs ++ suf).length = j by simp only [List.length_append, fixedFns_length, hs]; omega]

end at_

/-- A plain step is placed. -/
theorem placed_plain {p : Plan} {E : Env} (hE : E.p = p) {fs qs parts : List Code} {e : Nat}
    (hT : fs.tail = fixedFns e ++ qs ++ [roundF (p.nch + 1), roundF 5, shiftF] ++ parts) (hL : qs.length = p.rounds.length) {st : Step}
    (h : st.Plain p) : st.Placed E fs := by
  have hw : fRoundW p = fQueries + qs.length + 0 := by unfold fRoundW; rw [hL]; rfl
  cases st
  case round f deg claim cs z =>
    show fs[f]? = some (roundF deg)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact tail_fixed hT (k := 15) (by decide)
    · exact tail_fixed hT (k := 21) (by decide)
    · exact tail_fixed hT (k := 19) (by decide)
    · rw [show fRound5 p = fQueries + qs.length + 1 by unfold fRound5; rw [hw], tail_suf hT (j := 1) (by simp)]; rfl
    · rw [hw, tail_suf hT (j := 0) (by simp)]; rfl
  case shift f d t amount count =>
    show fs[f]? = some shiftF
    rw [h, show fShift p = fQueries + qs.length + 2 by unfold fShift; rw [hw], tail_suf hT (j := 2) (by simp)]; rfl
  all_goals first | trivial | exact (h : False).elim

/-- **Every step of the main program calls the function it means**, and a part's steps are plain: for every plan, every circuit's commitment
and either kind of program. These are `main_facts`'s premises `hp`. -/
theorem mainSteps_placed (p : Plan) (cap : ByteArray) (marks : Bool) :
    ∀ st ∈ mainSteps p cap marks, st.Placed (envOf p cap marks) (verifier p cap marks).functions ∧
      ∀ f body, st = .part f body → ∀ b ∈ body, b.isPart = false ∧ b.Placed (envOf p cap marks) (verifier p cap marks).functions := by
  have O := built_outer p cap marks
  have T := verifier_tail p cap marks
  have hE : (envOf p cap marks).p = p := rfl
  unfold mainSteps
  generalize envOf p cap marks = E at hE ⊢
  generalize (verifier p cap marks).functions = fs at T ⊢
  generalize built p cap marks = R at O T ⊢
  obtain ⟨⟨qs, ends⟩, b⟩ := R
  obtain ⟨hg, ho, hc, hl, ha, -⟩ := O
  dsimp only at hg ho hc hl ha T ⊢
  intro st hst
  have G := hg st hst
  cases st
  case queries f i cap' at_ final w second =>
    refine ⟨?_, fun _ _ h => by cases h⟩
    show fs[f]? = some (queriesF E.p i cap' at_ final w second)
    have hm : (i, queriesF p i cap' at_ final w second) ∈ qsOf p b.steps.toList :=
      List.mem_filterMap.mpr ⟨_, hst, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    have hij : i = j := ho j _ hj
    subst hij
    have hq : qs[i]? = some (queriesF p i cap' at_ final w second) := by rw [← hc, List.getElem?_map, hj]; rfl
    rw [G, hE, tail_qs T (List.getElem?_eq_some_iff.mp hq).1, hq]
  case part f body =>
    obtain ⟨h1, h2, h3⟩ := G
    refine ⟨?_, fun f' body' e x hx => ?_⟩
    · show fs[f]? = some (.all (body.map Step.code))
      rw [ha] at h1 h2
      have : f = fQueries + qs.length + 3 + (f - fParts p) := by simp only [fParts, fRoundW] at h1 ⊢; omega
      rw [this, tail_parts T rfl]
      exact h2
    · cases e
      exact ⟨plain_part (h3 x hx), placed_plain hE T hl (h3 x hx)⟩
  all_goals exact ⟨placed_plain hE T hl G, fun _ _ h => by cases h⟩

#assert_std_axioms SolanaLift.LastProof.mainSteps_placed SolanaLift.LastProof.verifier_tail

end SolanaLift.LastProof
