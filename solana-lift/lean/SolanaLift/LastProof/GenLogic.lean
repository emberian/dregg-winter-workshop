-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Values
import SolanaLift.LastProof.Wired
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.GenLogic` — what a piece of `mainG` adds to the build, and what its steps do over the values

`mainG` is a program of `Gen := StateM Build`; its steps are `b.steps` of the build it ends with, and what is proved of the check is
proved of `runV` over them. Two tools take a piece of `mainG` to what its steps do.

**What a piece makes** (`Makes m g N a L k`): from every build whose next room is at `N` (and whose `marks` is `m`), `g` returns `a`,
appends the steps `L`, takes `k` rooms of one element from `N` on, and changes nothing else (`Grown`). The rules follow the code:
`makes_put`, `makes_room`, `makes_pure`, `makes_bind0` (a piece that takes no room, then the rest), `makes_bind` (one that takes `k`
rooms: the rest starts at `N + 24 k`), `makes_ite_pos`/`makes_ite_neg`, `makes_mark`, `makes_forIn_list` and `makes_forIn_range`
(a loop whose body takes the same number of rooms each time), and `makes_congr` to state the list and the rooms as one likes. Straight
code is a chain of these, and the list it makes is read off by `rfl` or `simp`.

**Weakest preconditions** (`wpG g Q b`: `Q` of what `g` returns and of the build it leaves), for the pieces that are not as regular:
`wpG_bind`, `wpG_put`, `wpG_room`, `wpG_mark`, `wpG_cutAt`, `wpG_ite`, `wpG_withRooms`, `wpG_withRoomsAt`, `wpG_inFunction` (one
`.part` whose body is what the function added: over the values it is `runS (Step.val1 E I)` of that body, `val_part`), and the loops with
an invariant (`wpG_forIn_list`, `wpG_forIn_range`). `Makes.wpG` joins the two.

**The values.** `runS sv` runs steps by a step function: `Step.val E I` at the top of the program (`runV`), `Step.val1 E I` inside a
function of its own; a lemma about steps that are no function of their own holds of both (`FlatSV`). Over `VSt`, `need` and `fact` only
add to `ok` and `facts`, and an element `put` at `d` keeps those whose bytes it does not meet (`VSt.put_far`). `ok` and `facts` only ever
lose (`runS_ok`, `runS_facts`), so what a prefix of the program found is found by the whole.
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## The steps over the values, by a step function -/

/-- The steps one after another over the values, each by `sv`. -/
def runS (sv : Step → VSt → VSt) (l : List Step) (σ : VSt) : VSt := l.foldl (fun σ st => sv st σ) σ

@[simp] theorem runS_nil (sv : Step → VSt → VSt) (σ : VSt) : runS sv [] σ = σ := rfl
@[simp] theorem runS_cons (sv : Step → VSt → VSt) (s : Step) (l : List Step) (σ : VSt) :
    runS sv (s :: l) σ = runS sv l (sv s σ) := rfl
theorem runS_append (sv : Step → VSt → VSt) (l l' : List Step) (σ : VSt) : runS sv (l ++ l') σ = runS sv l' (runS sv l σ) :=
  List.foldl_append

theorem runV_eq (E : Env) (I : Bytes) (l : List Step) (σ : VSt) : runV E I l σ = runS (Step.val E I) l σ := rfl

/-- `sv` is `Step.val1` on every step that is no function of its own: `Step.val` and `Step.val1` both are. -/
def FlatSV (E : Env) (I : Bytes) (sv : Step → VSt → VSt) : Prop := ∀ st σ, st.isPart = false → sv st σ = Step.val1 E I st σ

theorem flat_val (E : Env) (I : Bytes) : FlatSV E I (Step.val E I) := by
  intro st σ h
  cases st with
  | part => simp [Step.isPart] at h
  | _ => rfl

theorem flat_val1 (E : Env) (I : Bytes) : FlatSV E I (Step.val1 E I) := fun _ _ _ => rfl

/-- A function of its own, over the values: its body, each step by `Step.val1`. -/
theorem val_part (E : Env) (I : Bytes) (f : Nat) (body : List Step) (σ : VSt) :
    Step.val E I (.part f body) σ = runS (Step.val1 E I) body σ := rfl

theorem runS_flat {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (h : FlatSV E I sv) (s : Step) (l : List Step) (σ : VSt)
    (hs : s.isPart = false) : runS sv (s :: l) σ = runS sv l (Step.val1 E I s σ) := by
  rw [runS_cons, h s σ hs]

/-! ## The algebra of the values -/

namespace VSt

variable (σ : VSt)

@[simp] theorem need_elts (p : Prop) : (σ.need p).elts = σ.elts := rfl
@[simp] theorem need_wds (p : Prop) : (σ.need p).wds = σ.wds := rfl
@[simp] theorem need_dig (p : Prop) : (σ.need p).dig = σ.dig := rfl
@[simp] theorem need_pool (p : Prop) : (σ.need p).pool = σ.pool := rfl
@[simp] theorem need_ok (p : Prop) : (σ.need p).ok = (σ.ok ∧ p) := rfl
@[simp] theorem need_facts (p : Prop) : (σ.need p).facts = σ.facts := rfl

@[simp] theorem fact_elts (p : Prop) : (σ.fact p).elts = σ.elts := rfl
@[simp] theorem fact_wds (p : Prop) : (σ.fact p).wds = σ.wds := rfl
@[simp] theorem fact_dig (p : Prop) : (σ.fact p).dig = σ.dig := rfl
@[simp] theorem fact_pool (p : Prop) : (σ.fact p).pool = σ.pool := rfl
@[simp] theorem fact_ok (p : Prop) : (σ.fact p).ok = σ.ok := rfl
@[simp] theorem fact_facts (p : Prop) : (σ.fact p).facts = (σ.facts ∧ p) := rfl

@[simp] theorem put_dig (d : Nat) (v : Ext) : (σ.put d v).dig = σ.dig := rfl
@[simp] theorem put_pool (d : Nat) (v : Ext) : (σ.put d v).pool = σ.pool := rfl
@[simp] theorem put_ok (d : Nat) (v : Ext) : (σ.put d v).ok = σ.ok := rfl
@[simp] theorem put_facts (d : Nat) (v : Ext) : (σ.put d v).facts = σ.facts := rfl

@[simp] theorem putMany_dig (t n : Nat) (f : Nat → Ext) : (σ.putMany t n f).dig = σ.dig := rfl
@[simp] theorem putMany_pool (t n : Nat) (f : Nat → Ext) : (σ.putMany t n f).pool = σ.pool := rfl
@[simp] theorem putMany_ok (t n : Nat) (f : Nat → Ext) : (σ.putMany t n f).ok = σ.ok := rfl
@[simp] theorem putMany_facts (t n : Nat) (f : Nat → Ext) : (σ.putMany t n f).facts = σ.facts := rfl

@[simp] theorem clear_dig (a n : Nat) : (σ.clear a n).dig = σ.dig := rfl
@[simp] theorem clear_pool (a n : Nat) : (σ.clear a n).pool = σ.pool := rfl
@[simp] theorem clear_ok (a n : Nat) : (σ.clear a n).ok = σ.ok := rfl
@[simp] theorem clear_facts (a n : Nat) : (σ.clear a n).facts = σ.facts := rfl

@[simp] theorem putWords_dig (t n : Nat) (f : Nat → Nat) : (σ.putWords t n f).dig = σ.dig := rfl
@[simp] theorem putWords_pool (t n : Nat) (f : Nat → Nat) : (σ.putWords t n f).pool = σ.pool := rfl
@[simp] theorem putWords_ok (t n : Nat) (f : Nat → Nat) : (σ.putWords t n f).ok = σ.ok := rfl
@[simp] theorem putWords_facts (t n : Nat) (f : Nat → Nat) : (σ.putWords t n f).facts = σ.facts := rfl

@[simp] theorem known_dig (I : Bytes) (a n : Nat) : (σ.known I a n).dig = σ.dig := rfl
@[simp] theorem known_pool (I : Bytes) (a n : Nat) : (σ.known I a n).pool = σ.pool := rfl
@[simp] theorem known_ok (I : Bytes) (a n : Nat) : (σ.known I a n).ok = σ.ok := rfl
@[simp] theorem known_facts (I : Bytes) (a n : Nat) : (σ.known I a n).facts = σ.facts := rfl
@[simp] theorem known_wds (I : Bytes) (a n : Nat) : (σ.known I a n).wds = σ.wds := rfl

/-- The element put is there. -/
theorem put_self (d : Nat) (v : Ext) : (σ.put d v).elts d = some v := by simp [put]

/-- An element whose bytes the one put does not meet is kept. -/
theorem put_far {d x : Nat} (v : Ext) (h : x + 24 ≤ d ∨ d + 24 ≤ x) : (σ.put d v).elts x = σ.elts x := by
  have hx : x ≠ d := by omega
  have hs : SepN x d := h
  simp only [put, if_neg hx, if_pos hs]

theorem known_in (I : Bytes) (a n x : Nat) (h1 : a ≤ x) (h2 : x < a + 24 * n) (h3 : (x - a) % 24 = 0) :
    (σ.known I a n).elts x = some (elt I x) := by
  simp only [known]
  rw [if_pos ⟨h1, h2, h3⟩]

theorem known_out (I : Bytes) (a n x : Nat) (h : x < a ∨ a + 24 * n ≤ x) : (σ.known I a n).elts x = σ.elts x := by
  simp only [known]
  rw [if_neg (by omega)]

theorem val_of {a : Nat} {v : Ext} (h : σ.elts a = some v) : σ.val a = v := by simp [val, h]
theorem has_of {a : Nat} {v : Ext} (h : σ.elts a = some v) : σ.has a := by simp [has, h]

end VSt

/-! ## What the checks found and what the steps needed only grow -/

theorem val1_ok (E : Env) (I : Bytes) (st : Step) (σ : VSt) (h : (Step.val1 E I st σ).ok) : σ.ok := by
  cases st <;> simp only [Step.val1, queriesVal, VSt.need_ok, VSt.fact_ok, VSt.put_ok, VSt.putMany_ok, VSt.putWords_ok,
    VSt.clear_ok, VSt.known_ok] at h <;> first | exact h | exact h.1 | exact h.1.1

theorem val1_facts (E : Env) (I : Bytes) (st : Step) (σ : VSt) (h : (Step.val1 E I st σ).facts) : σ.facts := by
  cases st <;> simp only [Step.val1, queriesVal, VSt.need_facts, VSt.fact_facts, VSt.put_facts, VSt.putMany_facts,
    VSt.putWords_facts, VSt.clear_facts, VSt.known_facts] at h <;> first | exact h | exact h.1 | exact h.1.1

theorem runS_ok {sv : Step → VSt → VSt} (h : ∀ st σ, (sv st σ).ok → σ.ok) :
    ∀ (l : List Step) (σ : VSt), (runS sv l σ).ok → σ.ok
  | [], _, e => e
  | s :: l, σ, e => h s σ (runS_ok h l (sv s σ) e)

theorem runS_facts {sv : Step → VSt → VSt} (h : ∀ st σ, (sv st σ).facts → σ.facts) :
    ∀ (l : List Step) (σ : VSt), (runS sv l σ).facts → σ.facts
  | [], _, e => e
  | s :: l, σ, e => h s σ (runS_facts h l (sv s σ) e)

theorem val_ok (E : Env) (I : Bytes) (st : Step) (σ : VSt) (h : (Step.val E I st σ).ok) : σ.ok := by
  cases st with
  | part f body => exact runS_ok (val1_ok E I) body σ h
  | _ => exact val1_ok E I _ σ h

theorem val_facts (E : Env) (I : Bytes) (st : Step) (σ : VSt) (h : (Step.val E I st σ).facts) : σ.facts := by
  cases st with
  | part f body => exact runS_facts (val1_facts E I) body σ h
  | _ => exact val1_facts E I _ σ h

/-- **What a prefix of the steps needed and found, the whole needs and finds.** -/
theorem runV_append_ok (E : Env) (I : Bytes) (l l' : List Step) (σ : VSt) (h : (runV E I (l ++ l') σ).ok) : (runV E I l σ).ok := by
  rw [runV_eq, runS_append] at h
  exact runS_ok (val_ok E I) l' _ h

theorem runV_append_facts (E : Env) (I : Bytes) (l l' : List Step) (σ : VSt) (h : (runV E I (l ++ l') σ).facts) :
    (runV E I l σ).facts := by
  rw [runV_eq, runS_append] at h
  exact runS_facts (val_facts E I) l' _ h

/-! ## Weakest preconditions -/

/-- `Q` of what `g` returns from the build `b` and of the build it leaves. -/
def wpG {α : Type} (g : Gen α) (Q : α → Build → Prop) (b : Build) : Prop := Q (g.run b).1 (g.run b).2

theorem wpG_pure {α : Type} (a : α) (Q : α → Build → Prop) (b : Build) : wpG (pure a) Q b = Q a b := rfl
theorem wpG_bind {α β : Type} (g : Gen α) (f : α → Gen β) (Q : β → Build → Prop) (b : Build) :
    wpG (g >>= f) Q b = wpG g (fun a b' => wpG (f a) Q b') b := rfl
theorem wpG_get (Q : Build → Build → Prop) (b : Build) : wpG get Q b = Q b b := rfl
theorem wpG_set (b' : Build) (Q : PUnit → Build → Prop) (b : Build) : wpG (set b') Q b = Q ⟨⟩ b' := rfl
theorem wpG_modify (f : Build → Build) (Q : PUnit → Build → Prop) (b : Build) : wpG (modify f) Q b = Q ⟨⟩ (f b) := rfl
theorem wpG_put (s : Step) (Q : Unit → Build → Prop) (b : Build) :
    wpG (put s) Q b = Q () { b with steps := b.steps.push s } := rfl
theorem wpG_room (n : Nat) (Q : Nat → Build → Prop) (b : Build) :
    wpG (room n) Q b = Q b.next { b with next := b.next + 24 * n, top := max b.top (b.next + 24 * n) } := rfl

theorem mark_run (b : Build) : mark.run b = (if b.marks then put .mark else pure ()).run b := by
  rcases b with ⟨steps, next, marks, cuts, top, parts, partsAt⟩
  cases marks <;> rfl

theorem wpG_mark (Q : Unit → Build → Prop) (b : Build) :
    wpG mark Q b = if b.marks then Q () { b with steps := b.steps.push .mark } else Q () b := by
  rcases b with ⟨steps, next, marks, cuts, top, parts, partsAt⟩
  cases marks <;> rfl

theorem wpG_cutAt (p : Plan) (c : Cut) (Q : Unit → Build → Prop) (b : Build) :
    wpG (cutAt p c) Q b = if p.cuts.contains c then Q () { b with cuts := b.cuts.push (b.steps.size, b.next) } else Q () b := by
  unfold cutAt
  split <;> rfl

theorem wpG_ite {α : Type} (c : Prop) [Decidable c] (g h : Gen α) (Q : α → Build → Prop) (b : Build) :
    wpG (if c then g else h) Q b = if c then wpG g Q b else wpG h Q b := by
  split <;> rfl

theorem wpG_mono {α : Type} (g : Gen α) {Q Q' : α → Build → Prop} (hq : ∀ a b', Q a b' → Q' a b') (b : Build) (h : wpG g Q b) :
    wpG g Q' b := hq _ _ h

theorem wpG_withRooms {α : Type} (g : Gen α) (Q : α → Build → Prop) (b : Build) :
    wpG (withRooms g) Q b = wpG g (fun a b' => Q a { b' with next := b.next }) b := rfl

theorem wpG_withRoomsAt {α : Type} (at_ count : Nat) (g : Gen α) (Q : α → Build → Prop) (b : Build) :
    wpG (withRoomsAt at_ count g) Q b =
      wpG g (fun a b' => if b'.next ≤ at_ + 24 * count then Q a { b' with next := b.next, top := max b.top b'.top }
        else wpG (withRooms g) Q b) { b with next := at_ } := by
  unfold wpG withRoomsAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases StateT.run g { b with next := at_ } with ⟨a, b'⟩
  dsimp only
  split <;> rfl

theorem wpG_inFunction {α : Type} (g : Gen α) (Q : α → Build → Prop) (b : Build) :
    wpG (inFunction g) Q b = wpG g (fun a b' => Q a { b' with
      steps := b.steps.push (.part (b'.partsAt + b'.parts.size) b'.steps.toList),
      parts := b'.parts.push (.all (b'.steps.toList.map Step.code)) }) { b with steps := #[] } := rfl

/-- A loop over a list, by an invariant over how many members are done: each member, from the invariant, takes it one further, or ends
the loop where the invariant is that of the whole list. -/
theorem wpG_forIn_list {β γ : Type} (l : List β) (init : γ) (f : β → γ → Gen (ForInStep γ)) (Inv : Nat → γ → Build → Prop)
    (Q : γ → Build → Prop)
    (step : ∀ (i : Nat) (h : i < l.length) (r : γ) (b : Build), Inv i r b →
      wpG (f l[i] r) (fun res b' => match res with | .yield r' => Inv (i + 1) r' b' | .done r' => Inv l.length r' b') b)
    (fin : ∀ r b, Inv l.length r b → Q r b) (b : Build) (h0 : Inv 0 init b) : wpG (forIn l init f) Q b := by
  suffices aux : ∀ (rest : List β) (k : Nat) (hk : k + rest.length = l.length), (∀ j (hj : j < rest.length), rest[j] = l[k + j]'(by omega)) →
      ∀ r b, Inv k r b → wpG (forIn rest r f) Q b from aux l 0 (by omega) (fun j hj => by simp) init b h0
  intro rest
  induction rest with
  | nil =>
    intro k hk _ r b h
    simp only [List.length_nil, Nat.add_zero] at hk
    subst hk
    exact fin r b h
  | cons x xs ih =>
    intro k hk hx r b h
    simp only [List.length_cons] at hk
    rw [List.forIn_cons, wpG_bind]
    have hx0 : x = l[k]'(by omega) := by
      have h := hx 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h
      exact h
    have := step k (by omega) r b h
    rw [← hx0] at this
    refine wpG_mono _ ?_ b this
    intro res b' hres
    cases res with
    | done r' => exact fin r' b' hres
    | yield r' =>
      exact ih (k + 1) (by omega) (fun j hj => by
        have := hx (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        congr 1
        omega) r' b' hres

/-- `[a:b]` is the list of `a, a + 1, …` below `b`. -/
theorem forIn_range_eq {γ : Type} (a b : Nat) (init : γ) (f : Nat → γ → Gen (ForInStep γ)) :
    forIn [a:b] init f = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

/-- A loop over `[a:b]`, by an invariant over how many are done. -/
theorem wpG_forIn_range {γ : Type} (a c : Nat) (init : γ) (f : Nat → γ → Gen (ForInStep γ)) (Inv : Nat → γ → Build → Prop)
    (Q : γ → Build → Prop)
    (step : ∀ (i : Nat), i < c - a → ∀ (r : γ) (b : Build), Inv i r b →
      wpG (f (a + i) r) (fun res b' => match res with | .yield r' => Inv (i + 1) r' b' | .done r' => Inv (c - a) r' b') b)
    (fin : ∀ r b, Inv (c - a) r b → Q r b) (b : Build) (h0 : Inv 0 init b) : wpG (forIn [a:c] init f) Q b := by
  rw [forIn_range_eq]
  refine wpG_forIn_list _ init f Inv Q (fun i hi r b h => ?_) (fun r b h => fin r b (by simpa using h)) b h0
  simp only [List.length_range'] at hi
  have := step i hi r b h
  simp only [List.getElem_range', Nat.one_mul, List.length_range']
  exact this

/-! ## What a piece makes -/

/-- `b'` is `b` with the steps `L` after its own and `k` more rooms, and nothing else changed. -/
structure Grown (b b' : Build) (L : List Step) (k : Nat) : Prop where
  steps : b'.steps.toList = b.steps.toList ++ L
  next : b'.next = b.next + 24 * k
  top : b'.top = max b.top (b.next + 24 * k)
  marks : b'.marks = b.marks
  cuts : b'.cuts = b.cuts
  parts : b'.parts = b.parts
  partsAt : b'.partsAt = b.partsAt

/-- **What `g` makes from a build at `N`**: from every build whose next room is at `N`, whose `marks` is `m` and whose top is not below
its next room, `g` returns `a`, appends the steps `L` and takes `k` rooms. -/
def Makes {α : Type} (m : Bool) (g : Gen α) (N : Nat) (a : α) (L : List Step) (k : Nat) : Prop :=
  ∀ b : Build, b.next = N → b.marks = m → b.next ≤ b.top → (g.run b).1 = a ∧ Grown b (g.run b).2 L k

theorem Makes.wpG {α : Type} {m : Bool} {g : Gen α} {N : Nat} {a : α} {L : List Step} {k : Nat} (h : Makes m g N a L k)
    {Q : α → Build → Prop} {b : Build} (hN : b.next = N) (hm : b.marks = m) (ht : b.next ≤ b.top)
    (hQ : ∀ b', Grown b b' L k → Q a b') : LastProof.wpG g Q b := by
  obtain ⟨e, gr⟩ := h b hN hm ht
  unfold LastProof.wpG
  rw [e]
  exact hQ _ gr

theorem max_grow (t x d : Nat) : max (max t x) (x + d) = max t (x + d) := by
  rw [Nat.max_assoc, Nat.max_eq_right (Nat.le_add_right x d)]

theorem makes_pure {α : Type} (m : Bool) (N : Nat) (a : α) : Makes m (pure a) N a [] 0 := fun b _ _ ht =>
  ⟨rfl, ⟨(List.append_nil _).symm, (Nat.add_zero _).symm, (Nat.max_eq_left ht).symm, rfl, rfl, rfl, rfl⟩⟩

theorem makes_put (m : Bool) (N : Nat) (s : Step) : Makes m (put s) N () [s] 0 := fun b _ _ ht =>
  ⟨rfl, ⟨Array.toList_push, (Nat.add_zero _).symm, (Nat.max_eq_left ht).symm, rfl, rfl, rfl, rfl⟩⟩

theorem makes_room (m : Bool) (N n : Nat) : Makes m (room n) N N [] n := fun b hN _ _ =>
  ⟨hN, ⟨(List.append_nil _).symm, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem run_bind {α β : Type} (g : Gen α) (f : α → Gen β) (b : Build) : (g >>= f).run b = (f (g.run b).1).run (g.run b).2 := rfl

/-- A piece that takes `k` rooms, then the rest from `N + 24 k` (named `N'`). -/
theorem makes_bind {α β : Type} {m : Bool} {g : Gen α} {f : α → Gen β} {N : Nat} {a : α} {L1 : List Step} {k1 : Nat} {c : β}
    {L2 : List Step} {k2 : Nat} (N' : Nat) (h1 : Makes m g N a L1 k1) (hN' : N' = N + 24 * k1) (h2 : Makes m (f a) N' c L2 k2) :
    Makes m (g >>= f) N c (L1 ++ L2) (k1 + k2) := by
  intro b hN hm ht
  obtain ⟨e1, g1⟩ := h1 b hN hm ht
  have t1 : (g.run b).2.next ≤ (g.run b).2.top := by rw [g1.next, g1.top]; exact Nat.le_max_right _ _
  obtain ⟨e2, g2⟩ := h2 (g.run b).2 (by rw [g1.next, hN, hN']) (by rw [g1.marks, hm]) t1
  rw [run_bind, e1]
  refine ⟨e2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [g2.steps, g1.steps, List.append_assoc]
  · rw [g2.next, g1.next, Nat.mul_add, Nat.add_assoc]
  · rw [g2.top, g1.top, g1.next, Nat.mul_add, ← Nat.add_assoc, max_grow]
  · rw [g2.marks, g1.marks]
  · rw [g2.cuts, g1.cuts]
  · rw [g2.parts, g1.parts]
  · rw [g2.partsAt, g1.partsAt]

/-- A piece that takes no room, then the rest from the same place. -/
theorem makes_bind0 {α β : Type} {m : Bool} {g : Gen α} {f : α → Gen β} {N : Nat} {a : α} {L1 : List Step} {c : β}
    {L2 : List Step} {k2 : Nat} (h1 : Makes m g N a L1 0) (h2 : Makes m (f a) N c L2 k2) : Makes m (g >>= f) N c (L1 ++ L2) k2 := by
  have := makes_bind N h1 (by simp) h2
  rwa [Nat.zero_add] at this

theorem makes_congr {α : Type} {m : Bool} {g : Gen α} {N : Nat} {a : α} {L L' : List Step} {k k' : Nat} (h : Makes m g N a L k)
    (hL : L = L') (hk : k = k') : Makes m g N a L' k' := hL ▸ hk ▸ h

theorem makes_ite_pos {α : Type} {m : Bool} {c : Prop} [Decidable c] {g g' : Gen α} {N : Nat} {a : α} {L : List Step} {k : Nat}
    (hc : c) (h : Makes m g N a L k) : Makes m (if c then g else g') N a L k := by rw [if_pos hc]; exact h

theorem makes_ite_neg {α : Type} {m : Bool} {c : Prop} [Decidable c] {g g' : Gen α} {N : Nat} {a : α} {L : List Step} {k : Nat}
    (hc : ¬ c) (h : Makes m g' N a L k) : Makes m (if c then g else g') N a L k := by rw [if_neg hc]; exact h

/-- `mark` puts `.mark` in a program for measuring, nothing in any other. -/
theorem makes_mark (m : Bool) (N : Nat) : Makes m mark N () (if m then [.mark] else []) 0 := by
  intro b hN hm ht
  have e : mark.run b = (if m then put .mark else pure ()).run b := by rw [mark_run, hm]
  rw [e]
  cases m with
  | false => exact makes_pure false N () b hN hm ht
  | true => exact makes_put true N .mark b hN hm ht

/-- A loop over a list whose body, the `j`-th time, makes `S j` from `N + 24 k j` and takes `k` rooms. -/
theorem makes_forIn_list {β : Type} (m : Bool) (f : β → Unit → Gen (ForInStep Unit)) (k : Nat) (S : Nat → List Step) :
    ∀ (l : List β) (N : Nat), (∀ j (hj : j < l.length), Makes m (f l[j] ()) (N + 24 * k * j) (.yield ()) (S j) k) →
      Makes m (forIn l () f) N () ((List.range l.length).flatMap S) (k * l.length)
  | [], N, _ => by
    simp only [List.forIn_nil, List.length_nil, List.range_zero, List.flatMap_nil, Nat.mul_zero]
    exact makes_pure m N ()
  | x :: xs, N, h => by
    rw [List.forIn_cons]
    have h0 : Makes m (f x ()) N (.yield ()) (S 0) k := by
      have := h 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at this
      exact this
    have ih := makes_forIn_list m f k (fun j => S (j + 1)) xs (N + 24 * k) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      have e : N + 24 * k * (j + 1) = N + 24 * k + 24 * k * j := by rw [Nat.mul_succ]; omega
      rw [e, List.getElem_cons_succ] at this
      exact this)
    refine makes_congr (makes_bind (N + 24 * k) h0 rfl ih) ?_ ?_
    · simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    · simp only [List.length_cons, Nat.mul_succ]
      omega

/-- A loop over `[a:b]` whose body, for `a + j`, makes `S j` from `N + 24 k j` and takes `k` rooms. -/
theorem makes_forIn_range (m : Bool) (a c : Nat) (f : Nat → Unit → Gen (ForInStep Unit)) (N k : Nat) (S : Nat → List Step)
    (h : ∀ j, j < c - a → Makes m (f (a + j) ()) (N + 24 * k * j) (.yield ()) (S j) k) :
    Makes m (forIn [a:c] () f) N () ((List.range (c - a)).flatMap S) (k * (c - a)) := by
  rw [forIn_range_eq]
  have := makes_forIn_list m f k S (List.range' a (c - a)) N (fun j hj => by
    simp only [List.length_range'] at hj
    simp only [List.getElem_range', Nat.one_mul]
    exact h j hj)
  simp only [List.length_range'] at this
  exact this

/-- A loop over `[a:b]` whose body takes no room. -/
theorem makes_forIn_range0 (m : Bool) (a c : Nat) (f : Nat → Unit → Gen (ForInStep Unit)) (N : Nat) (S : Nat → List Step)
    (h : ∀ j, j < c - a → Makes m (f (a + j) ()) N (.yield ()) (S j) 0) :
    Makes m (forIn [a:c] () f) N () ((List.range (c - a)).flatMap S) 0 :=
  makes_congr (makes_forIn_range m a c f N 0 S (fun j hj => by simpa using h j hj)) rfl (Nat.zero_mul _)

theorem makes_constant (m : Bool) (N v : Nat) : Makes m (constant v) N N [.number N v] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by simp) (makes_bind0 (makes_put m (N + 24) _) (makes_pure m _ N))) rfl rfl

theorem makes_drawTo (m : Bool) (N d : Nat) : Makes m (drawTo d) N () [.next, .challenge d] 0 :=
  makes_bind0 (makes_put m N _) (makes_put m N _)

/-- `mulTo` where the product's place is not the second factor's. -/
theorem makes_mulTo (m : Bool) (N d a b : Nat) (h : d ≠ b) : Makes m (mulTo d a b) N () [.op .mul d a b] 0 :=
  makes_ite_neg h (makes_put m N _)

/-- The rounds of a sum-check (`roundsG`). -/
def roundsL (f at_ rounds count claim z : Nat) : List Step :=
  (List.range rounds).flatMap fun i =>
    [.take (at_ + 24 * count * i) (24 * count), .challenge (z + 24 * i), .round f count claim (at_ + 24 * count * i) (z + 24 * i)]

theorem makes_roundsG (m : Bool) (N f at_ rounds count claim z : Nat) :
    Makes m (roundsG f at_ rounds count claim z) N () (roundsL f at_ rounds count claim z) 0 := by
  unfold roundsG
  refine makes_congr (makes_bind0 (makes_forIn_range0 m 0 rounds _ N (fun j =>
    [.take (at_ + 24 * count * (0 + j)) (24 * count), .challenge (z + 24 * (0 + j)),
      .round f count claim (at_ + 24 * count * (0 + j)) (z + 24 * (0 + j))]) ?_) (makes_pure m N ())) ?_ ?_
  · intro j _
    exact makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_pure m _ _)))
  · simp only [roundsL, Nat.sub_zero, Nat.zero_add, List.append_nil]
  · simp

/-- The steps of `eqOf one a b count` from a build at `N`: the product at `N`, its factor at `N + 24`, a term at `N + 48`. -/
def eqOfL (one a b count N : Nat) : List Step :=
  .copy N one :: (List.range count).flatMap fun i =>
    [.op .mul (N + 24) (a + 24 * i) (b + 24 * i), .op .add (N + 24) (N + 24) (N + 24), .op .sub (N + 48) one (a + 24 * i),
      .op .sub (N + 48) (N + 48) (b + 24 * i), .op .add (N + 24) (N + 24) (N + 48), .op .mul N N (N + 24)]

theorem makes_eqOf (m : Bool) (N one a b count : Nat) (hb : ∀ i, i < count → N + 24 ≠ b + 24 * i) :
    Makes m (eqOf one a b count) N N (eqOfL one a b count N) 3 := by
  unfold eqOf
  refine makes_congr (makes_bind (N + 24) (makes_room m N 1) (by simp) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 48) (makes_room m (N + 24) 1) (by simp) <|
    makes_bind (N + 72) (makes_room m (N + 48) 1) (by simp) <|
    makes_bind0 (makes_forIn_range0 m 0 count _ (N + 72) (fun j =>
      [.op .mul (N + 24) (a + 24 * (0 + j)) (b + 24 * (0 + j)), .op .add (N + 24) (N + 24) (N + 24),
        .op .sub (N + 48) one (a + 24 * (0 + j)), .op .sub (N + 48) (N + 48) (b + 24 * (0 + j)),
        .op .add (N + 24) (N + 24) (N + 48), .op .mul N N (N + 24)]) ?_) (makes_pure m _ N)) ?_ ?_
  · intro j hj
    refine makes_bind0 (makes_mulTo m _ _ _ _ (hb (0 + j) (by omega))) ?_
    refine makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) ?_))
    refine makes_bind0 (makes_put m _ _) ?_
    exact makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) (makes_pure m _ _)
  · simp only [eqOfL, Nat.sub_zero, Nat.zero_add, List.nil_append, List.cons_append, List.append_nil]
  · simp

#assert_std_axioms SolanaLift.LastProof.wpG_forIn_list SolanaLift.LastProof.wpG_forIn_range SolanaLift.LastProof.makes_forIn_range
  SolanaLift.LastProof.makes_roundsG SolanaLift.LastProof.makes_eqOf SolanaLift.LastProof.runV_append_ok
  SolanaLift.LastProof.runV_append_facts SolanaLift.LastProof.wpG_inFunction SolanaLift.LastProof.wpG_withRoomsAt

end SolanaLift.LastProof
