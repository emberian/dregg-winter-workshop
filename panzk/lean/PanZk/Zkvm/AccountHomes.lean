-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# An account lives on one layer at a time

Layers are Solana, an instance settled on it, an instance settled on that, and so on. The same programs run on all of them, and an
account may leave the layer it was born on for one further down, be changed there, and come back.

**Where it is.** Each layer has at an address nothing, an account, or a *shell*: what is left of an account that went down, in the hands of
the bridge, so that no program can change it or make another account there. A departure has a number that no other to that instance has while it is away
(`Under.fresh`, `own_number_is_fresh`). The
shell keeps the number and the account wears it below (`Slot.mark`); on its way, in either direction, it is in the air under that number.
What comes home names the number, and only the shell with that number takes it.

**What is proved**, of every world reached from one with nothing in the air (`Inv.step`):

* `one_place`: an account that was born on some layer is, at any time, in exactly one place with exactly one content. `one_root`: and
  no two accounts are in one place.
* `moving_changes_nothing`: only a run changes an account. A departure, an arrival, one that finds its place taken and turns round, a
  landing, and every move at a dead instance leave every account's content as it was.
* `a_run_is_a_run`: a run on any layer does to the accounts what the same run does on a ledger that has no layers. `Runs` is one relation
  for all layers. That it is so is an obligation on the program: it may ask only for what is the same on both (the clock is not).
* `can_come_home`: when the instances below a layer are dead, moves alone bring each account that left the layer back to it, as it last
  was, whatever depth it had reached.
* `one_account_an_address`: if an instance lets no program that moves make accounts of its own there, then two accounts of such a
  program at one address are one account. Without that rule, a second account is born below at the address of one that stayed above
  (`tooth_born_below_doubles`), and a program that trusts an address for what is in it is deceived below and comes home with the result.

`tooth_unnumbered_return_doubles` is why departures have numbers.
-/

namespace PanZk.Zkvm.AccountHomes

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- What a layer has at an address where something is. -/
inductive State (L C : Type) where
  | here (c : C)
  /-- A shell: the account went to the instance `d`, its departure number `i`. -/
  | away (d : L) (i : Nat)

/-- An account of a layer, and the number it came down under: none for one born there. -/
structure Slot (L C : Type) where
  mark : Option Nat
  st : State L C

structure World (L K C : Type) where
  slot : L → K → Option (Slot L C)
  /-- Departure `i` to the instance `d`, on its way: whether it is coming home, the address and the account. -/
  air : L → Nat → Option (Bool × K × C)
  /-- The instance is dead: it settles no more. -/
  dead : L → Bool

variable {L K C : Type} [DecidableEq L] [DecidableEq K]

/-- `f` with `v` at `(a, b)`. -/
def upd {A B V : Type} [DecidableEq A] [DecidableEq B] (f : A → B → V) (a : A) (b : B) (v : V) : A → B → V :=
  fun x y => if x = a ∧ y = b then v else f x y

@[grind =] theorem upd_apply {A B V : Type} [DecidableEq A] [DecidableEq B] (f : A → B → V) (a : A) (b : B) (v : V) (x : A) (y : B) :
    upd f a b v x y = if x = a ∧ y = b then v else f x y := rfl

/-- The accounts of a run: address, before, after. -/
abbrev Change (K C : Type) := K × C × C

/-- The slots of layer `l` after a run. -/
def ran (s : L → K → Option (Slot L C)) (l : L) : List (Change K C) → L → K → Option (Slot L C)
  | [] => s
  | (k, _, c') :: rs => ran (upd s l k ((s l k).map fun x => ⟨x.mark, .here c'⟩)) l rs

/-- What happens. `Runs` says what a run of a program does to the accounts it is given; `depth` how far down a layer is; `may` whether a
layer lets what was at an address, if anything, become this account. -/
inductive Step (Runs : List (Change K C) → Prop) (depth : L → Nat) (may : L → Option C → C → Prop) : World L K C → World L K C → Prop where
  /-- A program runs on accounts of one layer. -/
  | run (w : World L K C) (l : L) (rs : List (Change K C)) (alive : w.dead l = false) (once : (rs.map (·.1)).Nodup) (runs : Runs rs)
      (there : ∀ r ∈ rs, ∃ m, w.slot l r.1 = some ⟨m, .here r.2.1⟩) (fit : ∀ r ∈ rs, may l (some r.2.1) r.2.2) :
      Step Runs depth may w { w with slot := ran w.slot l rs }
  | born (w : World L K C) (l : L) (k : K) (c : C) (alive : w.dead l = false) (free : w.slot l k = none) (fit : may l none c) :
      Step Runs depth may w { w with slot := upd w.slot l k (some ⟨none, .here c⟩) }
  /-- The bridge of `l` takes the account from its program. It goes under a number that no other is away under. -/
  | leave (w : World L K C) (l d : L) (i : Nat) (k : K) (m : Option Nat) (c : C) (alive : w.dead l = false ∧ w.dead d = false) (deeper : depth l < depth d)
      (at_ : w.slot l k = some ⟨m, .here c⟩) (fresh : ∀ l' k' m', w.slot l' k' ≠ some ⟨m', .away d i⟩) :
      Step Runs depth may w { w with slot := upd w.slot l k (some ⟨m, .away d i⟩), air := upd w.air d i (some (false, k, c)) }
  | arrive (w : World L K C) (d : L) (i : Nat) (k : K) (c : C) (alive : w.dead d = false) (from_ : w.air d i = some (false, k, c))
      (free : w.slot d k = none) :
      Step Runs depth may w { w with slot := upd w.slot d k (some ⟨some i, .here c⟩), air := upd w.air d i none }
  /-- Something is at its address: it turns round. -/
  | bounce (w : World L K C) (d : L) (i : Nat) (k : K) (c : C) (alive : w.dead d = false) (from_ : w.air d i = some (false, k, c))
      (taken : w.slot d k ≠ none) : Step Runs depth may w { w with air := upd w.air d i (some (true, k, c)) }
  /-- The program gives the account back to the bridge below. Only one that came down has where to go. -/
  | lift (w : World L K C) (d : L) (i : Nat) (k : K) (c : C) (alive : w.dead d = false) (at_ : w.slot d k = some ⟨some i, .here c⟩) :
      Step Runs depth may w { w with slot := upd w.slot d k none, air := upd w.air d i (some (true, k, c)) }
  /-- The shell with its number takes it. Also of a dead instance: what it settled stands. -/
  | land (w : World L K C) (l d : L) (i : Nat) (k : K) (m : Option Nat) (c : C) (from_ : w.air d i = some (true, k, c))
      (shell : w.slot l k = some ⟨m, .away d i⟩) :
      Step Runs depth may w { w with slot := upd w.slot l k (some ⟨m, .here c⟩), air := upd w.air d i none }
  | die (w : World L K C) (d : L) : Step Runs depth may w { w with dead := fun x => x = d || w.dead x }
  /-- A departure that a dead instance never took in. -/
  | reclaim (w : World L K C) (l d : L) (i : Nat) (k : K) (m : Option Nat) (c : C) (dead : w.dead d = true)
      (from_ : w.air d i = some (false, k, c)) (shell : w.slot l k = some ⟨m, .away d i⟩) :
      Step Runs depth may w { w with slot := upd w.slot l k (some ⟨m, .here c⟩), air := upd w.air d i none }
  /-- Out of the last state of a dead instance. Where it has a shell itself, the shell above becomes one of the instance further down. -/
  | escape (w : World L K C) (l d : L) (i : Nat) (k : K) (m : Option Nat) (st : State L C) (dead : w.dead d = true)
      (at_ : w.slot d k = some ⟨some i, st⟩) (shell : w.slot l k = some ⟨m, .away d i⟩) :
      Step Runs depth may w { w with slot := upd (upd w.slot d k none) l k (some ⟨m, st⟩) }

/-- **Shells and what they stand for are one to one.** -/
structure Inv (depth : L → Nat) (w : World L K C) : Prop where
  /-- What a shell stands for is in the air or below, under its number. -/
  stands : ∀ l k m d i, w.slot l k = some ⟨m, .away d i⟩ → depth l < depth d ∧
    ((∃ b c, w.air d i = some (b, k, c)) ∨ ∃ st, w.slot d k = some ⟨some i, st⟩)
  /-- A number has one shell. -/
  one : ∀ l k m l' k' m' d i, w.slot l k = some ⟨m, .away d i⟩ → w.slot l' k' = some ⟨m', .away d i⟩ → l = l' ∧ k = k'
  inAir : ∀ d i b k c, w.air d i = some (b, k, c) → ∃ l m, w.slot l k = some ⟨m, .away d i⟩
  below : ∀ d k i st, w.slot d k = some ⟨some i, st⟩ → w.air d i = none ∧ ∃ l m, w.slot l k = some ⟨m, .away d i⟩

variable {Runs : List (Change K C) → Prop} {depth : L → Nat} {may : L → Option C → C → Prop} {w w' : World L K C}

/-- What a run leaves at an address. -/
theorem ran_at (l : L) : ∀ (rs : List (Change K C)) (s : L → K → Option (Slot L C)) (x : L) (y : K), (rs.map (·.1)).Nodup →
    (∀ r ∈ rs, ∃ m, s l r.1 = some ⟨m, .here r.2.1⟩) →
    (∀ r ∈ rs, ∃ m, s l r.1 = some ⟨m, .here r.2.1⟩ ∧ ran s l rs l r.1 = some ⟨m, .here r.2.2⟩) ∧
      ((x = l → y ∉ rs.map (·.1)) → ran s l rs x y = s x y) := by
  intro rs
  induction rs with
  | nil => intro s x y _ _; exact ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨k, c, c'⟩ := r
    intro s x y nd at_
    simp only [List.map_cons, List.nodup_cons] at nd
    have hk := at_ _ List.mem_cons_self
    have other : ∀ r ∈ rs, r.1 ≠ k := fun r m e => nd.1 (e ▸ List.mem_map_of_mem m)
    have at' : ∀ r ∈ rs, ∃ m, upd s l k ((s l k).map fun x => ⟨x.mark, .here c'⟩) l r.1 = some ⟨m, .here r.2.1⟩ := fun r m => by
      obtain ⟨a, h⟩ := at_ r (List.mem_cons_of_mem _ m)
      exact ⟨a, by simp only [upd, other r m, and_false, ite_false]; exact h⟩
    refine ⟨fun r m => ?_, fun out => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨a, h⟩ := hk
        refine ⟨a, h, ?_⟩
        show ran _ l rs l k = _
        rw [(ih _ l k nd.2 at').2 fun _ => nd.1]
        simp only [upd, and_self, ite_true]; dsimp only at h; rw [h]; rfl
      · obtain ⟨a, h, e⟩ := (ih _ x y nd.2 at').1 r m
        refine ⟨a, ?_, e⟩
        simpa only [upd, other r m, and_false, ite_false] using h
    · show ran _ l rs x y = _
      rw [(ih _ x y nd.2 at').2 fun e h => out e (List.mem_cons_of_mem _ h)]
      have : ¬ (x = l ∧ y = k) := fun e => out e.1 (by rw [e.2]; exact List.mem_cons_self)
      simp only [upd, this, ite_false]

/-- A run changes contents and nothing else. -/
theorem ran_slot {l : L} {rs : List (Change K C)} (once : (rs.map (·.1)).Nodup) (there : ∀ r ∈ rs, ∃ m, w.slot l r.1 = some ⟨m, .here r.2.1⟩)
    (x : L) (y : K) : ran w.slot l rs x y = w.slot x y ∨
      ∃ m c c', x = l ∧ (y, c, c') ∈ rs ∧ w.slot x y = some ⟨m, .here c⟩ ∧ ran w.slot l rs x y = some ⟨m, .here c'⟩ := by
  by_cases h : x = l ∧ y ∈ rs.map (·.1)
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨⟨y, c, c'⟩, m, rfl⟩ := List.mem_map.1 h
    obtain ⟨a, h, e⟩ := (ran_at x rs w.slot x y once there).1 _ m
    exact .inr ⟨a, c, c', rfl, m, h, e⟩
  · exact .inl ((ran_at l rs w.slot x y once there).2 fun e m => h ⟨e, m⟩)

theorem upd_same {A B V : Type} [DecidableEq A] [DecidableEq B] (f : A → B → V) (a : A) (b : B) (v : V) : upd f a b v a b = v := by simp [upd]

theorem upd_other {A B V : Type} [DecidableEq A] [DecidableEq B] {f : A → B → V} {a x : A} {b y : B} {v : V} (h : ¬ (x = a ∧ y = b)) :
    upd f a b v x y = f x y := by simp [upd, h]

/-- A shell stays when something else is written. -/
theorem shell_stays {s : L → K → Option (Slot L C)} {l : L} {k k' : K} {v : Option (Slot L C)} {d : L} {i : Nat}
    (h : ∃ l' m, s l' k' = some ⟨m, .away d i⟩) (ne : ∀ m, s l k ≠ some ⟨m, .away d i⟩) :
    ∃ l' m, upd s l k v l' k' = some ⟨m, .away d i⟩ := by
  obtain ⟨l', m, h⟩ := h
  refine ⟨l', m, ?_⟩
  rw [upd_other]
  · exact h
  · rintro ⟨rfl, rfl⟩; exact ne m h

/-- `Inv` is kept by a change of contents. -/
theorem Inv.contents (h : Inv depth w) {s : L → K → Option (Slot L C)}
    (q : ∀ x y, s x y = w.slot x y ∨ ∃ m c c', w.slot x y = some ⟨m, .here c⟩ ∧ s x y = some ⟨m, .here c'⟩) : Inv depth { w with slot := s } := by
  have back : ∀ {x y m d i}, s x y = some ⟨m, .away d i⟩ → w.slot x y = some ⟨m, .away d i⟩ := by
    intro x y m d i e; rcases q x y with h | ⟨_, _, _, _, h⟩
    · rw [← h]; exact e
    · rw [h] at e; cases e
  have forth : ∀ {x y m d i}, w.slot x y = some ⟨m, .away d i⟩ → s x y = some ⟨m, .away d i⟩ := by
    intro x y m d i e; rcases q x y with h | ⟨_, _, _, h, _⟩
    · rw [h]; exact e
    · rw [h] at e; cases e
  constructor <;> dsimp only
  · intro l k m d i e
    obtain ⟨a, c⟩ := h.stands l k m d i (back e)
    refine ⟨a, c.imp_right fun ⟨st, e⟩ => ?_⟩
    rcases q d k with h | ⟨_, _, c', h, h'⟩
    · exact ⟨st, h.trans e⟩
    · rw [h] at e; cases e; exact ⟨_, h'⟩
  · intro l k m l' k' m' d i a b; exact h.one l k m l' k' m' d i (back a) (back b)
  · intro d i b k c e; obtain ⟨l, m, e⟩ := h.inAir d i b k c e; exact ⟨l, m, forth e⟩
  · intro d k i st e
    have : ∃ st, w.slot d k = some ⟨some i, st⟩ := by
      rcases q d k with h | ⟨_, c, _, h, h'⟩
      · exact ⟨st, h ▸ e⟩
      · rw [h'] at e; cases e; exact ⟨_, h⟩
    obtain ⟨st, e⟩ := this
    obtain ⟨a, l, m, e⟩ := h.below d k i st e
    exact ⟨a, l, m, forth e⟩

theorem Inv.leaves (h : Inv depth w) {l d : L} {i : Nat} {k : K} {m : Option Nat} {c : C} (deeper : depth l < depth d)
    (at_ : w.slot l k = some ⟨m, .here c⟩) (new : ∀ l' k' m', w.slot l' k' ≠ some ⟨m', .away d i⟩) :
    Inv depth { w with slot := upd w.slot l k (some ⟨m, .away d i⟩), air := upd w.air d i (some (false, k, c)) } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor <;> dsimp only
  · intro l' k' m' d' i' e
    by_cases q : l' = l ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := q
      rw [upd_same] at e; cases e
      exact ⟨deeper, .inl ⟨_, _, upd_same ..⟩⟩
    · rw [upd_other q] at e
      obtain ⟨a, r⟩ := h1 _ _ _ _ _ e
      refine ⟨a, ?_⟩
      rcases r with ⟨x, y, r⟩ | ⟨st, r⟩
      · refine .inl ⟨x, y, ?_⟩
        rw [upd_other]
        · exact r
        · rintro ⟨rfl, rfl⟩; exact absurd e (new _ _ _)
      · refine .inr ?_
        by_cases z : d' = l ∧ k' = k
        · obtain ⟨rfl, rfl⟩ := z
          rw [at_] at r; cases r; exact ⟨_, upd_same ..⟩
        · exact ⟨st, by rw [upd_other z]; exact r⟩
  · intro l₁ k₁ m₁ l₂ k₂ m₂ d' i' e₁ e₂
    have := h2 l₁ k₁ m₁ l₂ k₂ m₂ d' i'
    grind
  · intro d' i' b k' c' e
    by_cases q : d' = d ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := q
      rw [upd_same] at e; cases e; exact ⟨l, m, upd_same ..⟩
    · rw [upd_other q] at e
      exact shell_stays (h3 _ _ _ _ _ e) fun _ e => by rw [at_] at e; cases e
  · intro d' k' i' st e
    have : ∃ st, w.slot d' k' = some ⟨some i', st⟩ := by grind
    obtain ⟨st, e⟩ := this
    obtain ⟨a, s⟩ := h4 _ _ _ _ e
    refine ⟨?_, shell_stays s fun _ e => by rw [at_] at e; cases e⟩
    rw [upd_other]
    · exact a
    · rintro ⟨rfl, rfl⟩; obtain ⟨_, _, s⟩ := s; exact new _ _ _ s

/-- What was in the air lands in its shell. -/
theorem Inv.lands (h : Inv depth w) {l d : L} {i : Nat} {k : K} {m : Option Nat} {b : Bool} {c : C} (from_ : w.air d i = some (b, k, c))
    (shell : w.slot l k = some ⟨m, .away d i⟩) :
    Inv depth { w with slot := upd w.slot l k (some ⟨m, .here c⟩), air := upd w.air d i none } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have only : ∀ l' k' m', w.slot l' k' = some ⟨m', .away d i⟩ → l' = l ∧ k' = k := fun l' k' m' e => h2 _ _ _ _ _ _ _ _ e shell
  constructor <;> dsimp only
  · intro l' k' m' d' i' e
    have e' : w.slot l' k' = some ⟨m', .away d' i'⟩ ∧ ¬ (d' = d ∧ i' = i) := by
      by_cases q : l' = l ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q; rw [upd_same] at e; cases e
      · rw [upd_other q] at e; exact ⟨e, by rintro ⟨rfl, rfl⟩; exact q (only _ _ _ e)⟩
    obtain ⟨a, r⟩ := h1 _ _ _ _ _ e'.1
    refine ⟨a, r.imp (fun ⟨x, y, r⟩ => ⟨x, y, by rw [upd_other e'.2]; exact r⟩) fun ⟨st, r⟩ => ?_⟩
    by_cases q : d' = l ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := q
      rw [shell] at r; cases r; exact ⟨_, upd_same ..⟩
    · exact ⟨st, by rw [upd_other q]; exact r⟩
  · grind
  · intro d' i' b k' c' e
    by_cases q : d' = d ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := q; rw [upd_same] at e; cases e
    · rw [upd_other q] at e
      exact shell_stays (h3 _ _ _ _ _ e) fun _ e => by rw [shell] at e; cases e; exact q ⟨rfl, rfl⟩
  · intro d' k' i' st e
    have : ∃ st, w.slot d' k' = some ⟨some i', st⟩ := by grind
    obtain ⟨st, e⟩ := this
    obtain ⟨a, s⟩ := h4 _ _ _ _ e
    refine ⟨by grind, shell_stays s fun _ e' => ?_⟩
    rw [shell] at e'; cases e'
    rw [a] at from_; cases from_

/-- What was below is put in its shell's place, with a shell of its own if that is what it was. -/
theorem Inv.escapes (h : Inv depth w) {l d : L} {i : Nat} {k : K} {m : Option Nat} {st : State L C} (at_ : w.slot d k = some ⟨some i, st⟩)
    (shell : w.slot l k = some ⟨m, .away d i⟩) : Inv depth { w with slot := upd (upd w.slot d k none) l k (some ⟨m, st⟩) } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have deep := (h1 _ _ _ _ _ shell).1
  have ld : ¬ (l = d ∧ k = k) := by rintro ⟨rfl, _⟩; omega
  -- Every shell there is after was one before: the same, or the one below, which moved up.
  have was : ∀ {l' k' m' d' i'}, upd (upd w.slot d k none) l k (some ⟨m, st⟩) l' k' = some ⟨m', .away d' i'⟩ →
      ¬ (d' = d ∧ i' = i) ∧ ((l' = l ∧ k' = k ∧ m' = m ∧ st = .away d' i') ∨
        (¬ (l' = l ∧ k' = k) ∧ ¬ (l' = d ∧ k' = k) ∧ w.slot l' k' = some ⟨m', .away d' i'⟩)) := by
    intro l' k' m' d' i' e
    by_cases q : l' = l ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := q
      rw [upd_same] at e; cases e
      refine ⟨?_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
      rintro ⟨rfl, rfl⟩; have := (h1 _ _ _ _ _ at_).1; omega
    · rw [upd_other q] at e
      by_cases q' : l' = d ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q'; rw [upd_same] at e; cases e
      · rw [upd_other q'] at e
        refine ⟨?_, .inr ⟨q, q', e⟩⟩
        rintro ⟨rfl, rfl⟩; exact q (h2 _ _ _ _ _ _ _ _ e shell)
  have stays : ∀ {d' i' k'}, ¬ (d' = d ∧ i' = i) → (∃ l m, w.slot l k' = some ⟨m, .away d' i'⟩) →
      ∃ l₁ m₁, upd (upd w.slot d k none) l k (some ⟨m, st⟩) l₁ k' = some ⟨m₁, .away d' i'⟩ := by
    rintro d' i' k' ne ⟨l₁, m₁, e⟩
    by_cases q : l₁ = d ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := q
      rw [at_] at e; cases e; exact ⟨l, m, upd_same ..⟩
    · refine ⟨l₁, m₁, ?_⟩
      rw [upd_other, upd_other q]
      · exact e
      · rintro ⟨rfl, rfl⟩; rw [shell] at e; cases e; exact ne ⟨rfl, rfl⟩
  constructor <;> dsimp only
  · intro l' k' m' d' i' e
    obtain ⟨ne, e⟩ := was e
    have key : depth l' < depth d' ∧
        ((∃ b c, w.air d' i' = some (b, k', c)) ∨ ∃ st, w.slot d' k' = some ⟨some i', st⟩) := by
      rcases e with ⟨rfl, rfl, _, rfl⟩ | ⟨_, _, e⟩
      · obtain ⟨a, r⟩ := h1 _ _ _ _ _ at_; exact ⟨by omega, r⟩
      · exact h1 _ _ _ _ _ e
    obtain ⟨a, r⟩ := key
    refine ⟨a, r.imp_right fun ⟨st', r⟩ => ?_⟩
    by_cases q : d' = l ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := q
      rw [shell] at r; cases r; exact ⟨_, upd_same ..⟩
    · refine ⟨st', ?_⟩
      rw [upd_other q, upd_other]
      · exact r
      · rintro ⟨rfl, rfl⟩; rw [at_] at r; cases r; exact ne ⟨rfl, rfl⟩
  · intro l₁ k₁ m₁ l₂ k₂ m₂ d' i' e₁ e₂
    rcases (was e₁).2 with ⟨rfl, rfl, _, s₁⟩ | ⟨_, a₁, s₁⟩ <;> rcases (was e₂).2 with ⟨rfl, rfl, _, s₂⟩ | ⟨_, a₂, s₂⟩
    · exact ⟨rfl, rfl⟩
    · rw [s₁] at at_; exact absurd (h2 _ _ _ _ _ _ _ _ s₂ at_) a₂
    · rw [s₂] at at_; exact absurd (h2 _ _ _ _ _ _ _ _ s₁ at_) a₁
    · exact h2 _ _ _ _ _ _ _ _ s₁ s₂
  · intro d' i' b k' c' e
    refine stays ?_ (h3 _ _ _ _ _ e)
    rintro ⟨rfl, rfl⟩; rw [(h4 _ _ _ _ at_).1] at e; cases e
  · intro d' k' i' st' e
    have : (∃ st, w.slot d' k' = some ⟨some i', st⟩) ∧ ¬ (d' = d ∧ k' = k) := by grind
    obtain ⟨⟨st', e⟩, ne⟩ := this
    obtain ⟨a, l₁, m₁, s⟩ := h4 _ _ _ _ e
    refine ⟨a, stays ?_ ⟨l₁, m₁, s⟩⟩
    rintro ⟨rfl, rfl⟩; exact ne ⟨rfl, (h2 _ _ _ _ _ _ _ _ s shell).2⟩

theorem Inv.step (h : Inv depth w) (s : Step Runs depth may w w') : Inv depth w' := by
  cases s with
  | run l rs alive once runs there fit =>
    refine h.contents fun x y => (ran_slot once there x y).imp_right ?_
    rintro ⟨m, c, c', _, _, a, b⟩; exact ⟨m, c, c', a, b⟩
  | born l k c alive free fit =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    constructor <;> dsimp only
    · intro l' k' m d i e
      have e : w.slot l' k' = some ⟨m, .away d i⟩ := by grind
      obtain ⟨a, r⟩ := h1 _ _ _ _ _ e
      refine ⟨a, r.imp_right fun ⟨st, r⟩ => ⟨st, ?_⟩⟩
      grind
    · grind
    · intro d i b k' c' e
      exact shell_stays (h3 _ _ _ _ _ e) fun _ e => by rw [free] at e; cases e
    · intro d k' i st e
      have e : w.slot d k' = some ⟨some i, st⟩ := by grind
      obtain ⟨a, s⟩ := h4 _ _ _ _ e
      exact ⟨a, shell_stays s fun _ e => by rw [free] at e; cases e⟩
  | leave l d i k m c alive deeper at_ fresh => exact h.leaves deeper at_ fresh
  | arrive d i k c alive from_ free =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    constructor <;> dsimp only
    · intro l' k' m d' i' e
      have e' : w.slot l' k' = some ⟨m, .away d' i'⟩ := by grind
      obtain ⟨a, r⟩ := h1 _ _ _ _ _ e'
      refine ⟨a, ?_⟩
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        obtain ⟨l₂, m₂, s⟩ := h3 _ _ _ _ _ from_
        obtain ⟨_, rfl⟩ := h2 _ _ _ _ _ _ _ _ e' s
        exact .inr ⟨_, upd_same ..⟩
      · refine r.imp (fun ⟨x, y, r⟩ => ⟨x, y, by rw [upd_other q]; exact r⟩) fun ⟨st, r⟩ => ⟨st, ?_⟩
        grind
    · grind
    · intro d' i' b k' c' e
      have e : w.air d' i' = some (b, k', c') := by grind
      exact shell_stays (h3 _ _ _ _ _ e) fun _ e => by rw [free] at e; cases e
    · intro d' k' i' st e
      by_cases q : d' = d ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q
        rw [upd_same] at e; cases e
        exact ⟨upd_same .., shell_stays (h3 _ _ _ _ _ from_) fun _ e => by rw [free] at e; cases e⟩
      · rw [upd_other q] at e
        obtain ⟨a, s⟩ := h4 _ _ _ _ e
        exact ⟨by grind, shell_stays s fun _ e => by rw [free] at e; cases e⟩
  | bounce d i k c alive from_ taken =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    constructor <;> dsimp only
    · intro l' k' m d' i' e
      obtain ⟨a, r⟩ := h1 _ _ _ _ _ e
      refine ⟨a, r.imp_left fun ⟨x, y, r⟩ => ?_⟩
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        rw [from_] at r; cases r; exact ⟨_, _, upd_same ..⟩
      · exact ⟨x, y, by rw [upd_other q]; exact r⟩
    · exact h2
    · intro d' i' b k' c' e
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        rw [upd_same] at e; cases e; exact h3 _ _ _ _ _ from_
      · rw [upd_other q] at e; exact h3 _ _ _ _ _ e
    · intro d' k' i' st e
      obtain ⟨a, s⟩ := h4 _ _ _ _ e
      exact ⟨by grind, s⟩
  | lift d i k c alive at_ =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨none_, l₀, m₀, s₀⟩ := h4 _ _ _ _ at_
    constructor <;> dsimp only
    · intro l' k' m d' i' e
      have e' : w.slot l' k' = some ⟨m, .away d' i'⟩ := by grind
      obtain ⟨a, r⟩ := h1 _ _ _ _ _ e'
      refine ⟨a, ?_⟩
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        obtain ⟨_, rfl⟩ := h2 _ _ _ _ _ _ _ _ e' s₀
        exact .inl ⟨_, _, upd_same ..⟩
      · refine r.imp (fun ⟨x, y, r⟩ => ⟨x, y, by rw [upd_other q]; exact r⟩) fun ⟨st, r⟩ => ⟨st, ?_⟩
        grind
    · grind
    · intro d' i' b k' c' e
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        rw [upd_same] at e; cases e
        exact shell_stays ⟨_, _, s₀⟩ fun _ e => by rw [at_] at e; cases e
      · rw [upd_other q] at e
        exact shell_stays (h3 _ _ _ _ _ e) fun _ e => by rw [at_] at e; cases e
    · intro d' k' i' st e
      have e' : w.slot d' k' = some ⟨some i', st⟩ := by grind
      obtain ⟨a, l₁, m₁, s⟩ := h4 _ _ _ _ e'
      refine ⟨?_, shell_stays ⟨_, _, s⟩ fun _ e => by rw [at_] at e; cases e⟩
      rw [upd_other]
      · exact a
      · rintro ⟨rfl, rfl⟩
        obtain ⟨_, rfl⟩ := h2 _ _ _ _ _ _ _ _ s s₀
        rw [upd_same] at e; cases e
  | die d => exact ⟨h.1, h.2, h.3, h.4⟩
  | land l d i k m c from_ shell => exact h.lands from_ shell
  | reclaim l d i k m c dead from_ shell => exact h.lands from_ shell
  | escape l d i k m st dead at_ shell => exact h.escapes at_ shell

/-! ## Where an account is -/

inductive Place (L K : Type) where
  | on (l : L) (k : K)
  | inAir (d : L) (i : Nat)

/-- The account at address `k` of layer `l`, followed through its shells, is at `p` and is `c`. -/
inductive At (w : World L K C) : L → K → Place L K → C → Prop where
  | here {l : L} {k : K} {m : Option Nat} {c : C} (h : w.slot l k = some ⟨m, .here c⟩) : At w l k (.on l k) c
  | inAir {l d : L} {k : K} {m : Option Nat} {i : Nat} {b : Bool} {c : C} (h : w.slot l k = some ⟨m, .away d i⟩)
      (a : w.air d i = some (b, k, c)) : At w l k (.inAir d i) c
  | down {l d : L} {k : K} {m : Option Nat} {i : Nat} {st : State L C} {p : Place L K} {c : C} (h : w.slot l k = some ⟨m, .away d i⟩)
      (b : w.slot d k = some ⟨some i, st⟩) (rest : At w d k p c) : At w l k p c

/-- **An account that is somewhere is in one place, with one content.** `N` is how many layers deep the instances go. -/
theorem one_place (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {l : L} {k : K} {s : Slot L C} (there : w.slot l k = some s) :
    ∃ p c, At w l k p c ∧ ∀ p' c', At w l k p' c' → p' = p ∧ c' = c := by
  generalize e : N - depth l = n
  induction n using Nat.strongRecOn generalizing l s with
  | ind n ih =>
    obtain ⟨m, st⟩ := s
    cases st with
    | here c =>
      refine ⟨_, c, .here there, fun p' c' a => ?_⟩
      cases a with
      | here h => rw [there] at h; cases h; exact ⟨rfl, rfl⟩
      | inAir h => rw [there] at h; cases h
      | down h => rw [there] at h; cases h
    | away d i =>
      obtain ⟨deeper, r⟩ := h.stands _ _ _ _ _ there
      rcases r with ⟨b, c, r⟩ | ⟨st, r⟩
      · refine ⟨_, c, .inAir there r, fun p' c' a => ?_⟩
        cases a with
        | here h => rw [there] at h; cases h
        | inAir h a => rw [there] at h; cases h; rw [r] at a; cases a; exact ⟨rfl, rfl⟩
        | down q b => rw [there] at q; cases q; rw [(h.below _ _ _ _ b).1] at r; cases r
      · obtain ⟨p, c, a, u⟩ := ih (N - depth d) (by have := deep d; omega) r rfl
        refine ⟨p, c, .down there r a, fun p' c' a => ?_⟩
        cases a with
        | here h => rw [there] at h; cases h
        | inAir q a => rw [there] at q; cases q; rw [(h.below _ _ _ _ r).1] at a; cases a
        | down q _ a => rw [there] at q; cases q; exact u _ _ a

/-- The end of the way down: nothing below it stands for the account. -/
theorem At.last {l : L} {k : K} {p : Place L K} {c : C} (a : At w l k p c) :
    (∃ e m, p = .on e k ∧ w.slot e k = some ⟨m, .here c⟩) ∨ ∃ e m d i b, p = .inAir d i ∧ w.slot e k = some ⟨m, .away d i⟩ ∧ w.air d i = some (b, k, c) := by
  induction a with
  | here h => exact .inl ⟨_, _, rfl, h⟩
  | inAir h a => exact .inr ⟨_, _, _, _, _, rfl, h, a⟩
  | down _ _ _ ih => exact ih

/-- From layer `l` down through shells to layer `e`. -/
inductive Way (w : World L K C) (k : K) : L → L → Prop where
  | nil (l : L) : Way w k l l
  | down {l d e : L} {m : Option Nat} {i : Nat} {st : State L C} (h : w.slot l k = some ⟨m, .away d i⟩) (b : w.slot d k = some ⟨some i, st⟩)
      (rest : Way w k d e) : Way w k l e

theorem Way.snoc {k : K} {a b : L} (h : Way w k a b) :
    a = b ∨ ∃ x m i st, Way w k a x ∧ w.slot x k = some ⟨m, .away b i⟩ ∧ w.slot b k = some ⟨some i, st⟩ := by
  induction h with
  | nil => exact .inl rfl
  | down h b rest ih =>
    rcases ih with rfl | ⟨x, m, i, st, a, s, t⟩
    · exact .inr ⟨_, _, _, _, .nil _, h, b⟩
    · exact .inr ⟨x, m, i, st, .down h b a, s, t⟩

/-- Of two ways to one layer, one is part of the other. -/
theorem Way.linear (h : Inv depth w) {k : K} {l l' e : L} (a : Way w k l e) (b : Way w k l' e) : Way w k l l' ∨ Way w k l' l := by
  induction a with
  | nil => exact .inr b
  | down s t _ ih =>
    rcases ih b with q | q
    · exact .inl (.down s t q)
    · rcases q.snoc with rfl | ⟨x, m, i, st, q, s', t'⟩
      · exact .inl (.down s t (.nil _))
      · rw [t] at t'; cases t'
        obtain ⟨rfl, _⟩ := h.one _ _ _ _ _ _ _ _ s s'
        exact .inr q

theorem At.way {l : L} {k : K} {p : Place L K} {c : C} (a : At w l k p c) : ∃ e, Way w k l e ∧
    ((p = .on e k ∧ ∃ m, w.slot e k = some ⟨m, .here c⟩) ∨ ∃ m d i b, p = .inAir d i ∧ w.slot e k = some ⟨m, .away d i⟩ ∧ w.air d i = some (b, k, c)) := by
  induction a with
  | here h => exact ⟨_, .nil _, .inl ⟨rfl, _, h⟩⟩
  | inAir h a => exact ⟨_, .nil _, .inr ⟨_, _, _, _, rfl, h, a⟩⟩
  | down h b _ ih => obtain ⟨e, q, r⟩ := ih; exact ⟨e, .down h b q, r⟩

/-- **No two accounts are in one place.** An account is born where nothing above stands for it. -/
theorem one_root (h : Inv depth w) {l l' : L} {k k' : K} {p : Place L K} {c c' : C} {st st' : State L C}
    (born : w.slot l k = some ⟨none, st⟩) (born' : w.slot l' k' = some ⟨none, st'⟩) (a : At w l k p c) (a' : At w l' k' p c') :
    l = l' ∧ k = k' := by
  obtain ⟨e, q, r⟩ := a.way
  obtain ⟨e', q', r'⟩ := a'.way
  obtain ⟨rfl, rfl⟩ : e = e' ∧ k = k' := by
    rcases r with ⟨rfl, _⟩ | ⟨_, _, _, _, rfl, s, _⟩ <;> rcases r' with ⟨e₂, _⟩ | ⟨_, _, _, _, e₂, s', _⟩ <;> cases e₂
    · exact ⟨rfl, rfl⟩
    · exact h.one _ _ _ _ _ _ _ _ s s'
  refine ⟨?_, rfl⟩
  rcases q.linear h q' with q | q
  · rcases q.snoc with rfl | ⟨_, _, _, _, _, _, t⟩
    · rfl
    · rw [born'] at t; cases t
  · rcases q.snoc with rfl | ⟨_, _, _, _, _, _, t⟩
    · rfl
    · rw [born] at t; cases t

/-- The account born at address `k` of layer `l` is `c`, wherever it is. -/
def Is (w : World L K C) (r : L × K) (c : C) : Prop := (∃ st, w.slot r.1 r.2 = some ⟨none, st⟩) ∧ ∃ p, At w r.1 r.2 p c

/-- Every account on a layer is one that was born somewhere. -/
theorem has_root (h : Inv depth w) {l : L} {k : K} {s : Slot L C} (there : w.slot l k = some s) :
    ∃ r st, w.slot r k = some ⟨none, st⟩ ∧ Way w k r l := by
  generalize e : depth l = n
  induction n using Nat.strongRecOn generalizing l s with
  | ind n ih =>
    obtain ⟨m, st⟩ := s
    cases m with
    | none => exact ⟨l, st, there, .nil _⟩
    | some i =>
      obtain ⟨_, x, m, s⟩ := h.below _ _ _ _ there
      obtain ⟨r, st', born, q⟩ := ih (depth x) (by have := (h.stands _ _ _ _ _ s).1; omega) s rfl
      refine ⟨r, st', born, ?_⟩
      clear ih born
      induction q with
      | nil => exact .down s there (.nil _)
      | down a b _ i => exact .down a b (i s)

/-- To carry `At` over a step: `G` says which slots are left. -/
theorem At.carry {G : L → K → Prop}
    (onHere : ∀ l k m c, w.slot l k = some ⟨m, .here c⟩ → G l k → ∃ p, At w' l k p c)
    (onAir : ∀ l k m d i b c, w.slot l k = some ⟨m, .away d i⟩ → w.air d i = some (b, k, c) → G l k → ∃ p, At w' l k p c)
    (onDown : ∀ l k m d i st p c, w.slot l k = some ⟨m, .away d i⟩ → w.slot d k = some ⟨some i, st⟩ → At w d k p c →
      (G d k → ∃ p, At w' d k p c) → G l k → ∃ p, At w' l k p c)
    {l : L} {k : K} {p : Place L K} {c : C} (a : At w l k p c) (g : G l k) : ∃ p, At w' l k p c := by
  induction a with
  | here h => exact onHere _ _ _ _ h g
  | inAir h a => exact onAir _ _ _ _ _ _ _ h a g
  | down h b r ih => exact onDown _ _ _ _ _ _ _ _ h b r ih g

/-- What is not a run or a birth: an account on its way, or a death of an instance. -/
def Moves (depth : L → Nat) (w w' : World L K C) : Prop := Step (fun _ => False) depth (fun _ _ _ => False) w w'

theorem Is.lands (h : Inv depth w) {l d : L} {i : Nat} {k : K} {m : Option Nat} {b : Bool} {c : C} (from_ : w.air d i = some (b, k, c))
    (shell : w.slot l k = some ⟨m, .away d i⟩) {r : L × K} {x : C} (a : Is w r x) :
    Is { w with slot := upd w.slot l k (some ⟨m, .here c⟩), air := upd w.air d i none } r x := by
  obtain ⟨⟨st, born⟩, p, a⟩ := a
  constructor
  · by_cases q : r.1 = l ∧ r.2 = k
    · obtain ⟨q₁, q₂⟩ := q
      rw [q₁, q₂, shell] at born; cases born
      exact ⟨_, by rw [q₁, q₂]; exact upd_same ..⟩
    · exact ⟨st, by dsimp only; rw [upd_other q]; exact born⟩
  · refine a.carry (G := fun _ _ => True) ?_ ?_ ?_ trivial
    · intro l' k' m' c' e _
      refine ⟨_, .here (m := m') ?_⟩
      dsimp only; rw [upd_other]
      · exact e
      · rintro ⟨rfl, rfl⟩; rw [shell] at e; cases e
    · intro l' k' m' d' i' b' c' e a _
      by_cases q : l' = l ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q
        rw [shell] at e; cases e
        rw [from_] at a; cases a
        exact ⟨_, .here (upd_same ..)⟩
      · refine ⟨_, .inAir (m := m') (d := d') (i := i') (b := b') ?_ ?_⟩
        · dsimp only; rw [upd_other q]; exact e
        · dsimp only; rw [upd_other]
          · exact a
          · rintro ⟨rfl, rfl⟩; exact q (h.one _ _ _ _ _ _ _ _ e shell)
    · intro l' k' m' d' i' st' p' c' e t a ih _
      have ne : ¬ (l' = l ∧ k' = k) := by
        rintro ⟨rfl, rfl⟩
        rw [shell] at e; cases e
        rw [(h.below _ _ _ _ t).1] at from_; cases from_
      obtain ⟨p, ih⟩ := ih trivial
      by_cases q : d' = l ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q
        rw [shell] at t; cases t
        exact ⟨p, .down (by dsimp only; rw [upd_other ne]; exact e) (upd_same ..) ih⟩
      · exact ⟨p, .down (by dsimp only; rw [upd_other ne]; exact e) (by dsimp only; rw [upd_other q]; exact t) ih⟩

/-- An account seen from anywhere but where it was below is the same after an escape. -/
theorem At.escapes (h : Inv depth w) {l d : L} {i : Nat} {k : K} {m : Option Nat} {st : State L C} (at_ : w.slot d k = some ⟨some i, st⟩)
    (shell : w.slot l k = some ⟨m, .away d i⟩) {x : L} {y : K} {p : Place L K} {c : C} (a : At w x y p c) (left : ¬ (x = d ∧ y = k)) :
    ∃ p, At { w with slot := upd (upd w.slot d k none) l k (some ⟨m, st⟩) } x y p c := by
  -- The slot below, moved up.
  have up : ∀ {l' k'} {s : Slot L C}, ¬ (l' = d ∧ k' = k) → ¬ (l' = l ∧ k' = k) → w.slot l' k' = some s →
      upd (upd w.slot d k none) l k (some ⟨m, st⟩) l' k' = some s := by
    intro l' k' s a b e; rw [upd_other b, upd_other a]; exact e
  have near := (h.stands _ _ _ _ _ shell).1
  have deeper_up : ∀ {x k'} {s : Slot L C}, depth d < depth x → w.slot x k' = some s →
      upd (upd w.slot d k none) l k (some ⟨m, st⟩) x k' = some s := fun far e =>
    up (by rintro ⟨rfl, _⟩; omega) (by rintro ⟨rfl, _⟩; omega) e
  have tail : ∀ {x k' p c}, At w x k' p c → depth d < depth x → At { w with slot := upd (upd w.slot d k none) l k (some ⟨m, st⟩) } x k' p c := by
    intro x k' p c a far
    induction a with
    | here e => exact .here (deeper_up far e)
    | inAir e a => exact .inAir (deeper_up far e) a
    | down e t _ ih =>
      have := (h.stands _ _ _ _ _ e).1
      exact .down (deeper_up far e) (deeper_up (by omega) t) (ih (by omega))
  refine a.carry (G := fun l' k' => ¬ (l' = d ∧ k' = k)) ?_ ?_ ?_ left
  · intro l' k' m' c' e g
    refine ⟨_, .here (up g ?_ e)⟩
    rintro ⟨rfl, rfl⟩; rw [shell] at e; cases e
  · intro l' k' m' d' i' b' c' e a g
    refine ⟨_, .inAir (up g ?_ e) a⟩
    rintro ⟨rfl, rfl⟩; rw [shell] at e; cases e; rw [(h.below _ _ _ _ at_).1] at a; cases a
  · intro l' k' m' d' i' st' p' c' e t a ih g
    by_cases q : d' = d ∧ k' = k
    · -- The shell itself: what it stood for is in its place.
      obtain ⟨rfl, rfl⟩ := q
      rw [at_] at t; cases t
      obtain ⟨rfl, _⟩ := h.one _ _ _ _ _ _ _ _ e shell
      rw [shell] at e; cases e
      cases a with
      | here q => rw [at_] at q; cases q; exact ⟨_, .here (upd_same ..)⟩
      | inAir q a => rw [at_] at q; cases q; exact ⟨_, .inAir (upd_same ..) a⟩
      | down q t a =>
        rw [at_] at q; cases q
        have far := (h.stands _ _ _ _ _ at_).1
        exact ⟨_, .down (upd_same ..) (deeper_up far t) (tail a far)⟩
    · obtain ⟨p, ih⟩ := ih q
      have ne : ¬ (l' = l ∧ k' = k) := by rintro ⟨rfl, rfl⟩; rw [shell] at e; cases e; exact q ⟨rfl, rfl⟩
      by_cases q' : d' = l ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q'
        rw [shell] at t; cases t
        exact ⟨p, .down (up g ne e) (upd_same ..) ih⟩
      · exact ⟨p, .down (up g ne e) (up q q' t) ih⟩

theorem Is.moves (h : Inv depth w) (s : Moves depth w w') {r : L × K} {x : C} (a : Is w r x) : Is w' r x := by
  cases s with
  | run _ _ _ _ no => exact no.elim
  | born _ _ _ _ _ no => exact no.elim
  | die d =>
    obtain ⟨born, p, a⟩ := a
    exact ⟨born, At.carry (w := w) (w' := { w with dead := fun x => x = d || w.dead x }) (G := fun _ _ => True) (fun _ _ _ _ e _ => ⟨_, .here e⟩) (fun _ _ _ _ _ _ _ e a _ => ⟨_, .inAir e a⟩)
      (fun _ _ _ _ _ _ _ _ e t _ ih _ => (ih trivial).imp fun _ ih => .down e t ih) a trivial⟩
  | leave l d i k m c alive deeper at_ fresh =>
    obtain ⟨⟨st, born⟩, p, a⟩ := a
    constructor
    · by_cases q : r.1 = l ∧ r.2 = k
      · obtain ⟨q₁, q₂⟩ := q
        rw [q₁, q₂, at_] at born; cases born
        exact ⟨_, by rw [q₁, q₂]; exact upd_same ..⟩
      · exact ⟨st, by dsimp only; rw [upd_other q]; exact born⟩
    · refine a.carry (G := fun _ _ => True) ?_ ?_ ?_ trivial
      · intro l' k' m' c' e _
        by_cases q : l' = l ∧ k' = k
        · obtain ⟨rfl, rfl⟩ := q
          rw [at_] at e; cases e
          exact ⟨_, .inAir (upd_same ..) (upd_same ..)⟩
        · exact ⟨_, .here (m := m') (by dsimp only; rw [upd_other q]; exact e)⟩
      · intro l' k' m' d' i' b' c' e a _
        refine ⟨_, .inAir (m := m') (d := d') (i := i') (b := b') ?_ ?_⟩
        · dsimp only; rw [upd_other]
          · exact e
          · rintro ⟨rfl, rfl⟩; rw [at_] at e; cases e
        · dsimp only; rw [upd_other]
          · exact a
          · rintro ⟨rfl, rfl⟩; exact fresh _ _ _ e
      · intro l' k' m' d' i' st' p' c' e t a ih _
        obtain ⟨p, ih⟩ := ih trivial
        have ne : ¬ (l' = l ∧ k' = k) := by rintro ⟨rfl, rfl⟩; rw [at_] at e; cases e
        by_cases q : d' = l ∧ k' = k
        · obtain ⟨rfl, rfl⟩ := q
          rw [at_] at t; cases t
          exact ⟨p, .down (by dsimp only; rw [upd_other ne]; exact e) (upd_same ..) ih⟩
        · exact ⟨p, .down (by dsimp only; rw [upd_other ne]; exact e) (by dsimp only; rw [upd_other q]; exact t) ih⟩
  | arrive d i k c alive from_ free =>
    obtain ⟨⟨st, born⟩, p, a⟩ := a
    have some_ : ∀ {l' k' s}, w.slot l' k' = some s → upd w.slot d k (some ⟨some i, .here c⟩) l' k' = some s := by
      intro l' k' s e; rw [upd_other]
      · exact e
      · rintro ⟨rfl, rfl⟩; rw [free] at e; cases e
    refine ⟨⟨st, some_ born⟩, a.carry (G := fun _ _ => True) ?_ ?_ ?_ trivial⟩
    · intro l' k' m' c' e _; exact ⟨_, .here (some_ e)⟩
    · intro l' k' m' d' i' b' c' e a _
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        rw [from_] at a; cases a
        exact ⟨_, .down (some_ e) (upd_same ..) (.here (upd_same ..))⟩
      · exact ⟨_, .inAir (b := b') (some_ e) (by dsimp only; rw [upd_other q]; exact a)⟩
    · intro l' k' m' d' i' st' p' c' e t a ih _
      obtain ⟨p, ih⟩ := ih trivial
      exact ⟨p, .down (some_ e) (some_ t) ih⟩
  | bounce d i k c alive from_ taken =>
    obtain ⟨born, p, a⟩ := a
    refine ⟨born, a.carry (G := fun _ _ => True) ?_ ?_ ?_ trivial⟩
    · intro l' k' m' c' e _; exact ⟨_, .here e⟩
    · intro l' k' m' d' i' b' c' e a _
      by_cases q : d' = d ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := q
        rw [from_] at a; cases a
        exact ⟨_, .inAir e (upd_same ..)⟩
      · exact ⟨_, .inAir (b := b') e (by dsimp only; rw [upd_other q]; exact a)⟩
    · intro l' k' m' d' i' st' p' c' e t a ih _
      obtain ⟨p, ih⟩ := ih trivial
      exact ⟨p, .down e t ih⟩
  | lift d i k c alive at_ =>
    obtain ⟨⟨st, born⟩, p, a⟩ := a
    obtain ⟨none_, l₀, m₀, s₀⟩ := h.below _ _ _ _ at_
    have left : ¬ (r.1 = d ∧ r.2 = k) := by rintro ⟨q₁, q₂⟩; rw [q₁, q₂, at_] at born; cases born
    refine ⟨⟨st, by dsimp only; rw [upd_other left]; exact born⟩, a.carry (G := fun l' k' => ¬ (l' = d ∧ k' = k)) ?_ ?_ ?_ left⟩
    · intro l' k' m' c' e g; exact ⟨_, .here (m := m') (by dsimp only; rw [upd_other g]; exact e)⟩
    · intro l' k' m' d' i' b' c' e a g
      refine ⟨_, .inAir (b := b') (m := m') (d := d') (i := i') (by dsimp only; rw [upd_other g]; exact e) ?_⟩
      dsimp only; rw [upd_other]
      · exact a
      · rintro ⟨rfl, rfl⟩; rw [none_] at a; cases a
    · intro l' k' m' d' i' st' p' c' e t a ih g
      by_cases q : d' = d ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := q
        rw [at_] at t; cases t
        cases a with
        | here q => rw [at_] at q; cases q; exact ⟨_, .inAir (m := m') (by dsimp only; rw [upd_other g]; exact e) (upd_same ..)⟩
        | inAir q => rw [at_] at q; cases q
        | down q => rw [at_] at q; cases q
      · obtain ⟨p, ih⟩ := ih q
        exact ⟨p, .down (m := m') (by dsimp only; rw [upd_other g]; exact e) (by dsimp only; rw [upd_other q]; exact t) ih⟩
  | land l d i k m c from_ shell => exact Is.lands h from_ shell a
  | reclaim l d i k m c dead from_ shell => exact Is.lands h from_ shell a
  | escape l d i k m st dead at_ shell =>
    obtain ⟨⟨st₀, born⟩, p, a⟩ := a
    have left : ¬ (r.1 = d ∧ r.2 = k) := by rintro ⟨q₁, q₂⟩; rw [q₁, q₂, at_] at born; cases born
    refine ⟨?_, a.escapes h at_ shell left⟩
    by_cases q : r.1 = l ∧ r.2 = k
    · obtain ⟨q₁, q₂⟩ := q
      rw [q₁, q₂, shell] at born; cases born
      exact ⟨_, by rw [q₁, q₂]; exact upd_same ..⟩
    · exact ⟨st₀, by dsimp only; rw [upd_other q, upd_other left]; exact born⟩

/-- A move makes no account: whatever was born and is there after was there before. -/
theorem Moves.born (s : Moves depth w w') {l : L} {k : K} {st' : State L C} (b : w'.slot l k = some ⟨none, st'⟩) :
    ∃ st, w.slot l k = some ⟨none, st⟩ := by
  cases s with
  | run _ _ _ _ no => exact no.elim
  | born _ _ _ _ _ no => exact no.elim
  | leave => dsimp only at b; grind
  | arrive => dsimp only at b; grind
  | bounce => exact ⟨_, b⟩
  | lift => dsimp only at b; grind
  | land => dsimp only at b; grind
  | die => exact ⟨_, b⟩
  | reclaim => dsimp only at b; grind
  | escape => dsimp only at b; grind

/-- **Moving changes nothing**: before and after a move the accounts are the same ones, each with the same content. -/
theorem moving_changes_nothing (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) (s : Moves depth w w') (r : L × K) (c : C) :
    Is w r c ↔ Is w' r c := by
  refine ⟨fun a => a.moves h s, fun ⟨⟨st, born⟩, p, a⟩ => ?_⟩
  obtain ⟨st₀, b₀⟩ := Moves.born s born
  obtain ⟨p₀, c₀, a₀, _⟩ := one_place h deep b₀
  obtain ⟨_, p₁, a₁⟩ := Is.moves h s ⟨⟨_, b₀⟩, _, a₀⟩
  obtain ⟨_, _, _, u⟩ := one_place (Inv.step h s) deep born
  rw [(u _ _ a).2, ← (u _ _ a₁).2]
  exact ⟨⟨_, b₀⟩, _, a₀⟩

theorem Way.at {k : K} {a b : L} (h : Way w k a b) {p : Place L K} {c : C} (r : At w b k p c) : At w a k p c := by
  induction h with
  | nil => exact r
  | down s t _ ih => exact .down s t (ih r)

/-- Where an account is stays through a run; what it is changes only if the run was given it. -/
theorem At.run {l : L} {rs : List (Change K C)} (once : (rs.map (·.1)).Nodup) (there : ∀ r ∈ rs, ∃ m, w.slot l r.1 = some ⟨m, .here r.2.1⟩)
    {x : L} {k : K} {p : Place L K} {c : C} (a : At w x k p c) : ∃ c₁, At { w with slot := ran w.slot l rs } x k p c₁ ∧
      ((p = .on l k ∧ (k, c, c₁) ∈ rs) ∨ (c₁ = c ∧ ¬ (p = .on l k ∧ k ∈ rs.map (·.1)))) := by
  have at_ := fun x y => ran_at l rs w.slot x y once there
  have shell : ∀ {x k m d i}, w.slot x k = some ⟨m, .away d i⟩ → ran w.slot l rs x k = some ⟨m, .away d i⟩ := by
    intro x k m d i e
    refine ((at_ x k).2 ?_).trans e
    rintro rfl q
    obtain ⟨r, m', rfl⟩ := List.mem_map.1 q
    obtain ⟨_, t⟩ := there r m'
    rw [t] at e; cases e
  induction a with
  | @here x k m c h =>
    by_cases q : x = l ∧ k ∈ rs.map (·.1)
    · obtain ⟨rfl, q⟩ := q
      obtain ⟨⟨k, c₀, c'⟩, mem, rfl⟩ := List.mem_map.1 q
      obtain ⟨m', t, t'⟩ := (at_ x k).1 _ mem
      dsimp only at t t' h ⊢
      rw [h] at t; cases t
      exact ⟨c', .here t', .inl ⟨rfl, mem⟩⟩
    · refine ⟨c, .here (((at_ x k).2 fun e m => q ⟨e, m⟩).trans h), .inr ⟨rfl, ?_⟩⟩
      rintro ⟨e, m⟩; cases e; exact q ⟨rfl, m⟩
  | inAir h a => exact ⟨_, .inAir (shell h) a, .inr ⟨rfl, by rintro ⟨e, _⟩; cases e⟩⟩
  | @down x d k m i st p c h t _ ih =>
    obtain ⟨c₁, a, r⟩ := ih
    have : ∃ st', ran w.slot l rs d k = some ⟨some i, st'⟩ := by
      rcases ran_slot once there d k with e | ⟨m', _, c', _, _, e, e'⟩
      · exact ⟨st, e.trans t⟩
      · rw [e] at t; cases t; exact ⟨_, e'⟩
    obtain ⟨_, t'⟩ := this
    exact ⟨c₁, .down (shell h) t' a, r⟩

/-- **A run is a run.** The accounts a run on some layer is given are accounts born somewhere, `rs'` by name; it does to them, by the
same `Runs`, what it does on a ledger without layers, and to no other account anything. -/
theorem a_run_is_a_run (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {l : L} {rs : List (Change K C)}
    (once : (rs.map (·.1)).Nodup) (there : ∀ r ∈ rs, ∃ m, w.slot l r.1 = some ⟨m, .here r.2.1⟩) :
    ∃ rs' : List (Change (L × K) C), rs'.map (fun x => (x.1.2, x.2)) = rs ∧ (rs'.map (·.1)).Nodup ∧
      (∀ x ∈ rs', Way w x.1.2 x.1.1 l ∧ Is w x.1 x.2.1 ∧ Is { w with slot := ran w.slot l rs } x.1 x.2.2) ∧
      ∀ r c, r ∉ rs'.map (·.1) → (Is w r c ↔ Is { w with slot := ran w.slot l rs } r c) := by
  have names : ∃ F : Change K C → L, ∀ r ∈ rs, ∃ st, w.slot (F r) r.1 = some ⟨none, st⟩ ∧ Way w r.1 (F r) l := by
    have : ∀ r, ∃ x, r ∈ rs → ∃ st, w.slot x r.1 = some ⟨none, st⟩ ∧ Way w r.1 x l := by
      intro r
      by_cases q : r ∈ rs
      · obtain ⟨m, t⟩ := there r q
        obtain ⟨x, st, b, y⟩ := has_root h t
        exact ⟨x, fun _ => ⟨st, b, y⟩⟩
      · exact ⟨l, fun q' => absurd q' q⟩
    exact ⟨fun r => Classical.choose (this r), fun r => Classical.choose_spec (this r)⟩
  obtain ⟨F, hF⟩ := names
  have born : ∀ {x k st}, w.slot x k = some ⟨none, st⟩ → ∃ st, ran w.slot l rs x k = some ⟨none, st⟩ := by
    intro x k st e
    rcases ran_slot once there x k with q | ⟨_, _, _, _, _, q, q'⟩
    · exact ⟨st, q.trans e⟩
    · rw [q] at e; cases e; exact ⟨_, q'⟩
  have inv' : Inv depth { w with slot := ran w.slot l rs } := h.contents fun x y => (ran_slot once there x y).imp_right
    fun ⟨m, c, c', _, _, a, b⟩ => ⟨m, c, c', a, b⟩
  -- An account that the run was given is one of those named.
  have named : ∀ {r : L × K} {st c}, w.slot r.1 r.2 = some ⟨none, st⟩ → At w r.1 r.2 (.on l r.2) c → r.2 ∈ rs.map (·.1) →
      r ∈ (rs.map fun r => (((F r, r.1), r.2) : Change (L × K) C)).map (·.1) := by
    intro r st c b a m
    obtain ⟨x, m, e⟩ := List.mem_map.1 m
    obtain ⟨_, b', y⟩ := hF x m
    obtain ⟨_, t⟩ := there x m
    rw [List.map_map]
    refine List.mem_map.2 ⟨x, m, ?_⟩
    have a' := y.at (.here t)
    rw [← e] at a b
    exact Prod.ext (one_root h b' b a' a).1 e
  refine ⟨rs.map fun r => ((F r, r.1), r.2), by simp [List.map_map, Function.comp_def], ?_, ?_, ?_⟩
  · rw [List.map_map]
    have : ((rs.map fun r => (F r, r.1)).map (·.2)).Nodup := by simpa [List.map_map, Function.comp_def] using once
    exact List.Pairwise.of_map _ (fun a b ne e => ne (congrArg Prod.snd e)) this
  · intro x mx
    obtain ⟨r, m, rfl⟩ := List.mem_map.1 mx
    obtain ⟨st, b, y⟩ := hF r m
    obtain ⟨_, t⟩ := there r m
    have a := y.at (.here t)
    refine ⟨y, ⟨⟨st, b⟩, _, a⟩, born b, ?_⟩
    obtain ⟨c₁, a', q⟩ := a.run once there
    rcases q with ⟨_, m'⟩ | ⟨_, no⟩
    · have : (r.1, r.2.1, c₁) = r := by
        have key : ∀ {l : List (Change K C)}, (l.map (·.1)).Nodup → ∀ {x y}, x ∈ l → y ∈ l → x.1 = y.1 → x = y := by
          intro l
          induction l with
          | nil => intro _ x _ hx; cases hx
          | cons z l ih =>
            intro nd x y hx hy e
            simp only [List.map_cons, List.nodup_cons] at nd
            rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
            · rfl
            · exact absurd (e ▸ List.mem_map_of_mem (f := (·.1)) hy') nd.1
            · exact absurd (e ▸ List.mem_map_of_mem (f := (·.1)) hx') nd.1
            · exact ih nd.2 hx' hy' e
        exact key once m' m rfl
      have e : c₁ = r.2.2 := congrArg (·.2.2) this
      exact ⟨_, e ▸ a'⟩
    · exact absurd ⟨rfl, List.mem_map_of_mem m⟩ no
  · intro r c out
    have same : ∀ {c₀}, Is w r c₀ → Is { w with slot := ran w.slot l rs } r c₀ := by
      rintro c₀ ⟨⟨st, b⟩, p, a⟩
      obtain ⟨c₁, a', q⟩ := a.run once there
      rcases q with ⟨rfl, m⟩ | ⟨rfl, _⟩
      · exact absurd (named b a (List.mem_map_of_mem m)) out
      · exact ⟨born b, _, a'⟩
    refine ⟨same, fun ⟨⟨st, b⟩, p, a⟩ => ?_⟩
    have : ∃ st, w.slot r.1 r.2 = some ⟨none, st⟩ := by
      rcases ran_slot once there r.1 r.2 with q | ⟨_, _, _, _, _, q, q'⟩
      · exact ⟨st, q.symm.trans b⟩
      · dsimp only at b; rw [q'] at b; cases b; exact ⟨_, q⟩
    obtain ⟨st₀, b₀⟩ := this
    obtain ⟨p₀, c₀, a₀, _⟩ := one_place h deep b₀
    obtain ⟨_, p₁, a₁⟩ := same ⟨⟨_, b₀⟩, _, a₀⟩
    obtain ⟨_, _, _, u⟩ := one_place inv' deep b
    rw [(u _ _ a).2, ← (u _ _ a₁).2]
    exact ⟨⟨_, b₀⟩, _, a₀⟩

/-! ## The way home -/

inductive Steps (Runs : List (Change K C) → Prop) (depth : L → Nat) (may : L → Option C → C → Prop) : World L K C → World L K C → Prop where
  | nil (w : World L K C) : Steps Runs depth may w w
  | cons {w w' w'' : World L K C} (s : Step Runs depth may w w') (rest : Steps Runs depth may w' w'') : Steps Runs depth may w w''

/-- **What went down can come home.** When every instance below layer `l` is dead, moves alone put each account that left `l` back at its
address there, as it last was. None of them asks for anything but the last state of the dead: no program, no key, no committee. -/
theorem can_come_home (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {l : L} (dead : ∀ d, depth l < depth d → w.dead d = true)
    {k : K} {m : Option Nat} {st : State L C} (there : w.slot l k = some ⟨m, st⟩) {p : Place L K} {c : C} (a : At w l k p c) :
    ∃ w', Steps (fun _ => False) depth (fun _ _ _ => False) w w' ∧ w'.slot l k = some ⟨m, .here c⟩ := by
  -- How far down what the shell stands for is.
  generalize e : (match st with | .here _ => 0 | .away d _ => N - depth d) = n
  induction n using Nat.strongRecOn generalizing w st p with
  | ind n ih =>
    cases st with
    | here c' =>
      cases a with
      | here q => rw [there] at q; cases q; exact ⟨w, .nil w, there⟩
      | inAir q => rw [there] at q; cases q
      | down q => rw [there] at q; cases q
    | away d i =>
      have far := (h.stands _ _ _ _ _ there).1
      have dd := dead d far
      cases a with
      | here q => rw [there] at q; cases q
      | @inAir _ _ _ _ _ b _ q a =>
        rw [there] at q; cases q
        cases b with
        | true => exact ⟨_, .cons (.land w l d i k m c a there) (.nil _), upd_same ..⟩
        | false => exact ⟨_, .cons (.reclaim w l d i k m c dd a there) (.nil _), upd_same ..⟩
      | @down _ _ _ _ _ st' _ _ q t a =>
        rw [there] at q; cases q
        obtain ⟨p', a'⟩ := (At.down there t a).escapes h t there (by rintro ⟨rfl, _⟩; omega)
        obtain ⟨w', ss, r⟩ := ih _ (by
          cases st' with
          | here => show 0 < _; have := deep d; subst e; dsimp only; omega
          | away d' i' =>
            have := (h.stands _ _ _ _ _ t).1
            have := deep d'; have := deep d; subst e; dsimp only; omega) (h.escapes t there) (st := st') dead (upd_same ..) a' rfl
        exact ⟨w', .cons (.escape w l d i k m st' dd t there) ss, r⟩

/-! ## One account an address -/

/-- What was born on a layer below the first, and is there, is no account of a program that moves. -/
def NoneBelow (depth : L → Nat) (Moving : C → Prop) (w : World L K C) : Prop := ∀ r c, 0 < depth r.1 → Is w r c → ¬ Moving c

/-- The rule on the layers below the first: an account of a program that moves is made from no other. It came down. -/
def Comes (depth : L → Nat) (may : L → Option C → C → Prop) (Moving : C → Prop) : Prop :=
  ∀ l o c, 0 < depth l → may l o c → Moving c → ∃ c₀, o = some c₀ ∧ Moving c₀

theorem Is.unique (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {r : L × K} {c c' : C} (a : Is w r c) (b : Is w r c') : c = c' := by
  obtain ⟨⟨_, q⟩, _, a⟩ := a
  obtain ⟨_, _, b⟩ := b
  obtain ⟨_, _, _, u⟩ := one_place h deep q
  rw [(u _ _ a).2, (u _ _ b).2]

theorem NoneBelow.step (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {Moving : C → Prop} (rule : Comes depth may Moving)
    (nb : NoneBelow depth Moving w) (s : Step Runs depth may w w') : NoneBelow depth Moving w' := by
  have moves : Moves depth w w' → NoneBelow depth Moving w' := fun s r c d a => nb r c d ((moving_changes_nothing h deep s r c).2 a)
  cases s with
  | run l rs alive once runs there fit =>
    obtain ⟨rs', names, _, given, others⟩ := a_run_is_a_run h deep once there
    intro r c d a
    by_cases m : r ∈ rs'.map (·.1)
    · obtain ⟨⟨r, c₀, c'⟩, mr, rfl⟩ := List.mem_map.1 m
      obtain ⟨y, b, b'⟩ := given _ mr
      have inv' : Inv depth { w with slot := ran w.slot l rs } := h.contents fun x y => (ran_slot once there x y).imp_right
        fun ⟨m, c, c', _, _, a, b⟩ => ⟨m, c, c', a, b⟩
      obtain rfl := a.unique inv' deep b'
      have mem : (r.2, c₀, c) ∈ rs := by rw [← names]; exact List.mem_map.2 ⟨_, mr, rfl⟩
      -- The run was on a layer below the first as well.
      have low : 0 < depth l := by
        have down : ∀ {a b : L}, Way w r.2 a b → depth a ≤ depth b := by
          intro a b y
          induction y with
          | nil => exact Nat.le_refl _
          | down q _ _ ih => have := (h.stands _ _ _ _ _ q).1; omega
        exact Nat.lt_of_lt_of_le d (down y)
      intro mv
      obtain ⟨c₁, e, mv⟩ := rule _ _ _ low (fit _ mem) mv
      cases e
      exact nb r _ d b mv
    · exact nb r c d ((others r c m).2 a)
  | born l k c alive free fit =>
    intro r x d a
    have inv' : Inv depth { w with slot := upd w.slot l k (some ⟨none, .here c⟩) } := h.step (Runs := Runs) (.born w l k c alive free fit)
    have old : ∀ {l' k' s}, w.slot l' k' = some s → upd w.slot l k (some ⟨none, .here c⟩) l' k' = some s := by
      intro l' k' s e; rw [upd_other]
      · exact e
      · rintro ⟨rfl, rfl⟩; rw [free] at e; cases e
    by_cases q : r.1 = l ∧ r.2 = k
    · obtain ⟨q₁, q₂⟩ := q
      have here : Is { w with slot := upd w.slot l k (some ⟨none, .here c⟩) } r c := by
        have e : upd w.slot l k (some ⟨none, .here c⟩) r.1 r.2 = some ⟨none, .here c⟩ := by rw [q₁, q₂]; exact upd_same ..
        exact ⟨⟨_, e⟩, _, .here e⟩
      obtain rfl := a.unique inv' deep here
      intro mv
      obtain ⟨_, e, _⟩ := rule _ _ _ (q₁ ▸ d) fit mv
      cases e
    · obtain ⟨⟨st, b⟩, p, a⟩ := a
      dsimp only at b; rw [upd_other q] at b
      obtain ⟨p₀, c₀, a₀, _⟩ := one_place h deep b
      obtain ⟨p₁, a₁⟩ : ∃ p, At { w with slot := upd w.slot l k (some ⟨none, .here c⟩) } r.1 r.2 p c₀ :=
        At.carry (w := w) (w' := { w with slot := upd w.slot l k (some ⟨none, .here c⟩) }) (G := fun _ _ => True)
          (fun _ _ _ _ e _ => ⟨_, .here (old e)⟩) (fun _ _ _ _ _ _ _ e a _ => ⟨_, .inAir (old e) a⟩)
          (fun _ _ _ _ _ _ _ _ e t _ ih _ => (ih trivial).imp fun _ ih => .down (old e) (old t) ih) a₀ trivial
      obtain ⟨_, _, _, u⟩ := one_place inv' deep (old b)
      rw [(u _ _ a).2, ← (u _ _ a₁).2]
      exact nb r _ d ⟨⟨_, b⟩, _, a₀⟩
  | leave l d i k m c a b e f => exact moves (.leave w l d i k m c a b e f)
  | arrive d i k c a b e => exact moves (.arrive w d i k c a b e)
  | bounce d i k c a b e => exact moves (.bounce w d i k c a b e)
  | lift d i k c a b => exact moves (.lift w d i k c a b)
  | land l d i k m c a b => exact moves (.land w l d i k m c a b)
  | die d => exact moves (.die w d)
  | reclaim l d i k m c a b e => exact moves (.reclaim w l d i k m c a b e)
  | escape l d i k m st a b e => exact moves (.escape w l d i k m st a b e)

theorem NoneBelow.steps (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {Moving : C → Prop} (rule : Comes depth may Moving)
    (nb : NoneBelow depth Moving w) (s : Steps Runs depth may w w') : NoneBelow depth Moving w' := by
  induction s with
  | nil => exact nb
  | cons s _ ih => exact ih (h.step s) (nb.step h deep rule s)

/-- No account anywhere, nothing on its way, every layer alive. -/
def empty : World L K C := ⟨fun _ _ => none, fun _ _ => none, fun _ => false⟩

theorem empty_inv : Inv depth (empty : World L K C) := by constructor <;> intros <;> simp_all [empty]

theorem empty_noneBelow {Moving : C → Prop} : NoneBelow depth Moving (empty : World L K C) := by
  rintro r c _ ⟨⟨_, there⟩, _⟩
  cases there

/-- **So it is of every world that the layers come to.** From the empty one, where only accounts of programs that do not move are made below the first layer. -/
theorem reached_noneBelow {N : Nat} (deep : ∀ l, depth l < N) {Moving : C → Prop} (rule : Comes depth may Moving)
    (s : Steps Runs depth may empty w) : NoneBelow depth Moving w :=
  empty_noneBelow.steps empty_inv deep rule s

/-- **One account an address.** `top` is the first layer. With the rule kept, two accounts of programs that move, at one address on whatever
layers, are one account. -/
theorem one_account_an_address (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {top : L} (first : ∀ l, depth l = 0 → l = top)
    {Moving : C → Prop} (nb : NoneBelow depth Moving w) {l l' : L} {k : K} {c c' : C} (a : Is w (l, k) c) (a' : Is w (l', k) c')
    (mv : Moving c) (mv' : Moving c') : l = l' ∧ c = c' := by
  have e : l = top := first l (Nat.eq_zero_of_not_pos fun d => nb _ _ d a mv)
  have e' : l' = top := first l' (Nat.eq_zero_of_not_pos fun d => nb _ _ d a' mv')
  subst e; subst e'
  exact ⟨rfl, a.unique h deep a'⟩

/-! ## Numbers -/

/-- Every departure to `d` so far had a number less than `n d`. -/
def Under (n : L → Nat) (w : World L K C) : Prop := ∀ l k m d i, w.slot l k = some ⟨m, .away d i⟩ → i < n d

/-- An instance that counts its departures gives each a number of its own. -/
theorem Under.fresh {n : L → Nat} (u : Under n w) (d : L) : ∀ l k m, w.slot l k ≠ some ⟨m, .away d (n d)⟩ :=
  fun _ _ _ e => Nat.lt_irrefl _ (u _ _ _ _ _ e)

/-- Steps where each instance counts the departures to it: `n d` of them so far, which is the next one's number. -/
inductive Counted (Runs : List (Change K C) → Prop) (depth : L → Nat) (may : L → Option C → C → Prop) :
    (L → Nat) → World L K C → (L → Nat) → World L K C → Prop where
  | nil (n : L → Nat) (w : World L K C) : Counted Runs depth may n w n w
  | leave {n n' : L → Nat} {w' : World L K C} (w : World L K C) (l d : L) (k : K) (m : Option Nat) (c : C) (alive : w.dead l = false ∧ w.dead d = false)
      (deeper : depth l < depth d) (at_ : w.slot l k = some ⟨m, .here c⟩)
      (rest : Counted Runs depth may (fun x => if x = d then n x + 1 else n x)
        { w with slot := upd w.slot l k (some ⟨m, .away d (n d)⟩), air := upd w.air d (n d) (some (false, k, c)) } n' w') :
      Counted Runs depth may n w n' w'
  | other {n n' : L → Nat} {w w' w'' : World L K C} (s : Step Runs depth may w w')
      (stays : ∀ l d i k m c, w' ≠ { w with slot := upd w.slot l k (some ⟨m, .away d i⟩), air := upd w.air d i (some (false, k, c)) })
      (rest : Counted Runs depth may n w' n' w'') : Counted Runs depth may n w n' w''

theorem Under.leave {n : L → Nat} (u : Under n w) (l d : L) (k : K) (m : Option Nat) (a : L → Nat → Option (Bool × K × C)) :
    Under (fun x => if x = d then n x + 1 else n x) { w with slot := upd w.slot l k (some ⟨m, .away d (n d)⟩), air := a } := by
  intro l' k' m' d' i e
  have grown : n d' ≤ if d' = d then n d' + 1 else n d' := by split <;> omega
  by_cases q : l' = l ∧ k' = k
  · obtain ⟨rfl, rfl⟩ := q
    have e : upd w.slot l' k' (some ⟨m, .away d (n d)⟩) l' k' = some ⟨m', .away d' i⟩ := e
    rw [upd_same] at e
    cases e
    simp
  · have e : upd w.slot l k (some ⟨m, .away d (n d)⟩) l' k' = some ⟨m', .away d' i⟩ := e
    rw [upd_other q] at e
    exact Nat.lt_of_lt_of_le (u _ _ _ _ _ e) grown

/-- What is away after a step that is no departure was away before it, under the same number. -/
theorem Step.away_before (s : Step Runs depth may w w')
    (stays : ∀ l d i k m c, w' ≠ { w with slot := upd w.slot l k (some ⟨m, .away d i⟩), air := upd w.air d i (some (false, k, c)) })
    {l : L} {k : K} {m : Option Nat} {d : L} {i : Nat} (e : w'.slot l k = some ⟨m, .away d i⟩) : ∃ l' k' m', w.slot l' k' = some ⟨m', .away d i⟩ := by
  have put : ∀ {f : L → K → Option (Slot L C)} {l₀ : L} {k₀ : K} {v : Option (Slot L C)}, upd f l₀ k₀ v l k = some ⟨m, .away d i⟩ →
      v = some ⟨m, .away d i⟩ ∨ f l k = some ⟨m, .away d i⟩ := by
    intro f l₀ k₀ v e
    by_cases q : l = l₀ ∧ k = k₀
    · obtain ⟨rfl, rfl⟩ := q; rw [upd_same] at e; exact .inl e
    · rw [upd_other q] at e; exact .inr e
  cases s with
  | run l₀ rs alive once runs there fit =>
    rcases ran_slot once there l k with q | ⟨_, _, c', _, _, _, b⟩
    · exact ⟨l, k, m, q ▸ e⟩
    · have e : ran w.slot l₀ rs l k = some ⟨m, .away d i⟩ := e
      rw [b] at e; cases e
  | born l₀ k₀ c alive free fit => rcases put e with v | q; · cases v
                                   exact ⟨l, k, m, q⟩
  | leave l₀ d₀ i₀ k₀ m₀ c alive deeper at_ fresh => exact absurd rfl (stays l₀ d₀ i₀ k₀ m₀ c)
  | arrive d₀ i₀ k₀ c alive from_ free => rcases put e with v | q; · cases v
                                          exact ⟨l, k, m, q⟩
  | bounce d₀ i₀ k₀ c alive from_ taken => exact ⟨l, k, m, e⟩
  | lift d₀ i₀ k₀ c alive at_ => rcases put e with v | q; · cases v
                                 exact ⟨l, k, m, q⟩
  | land l₀ d₀ i₀ k₀ m₀ c from_ shell => rcases put e with v | q; · cases v
                                         exact ⟨l, k, m, q⟩
  | die d₀ => exact ⟨l, k, m, e⟩
  | reclaim l₀ d₀ i₀ k₀ m₀ c dead from_ shell => rcases put e with v | q; · cases v
                                                 exact ⟨l, k, m, q⟩
  | escape l₀ d₀ i₀ k₀ m₀ st dead at_ shell =>
    rcases put e with v | q
    · cases v; exact ⟨d₀, k₀, _, at_⟩
    · rcases put q with v | q
      · cases v
      · exact ⟨l, k, m, q⟩

theorem Under.counted {n n' : L → Nat} (u : Under n w) (s : Counted Runs depth may n w n' w') : Under n' w' := by
  induction s with
  | nil => exact u
  | leave w l d k m c _ _ _ _ ih => exact ih (u.leave l d k m _)
  | other s stays _ ih =>
    exact ih fun l k m d i e => let ⟨l', k', m', q⟩ := s.away_before stays e; u l' k' m' d i q

/-- **Counting is enough**: steps that count departures are steps, each under a number that no other is away under. -/
theorem Counted.steps {n n' : L → Nat} (s : Counted Runs depth may n w n' w') : Under n w → Steps Runs depth may w w' := by
  induction s with
  | nil => exact fun _ => .nil _
  | leave w l d k m c alive deeper at_ _ ih => exact fun u => .cons (.leave w l d _ k m c alive deeper at_ (u.fresh d)) (ih (u.leave l d k m _))
  | other s stays _ ih =>
    exact fun u => .cons s (ih fun l k m d i e => let ⟨l', k', m', q⟩ := s.away_before stays e; u l' k' m' d i q)

theorem empty_under (n : L → Nat) : Under n (empty : World L K C) := fun _ _ _ _ _ e => nomatch e

/-- In every world that counted steps come to from the empty one, all that is away is under a number that was counted. -/
theorem reached_under {n n' : L → Nat} (s : Counted Runs depth may n empty n' w) : Under n' w := (empty_under n).counted s

/-- **The number an account has is number enough.** Where all that goes to `d` goes from one layer `l` (an instance is settled on one), and each
goes under the number it came to `l` under, no other is away under it. So one number goes with an account all the way down, and the digest
that has it is the same on every layer below the first. -/
theorem own_number_is_fresh (h : Inv depth w) {l d : L} {k : K} {i : Nat} {c : C} (at_ : w.slot l k = some ⟨some i, .here c⟩)
    (one_way : ∀ l' k' m' j, w.slot l' k' = some ⟨m', .away d j⟩ → l' = l ∧ m' = some j) : ∀ l' k' m', w.slot l' k' ≠ some ⟨m', .away d i⟩ := by
  intro l' k' m' e
  obtain ⟨rfl, rfl⟩ := one_way _ _ _ _ e
  obtain ⟨_, x, m, s⟩ := h.below _ _ _ _ at_
  obtain ⟨_, y, m₁, s'⟩ := h.below _ _ _ _ e
  obtain ⟨_, rfl⟩ := h.one _ _ _ _ _ _ _ _ s s'
  rw [at_] at e; cases e

/-! ## Why the rules are what they are

Two layers, one address, accounts that are numbers. -/

namespace Example

/-- Nothing anywhere. -/
def nothing : World Nat Unit Nat := ⟨fun _ _ => none, fun _ _ => none, fun _ => false⟩

theorem nothing_inv : Inv id nothing := by
  constructor <;> intros <;> simp_all [nothing]

/-- An account 5 of the first layer at the address where the second has an account 7, both born there. -/
def twice : World Nat Unit Nat :=
  { nothing with slot := upd (upd nothing.slot 0 () (some ⟨none, .here 5⟩)) 1 () (some ⟨none, .here 7⟩) }

/-- Without the rule `Comes`, a program that anybody may call to make its account at an address has two there, on two layers. -/
#tooth tooth_born_below_doubles : Steps (fun _ => False) id (fun _ _ _ => True) nothing twice ∧ Is twice (0, ()) 5 ∧ Is twice (1, ()) 7 := by
  refine ⟨.cons (.born nothing 0 () 5 rfl rfl trivial) (.cons (.born _ 1 () 7 rfl rfl trivial) (.nil _)), ⟨⟨_, rfl⟩, _, .here rfl⟩, ⟨⟨_, rfl⟩, _, .here rfl⟩⟩

/-- Landing by the address alone, as a payment is claimed. -/
def landUnnumbered (w : World Nat Unit Nat) (i : Nat) : World Nat Unit Nat :=
  match w.air 1 i, w.slot 0 () with
  | some (true, _, c), some ⟨m, .away _ _⟩ => { w with slot := upd w.slot 0 () (some ⟨m, .here c⟩), air := upd w.air 1 i none }
  | _, _ => w

/-- The account went down as 5, departure 0, is there, and an exit of the number 1, of some account 3 that was made below at that address
before it came, was never claimed. -/
def waiting : World Nat Unit Nat where
  slot l _ := if l = 0 then some ⟨none, .away 1 0⟩ else if l = 1 then some ⟨some 0, .here 5⟩ else none
  air d i := if d = 1 ∧ i = 1 then some (true, (), 3) else none
  dead _ := false

/-- Without numbers the old exit takes the shell. The first layer then has what never left it, and the account still runs below. -/
#tooth tooth_unnumbered_return_doubles : Is (landUnnumbered waiting 1) (0, ()) 3 ∧ (landUnnumbered waiting 1).slot 1 () = some ⟨some 0, .here 5⟩ :=
  ⟨⟨⟨_, rfl⟩, _, .here rfl⟩, rfl⟩

end Example

#assert_std_axioms Inv.step one_place one_root moving_changes_nothing a_run_is_a_run can_come_home NoneBelow.step reached_noneBelow one_account_an_address Under.counted Counted.steps
  reached_under own_number_is_fresh

end PanZk.Zkvm.AccountHomes
