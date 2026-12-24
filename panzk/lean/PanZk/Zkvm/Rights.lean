-- SPDX-License-Identifier: AGPL-3.0-or-later

/-!
# Rights that are paid whatever anybody does

A `Component` is what an account under a program's key is to those who hold claims on it: a market, a book of payments, a
ladder of offers, an issuer of dated claims. It holds assets (`held`), and each holder has claims of several kinds against
it (`has`). A kind has `Terms`, fixed when it is made: what its holder can see of it (`View`), what one unit can be given up
for in that view (`exit`), how the view may change without the holder (`drift`: time, evidence, a fill at the holder's own
limit), whether anybody may pay a unit out to its holder (`pushed`: a refund when a book is over), and the slot from which
a unit can be given up whatever happened (`due`).

A step has an `Act`: the holder that makes it, if a holder does; the holder it pays, if it pays one; what goes out; what comes
in. `Honors c inv` says that the component keeps its terms against everybody, by an invariant `inv` of its states:

* `keeps`, `clock`, `balance`: a step keeps the invariant, does not turn time back, and moves exactly what its act says;
* `drifts`, `stays`: a step leaves the view of a kind that is out as it is or changes it as its terms let it, and shuts no
  kind that is open;
* `consent`: what a holder has of a kind falls by the holder's own step alone, which hands in what the terms ask, or, where
  the terms let anybody pay it out, by a step that pays that holder no less than the terms say, for one kind;
* `collects`: where a unit can be given up, the step by which a holder gives up any number it has is there, pays that holder
  exactly what the terms say, takes in what the terms ask and no more, and changes nothing of anybody else's;
* `ticks`, `opens`: anybody lets time pass, for nothing; and from its due slot a kind that is out can be given up after
  steps that anybody makes for nothing.

A claim is the component's own record (`hand` is nothing, and `H` is whoever the component knows), or it is an asset of the
ledger that the component gave out and takes back (`hand` is one of that asset): then whoever has the asset has the claim,
it moves as any asset moves, and the component need not know its holders.

What follows needs no more than these:

* `Honors.untouched`, `Honors.kept`: where nothing is pushed, nobody's steps but a holder's own lower what it has, and what
  the holder sees of it is where its terms lead;
* `Honors.paid`: after any steps of anybody, a holder is paid in full for a claim that can be given up;
* `Honors.due_paid`: from the due slot on, a holder is paid for all it has of a kind by steps that need nobody else;
* `Honors.all_paid`, `Honors.funded`: all holders are paid for all that can be given up now, in any order, and the component
  holds all of it.

`inv` is the component's own statement of being funded, and says something only of the states it holds of. What a kind is
worth is its terms' business: a kind whose terms let its exit fall to nothing is honoured when it pays nothing. Several kinds
given up together for more than they give alone (a whole set of a market's legs) are a holder's step that `Honors` lets be
and does not ask for.
-/

namespace PanZk.Zkvm.Rights

set_option autoImplicit false

/-- The terms of one kind of claim. -/
structure Terms (A : Type) where
  /-- What its holder can see of it. -/
  View : Type
  /-- What one unit can be given up for, of each asset; `none` while it cannot be. -/
  exit : View → Option (A → Nat)
  /-- How the view may change without the holder. -/
  drift : View → View → Prop
  /-- What a holder hands in with one unit that it gives up: the claim's own asset, where the claim is one. -/
  hand : A → Nat
  /-- Whether anybody may pay a unit out to its holder in this view. -/
  pushed : View → Bool
  /-- The slot from which a unit can be given up, whatever happened. -/
  due : Nat

/-- Where a view can come to by its terms. -/
inductive Terms.Drifts {A : Type} (T : Terms A) (v : T.View) : T.View → Prop
  | refl : T.Drifts v v
  | tail {w x : T.View} : T.Drifts v w → T.drift w x → T.Drifts v x

theorem Terms.Drifts.trans {A : Type} {T : Terms A} {u v w : T.View} (a : T.Drifts u v) (b : T.Drifts v w) :
    T.Drifts u w := by
  induction b with
  | refl => exact a
  | tail _ d ih => exact .tail ih d

/-- What a step does to those outside the component. -/
structure Act (H A : Type) where
  /-- The holder that makes it, if a holder does. -/
  who : Option H
  /-- The holder that it pays, if it pays one. -/
  to : Option H
  /-- What goes out of the component. -/
  out : A → Nat
  /-- What comes into it. -/
  put : A → Nat

/-- A step that anybody makes, for nothing. -/
def Act.Free {H A : Type} (x : Act H A) : Prop := x.who = none ∧ x.to = none ∧ (∀ a, x.out a = 0) ∧ ∀ a, x.put a = 0

/-- An account that claims are out against. -/
structure Component (S A K H : Type) where
  terms : K → Terms A
  view : (k : K) → S → (terms k).View
  /-- What each holder has of each kind. -/
  has : S → H → K → Nat
  /-- What the component holds. -/
  held : S → A → Nat
  now : S → Nat
  step : S → Act H A → S → Prop

variable {S A K H : Type}

/-- Whether any of a kind is out. -/
def Component.Out (c : Component S A K H) (s : S) (k : K) : Prop := ∃ h, 0 < c.has s h k

/-- Whether a unit of a kind can be given up. -/
def Component.Open (c : Component S A K H) (s : S) (k : K) : Prop := ((c.terms k).exit (c.view k s)).isSome

/-- What one unit of `k` can be given up for in `s`, and nothing while it cannot be. -/
def Component.pays (c : Component S A K H) (s : S) (k : K) (a : A) : Nat :=
  match (c.terms k).exit (c.view k s) with
  | some p => p a
  | none => 0

/-- States that steps lead to which anybody makes for nothing, and which change neither the time nor what anybody has. -/
inductive Idle (c : Component S A K H) (s : S) : S → Prop
  | refl : Idle c s s
  | tail {t u : S} {x : Act H A} : Idle c s t → c.step t x u → x.Free → c.now u = c.now t →
      (∀ h j, c.has u h j = c.has t h j) → Idle c s u

/-- **The component keeps its terms against everybody.** -/
structure Honors (c : Component S A K H) (inv : S → Prop) : Prop where
  keeps : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → inv t
  clock : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → c.now s ≤ c.now t
  balance : ∀ {s t : S} {x : Act H A}, inv s → c.step s x t → ∀ a, c.held t a + x.out a = c.held s a + x.put a
  drifts : ∀ {s t : S} {x : Act H A} (k : K), inv s → c.step s x t → c.Out s k → c.Out t k →
    c.view k t = c.view k s ∨ (c.terms k).drift (c.view k s) (c.view k t)
  stays : ∀ {s t : S} {x : Act H A} (k : K), inv s → c.step s x t → c.Open s k → c.Out t k → c.Open t k
  consent : ∀ {s t : S} {x : Act H A} (h : H) (k : K), inv s → c.step s x t → c.has t h k < c.has s h k →
    (x.who = some h ∧ ∀ a, (c.has s h k - c.has t h k) * (c.terms k).hand a ≤ x.put a) ∨
      (x.to = some h ∧ (c.terms k).pushed (c.view k s) = true ∧ (∀ j, j ≠ k → c.has s h j ≤ c.has t h j) ∧
        ∃ p, (c.terms k).exit (c.view k s) = some p ∧ ∀ a, (c.has s h k - c.has t h k) * p a ≤ x.out a)
  collects : ∀ {s : S} (h : H) (k : K) {p : A → Nat} (n : Nat), inv s → (c.terms k).exit (c.view k s) = some p →
    0 < n → n ≤ c.has s h k →
    ∃ x t, c.step s x t ∧ x.who = some h ∧ x.to = some h ∧ (∀ a, x.out a = n * p a) ∧
      (∀ a, x.put a = n * (c.terms k).hand a) ∧ c.has t h k + n = c.has s h k ∧ (∀ h' k', h' ≠ h ∨ k' ≠ k → c.has t h' k' = c.has s h' k') ∧
      c.now t = c.now s ∧ ∀ j, c.Out t j → c.view j t = c.view j s
  ticks : ∀ {s : S} (u : Nat), inv s → c.now s ≤ u →
    ∃ x t, c.step s x t ∧ x.Free ∧ c.now t = u ∧ ∀ h k, c.has t h k = c.has s h k
  opens : ∀ {s : S} (k : K), inv s → (c.terms k).due ≤ c.now s → c.Out s k → ∃ t, Idle c s t ∧ c.Open t k

/-- States that steps lead to. -/
inductive Reach (c : Component S A K H) (s : S) : S → Prop
  | refl : Reach c s s
  | tail {t u : S} {x : Act H A} : Reach c s t → c.step t x u → Reach c s u

theorem Reach.trans {c : Component S A K H} {s t u : S} (a : Reach c s t) (b : Reach c t u) : Reach c s u := by
  induction b with
  | refl => exact a
  | tail _ st ih => exact .tail ih st

theorem Reach.head {c : Component S A K H} {s t u : S} {x : Act H A} (st : c.step s x t) (b : Reach c t u) :
    Reach c s u :=
  (Reach.tail .refl st).trans b

/-- States that steps lead to, none of them the holder `h`'s. -/
inductive Others (c : Component S A K H) (h : H) (s : S) : S → Prop
  | refl : Others c h s s
  | tail {t u : S} {x : Act H A} : Others c h s t → c.step t x u → x.who ≠ some h → Others c h s u

theorem Others.reach {c : Component S A K H} {h : H} {s t : S} (r : Others c h s t) : Reach c s t := by
  induction r with
  | refl => exact .refl
  | tail _ st _ ih => exact .tail ih st

variable {c : Component S A K H} {inv : S → Prop}

theorem Honors.drift1 (h : Honors c inv) {s t : S} {x : Act H A} (k : K) (i : inv s) (st : c.step s x t)
    (os : c.Out s k) (ot : c.Out t k) : (c.terms k).Drifts (c.view k s) (c.view k t) := by
  rcases h.drifts k i st os ot with e | d
  · rw [e]; exact .refl
  · exact .tail .refl d

theorem Honors.reach (h : Honors c inv) {s t : S} (i : inv s) (r : Reach c s t) : inv t := by
  induction r with
  | refl => exact i
  | tail _ st ih => exact h.keeps ih st

/-- **Nobody's steps but a holder's own lower what it has**, where the terms let nobody pay a claim out for its holder. -/
theorem Honors.untouched (h : Honors c inv) (quiet : ∀ k v, (c.terms k).pushed v = false) {who : H} {s t : S} (i : inv s)
    (r : Others c who s t) (k : K) : c.has s who k ≤ c.has t who k := by
  induction r with
  | refl => exact Nat.le_refl _
  | @tail t u x r st other ih =>
    refine Nat.le_trans ih ?_
    rcases Nat.lt_or_ge (c.has u who k) (c.has t who k) with lt | ge
    · rcases h.consent who k (h.reach i r.reach) st lt with ⟨own, _⟩ | ⟨_, push, _⟩
      · exact absurd own other
      · rw [quiet] at push; cases push
    · exact ge

/-- **Whatever others do, what a holder sees of its claim is where its terms lead**, and it has no less of it. -/
theorem Honors.kept (h : Honors c inv) (quiet : ∀ k v, (c.terms k).pushed v = false) {who : H} {s t : S} (i : inv s)
    (r : Others c who s t) (k : K) (pos : 0 < c.has s who k) :
    c.has s who k ≤ c.has t who k ∧ (c.terms k).Drifts (c.view k s) (c.view k t) := by
  induction r with
  | refl => exact ⟨Nat.le_refl _, .refl⟩
  | @tail t u x r st other ih =>
    have le := h.untouched quiet i (Others.tail r st other) k
    have out : ∀ w, c.has s who k ≤ c.has w who k → c.Out w k := fun w l => ⟨who, Nat.lt_of_lt_of_le pos l⟩
    exact ⟨le, ih.2.trans (h.drift1 k (h.reach i r.reach) st (out t ih.1) (out u le))⟩

/-- **After any steps of anybody, a holder is paid in full for a claim that can be given up.** -/
theorem Honors.paid (h : Honors c inv) {s t : S} (i : inv s) (r : Reach c s t) (who : H) (k : K) {p : A → Nat} (n : Nat)
    (can : (c.terms k).exit (c.view k t) = some p) (pos : 0 < n) (has : n ≤ c.has t who k) :
    ∃ x u, c.step t x u ∧ x.who = some who ∧ x.to = some who ∧ (∀ a, x.out a = n * p a) ∧
      c.has u who k + n = c.has t who k ∧ ∀ a, c.held u a + n * p a = c.held t a + n * (c.terms k).hand a := by
  obtain ⟨x, u, tu, w, to, out, put, hk, _, _, _⟩ := h.collects who k n (h.reach i r) can pos has
  refine ⟨x, u, tu, w, to, out, hk, fun a => ?_⟩
  have := h.balance (h.reach i r) tu a
  rw [out a, put a] at this
  exact this

theorem Idle.reach {c : Component S A K H} {s t : S} (r : Idle c s t) : Reach c s t := by
  induction r with
  | refl => exact .refl
  | tail _ st _ _ _ ih => exact .tail ih st

theorem Idle.same {c : Component S A K H} {s t : S} (r : Idle c s t) :
    c.now t = c.now s ∧ ∀ h j, c.has t h j = c.has s h j := by
  induction r with
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | tail _ _ _ now has ih => exact ⟨now.trans ih.1, fun h j => (has h j).trans (ih.2 h j)⟩

/-- Steps that anybody makes for nothing change what is seen of a kind that is out only as its terms let them. -/
theorem Honors.idle_drifts (h : Honors c inv) {s t : S} (i : inv s) (r : Idle c s t) (k : K) (out : c.Out s k) :
    (c.terms k).Drifts (c.view k s) (c.view k t) := by
  induction r with
  | refl => exact .refl
  | @tail t u x r st _ _ has ih =>
    obtain ⟨w, pos⟩ := out
    have ot : c.Out t k := ⟨w, by rw [r.same.2 w k]; exact pos⟩
    have ou : c.Out u k := ⟨w, by rw [has w k, r.same.2 w k]; exact pos⟩
    exact ih.trans (h.drift1 k (h.reach i r.reach) st ot ou)

/-- **From the due slot on, a holder is paid for all it has of a kind, by steps that need nobody else**: anybody's step that
lets time come to `u`, steps that anybody makes for nothing, and the holder's own. What it is paid is what its terms give
where they lead from what it saw. -/
theorem Honors.due_paid (h : Honors c inv) {s : S} (i : inv s) (who : H) (k : K) (pos : 0 < c.has s who k) (u : Nat)
    (due : (c.terms k).due ≤ u) (later : c.now s ≤ u) :
    ∃ t x v p, Reach c s t ∧ c.now t = u ∧ c.has t who k = c.has s who k ∧ (c.terms k).exit (c.view k t) = some p ∧
      c.step t x v ∧ x.who = some who ∧ x.to = some who ∧ (∀ a, x.out a = c.has s who k * p a) ∧ c.has v who k = 0 ∧
      (c.terms k).Drifts (c.view k s) (c.view k t) := by
  obtain ⟨x₁, t₁, st₁, _, now₁, has₁⟩ := h.ticks u i later
  have i₁ := h.keeps i st₁
  have out₁ : c.Out t₁ k := ⟨who, by rw [has₁]; exact pos⟩
  have d₁ : (c.terms k).Drifts (c.view k s) (c.view k t₁) := h.drift1 k i st₁ ⟨who, pos⟩ out₁
  obtain ⟨t, idle, op⟩ := h.opens k i₁ (by rw [now₁]; exact due) out₁
  have r : Reach c s t := (Reach.tail .refl st₁).trans idle.reach
  have ht : c.has t who k = c.has s who k := (idle.same.2 who k).trans (has₁ who k)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp op
  obtain ⟨x, v, tv, w, to, out, _, hk, _, _, _⟩ :=
    h.collects who k (c.has t who k) (h.reach i r) hp (by rw [ht]; exact pos) (Nat.le_refl _)
  exact ⟨t, x, v, p, r, idle.same.1.trans now₁, ht, hp, tv, w, to, fun a => by rw [out a, ht], by omega,
    d₁.trans (h.idle_drifts i₁ idle k out₁)⟩

/-- What a list of claims given up comes to in `s`: the holder and the kind of each, and how many. -/
def Component.owed (c : Component S A K H) (s : S) : List ((H × K) × Nat) → A → Nat
  | [], _ => 0
  | x :: xs, a => x.2 * c.pays s x.1.2 a + c.owed s xs a

/-- What the holders of a list hand in with their claims. -/
def Component.handed (c : Component S A K H) : List ((H × K) × Nat) → A → Nat
  | [], _ => 0
  | x :: xs, a => x.2 * (c.terms x.1.2).hand a + c.handed xs a

/-- How many units a list gives up for one holder of one kind. -/
def asked [DecidableEq H] [DecidableEq K] : List ((H × K) × Nat) → H × K → Nat
  | [], _ => 0
  | x :: xs, j => (if x.1 = j then x.2 else 0) + asked xs j

theorem le_asked [DecidableEq H] [DecidableEq K] :
    ∀ (xs : List ((H × K) × Nat)) {x : (H × K) × Nat}, x ∈ xs → x.2 ≤ asked xs x.1
  | y :: ys, x, hx => by
    simp only [asked]
    rcases List.mem_cons.mp hx with rfl | m
    · simp only [ite_true]; omega
    · have := le_asked ys m; omega

theorem Component.owed_congr (c : Component S A K H) {s t : S} (a : A) :
    ∀ xs : List ((H × K) × Nat), (∀ x ∈ xs, 0 < x.2 → c.view x.1.2 t = c.view x.1.2 s) → c.owed t xs a = c.owed s xs a
  | [], _ => rfl
  | x :: xs, v => by
    have ih := c.owed_congr a xs (fun y hy => v y (List.mem_cons_of_mem _ hy))
    simp only [Component.owed, ih]
    rcases Nat.eq_zero_or_pos x.2 with z | pos
    · rw [z, Nat.zero_mul, Nat.zero_mul]
    · have e := v x (List.mem_cons_self ..) pos
      unfold Component.pays; rw [e]

/-- **All holders are paid for all that can be given up now, in any order.** The claims of a list, each open and no more for
a holder of a kind than it has, are given up one after another, each by its holder, and what the component held is what it
then holds and what it paid. -/
theorem Honors.all_paid [DecidableEq H] [DecidableEq K] (h : Honors c inv) :
    ∀ (xs : List ((H × K) × Nat)) {s : S}, inv s →
      (∀ x ∈ xs, 0 < x.2 → c.Open s x.1.2) → (∀ j, asked xs j ≤ c.has s j.1 j.2) →
      ∃ t, Reach c s t ∧ (∀ a, c.held t a + c.owed s xs a = c.held s a + c.handed xs a) ∧
        ∀ j, c.has t j.1 j.2 + asked xs j = c.has s j.1 j.2
  | [], s, _, _, _ => ⟨s, .refl, fun _ => rfl, fun _ => rfl⟩
  | ((who, k), n) :: xs, s, i, op, fit => by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · have fit' : ∀ j, asked xs j ≤ c.has s j.1 j.2 := fun j => by
        have := fit j; simp only [asked, ite_self, Nat.zero_add] at this; exact this
      obtain ⟨u, su, hu, pu⟩ := Honors.all_paid h xs i (fun x hx => op x (List.mem_cons_of_mem _ hx)) fit'
      refine ⟨u, su, fun a => ?_, fun j => ?_⟩
      · simp only [Component.owed, Component.handed, Nat.zero_mul, Nat.zero_add]; exact hu a
      · simp only [asked, ite_self, Nat.zero_add]; exact pu j
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (op ((who, k), n) (List.mem_cons_self ..) pos)
      have hn : n ≤ c.has s who k := by
        have := fit (who, k)
        simp only [asked, ite_true] at this
        omega
      obtain ⟨x, t, st, _, _, out, put, sk, so, _, vv⟩ := h.collects who k n i hp pos hn
      have other : ∀ j : H × K, ¬ (who, k) = j → c.has t j.1 j.2 = c.has s j.1 j.2 := fun j e =>
        so j.1 j.2 ((Classical.em (j.1 = who)).elim
          (fun a => .inr fun b => e (by cases j; simp only at a b; rw [a, b])) .inl)
      have fit' : ∀ j, asked xs j ≤ c.has t j.1 j.2 := by
        intro j
        have := fit j
        simp only [asked] at this
        by_cases e : (who, k) = j
        · subst e; simp only [ite_true] at this; dsimp only at this ⊢; omega
        · rw [ite_eq_right e] at this; rw [other j e]; omega
      have same : ∀ x ∈ xs, 0 < x.2 → c.view x.1.2 t = c.view x.1.2 s := fun x hx px =>
        vv x.1.2 ⟨x.1.1, by have := le_asked xs hx; have := fit' x.1; omega⟩
      have op' : ∀ x ∈ xs, 0 < x.2 → c.Open t x.1.2 := fun x hx px => by
        unfold Component.Open; rw [same x hx px]; exact op x (List.mem_cons_of_mem _ hx) px
      obtain ⟨u, tu, hu, su⟩ := Honors.all_paid h xs (h.keeps i st) op' fit'
      refine ⟨u, Reach.head st tu, fun a => ?_, fun j => ?_⟩
      · have e : c.pays s k a = p a := by unfold Component.pays; rw [hp]
        have h1 := hu a
        have h2 := h.balance i st a
        rw [out a, put a] at h2
        rw [c.owed_congr a xs same] at h1
        simp only [Component.owed, Component.handed, e]
        generalize n * p a = z at h2 ⊢
        generalize n * (c.terms k).hand a = y at h2 ⊢
        omega
      · have h1 := su j
        simp only [asked]
        by_cases e : (who, k) = j
        · subst e; simp only [ite_true]; dsimp only at h1 ⊢; omega
        · rw [ite_eq_right e]; rw [other j e] at h1; omega

/-- **The component holds all that can be asked of it at once.** -/
theorem Honors.funded [DecidableEq H] [DecidableEq K] (h : Honors c inv) (xs : List ((H × K) × Nat)) {s : S} (i : inv s)
    (op : ∀ x ∈ xs, 0 < x.2 → c.Open s x.1.2) (fit : ∀ j, asked xs j ≤ c.has s j.1 j.2) (a : A) :
    c.owed s xs a ≤ c.held s a + c.handed xs a := by
  obtain ⟨t, _, hh, _⟩ := h.all_paid xs i op fit
  have := hh a
  omega

end PanZk.Zkvm.Rights
