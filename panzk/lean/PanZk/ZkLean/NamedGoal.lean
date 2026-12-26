-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import PanZk.ZkLean.Syntax

/-!
# A goal that names whoever is paid for its proof

The receiver of an offer that shows `P` asks for a certificate of `P ∧ f = f`, where `f` are the bits of the finder's address (`panzk_zkvm::named_goal`). It is true when `P` is (`named_iff`), and as a term
it has the finder in it: two such goals are one only for one finder and one `P` (`named_names_one`). A receiver compares hashes of goals, so a certificate that it takes for two finders is a collision of
that hash (`taken_twice_is_a_collision`).

This is of copies. Whoever has a proof of `P` can prove the goal that names themselves.
-/

namespace PanZk.ZkLean.NamedGoal

set_option autoImplicit false

theorem named_iff {P : Prop} {α : Type} (f : α) : (P ∧ f = f) ↔ P := ⟨And.left, fun p => ⟨p, rfl⟩⟩

/-- The constants of the interface that such a goal is made of. -/
structure Names where
  and : Expr
  eq : Expr
  bits : Expr
  nil : Expr
  zero : Expr
  one : Expr

/-- The bits of an address, the low one outside. -/
def Names.address (N : Names) : List Bool → Expr
  | [] => N.nil
  | b :: l => .app (if b then N.one else N.zero) (N.address l)

/-- `goal ∧ f = f`. -/
def Names.named (N : Names) (goal : Expr) (f : List Bool) : Expr :=
  .app (.app N.and goal) (.app (.app (.app N.eq N.bits) (N.address f)) (N.address f))

theorem address_inj {N : Names} (two : N.zero ≠ N.one) : ∀ {f g : List Bool}, f.length = g.length → N.address f = N.address g → f = g
  | [], [], _, _ => rfl
  | b :: f, c :: g, len, h => by
    simp only [Names.address, Expr.app.injEq] at h
    have hb : b = c := by cases b <;> cases c <;> simp_all [Ne.symm two]
    rw [hb, address_inj two (Nat.succ.inj len) h.2]

/-- **A goal has one finder.** -/
theorem named_names_one {N : Names} (two : N.zero ≠ N.one) {p q : Expr} {f g : List Bool} (len : f.length = g.length) (h : N.named p f = N.named q g) : p = q ∧ f = g := by
  simp only [Names.named, Expr.app.injEq] at h
  exact ⟨h.1.2, address_inj two len h.2.2⟩

/-- A certificate names the hash of its goal. One that is taken for two finders shows two goals with one hash. -/
theorem taken_twice_is_a_collision {N : Names} (two : N.zero ≠ N.one) {D : Type} (hash : Expr → D) {p q : Expr} {f g : List Bool} (len : f.length = g.length) (ne : f ≠ g) {d : D}
    (first : hash (N.named p f) = d) (second : hash (N.named q g) = d) : ∃ a b, a ≠ b ∧ hash a = hash b :=
  ⟨N.named p f, N.named q g, fun e => ne (named_names_one two len e).2, first.trans second.symm⟩

#assert_std_axioms named_iff address_inj named_names_one taken_twice_is_a_collision

end PanZk.ZkLean.NamedGoal
