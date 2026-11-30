import Dsig.Datalog.Positive

/-! # CTL model checking as positive Datalog

`ctlProgram φ` is a positive Datalog program over the encoding `kripkeEdb M` of a finite Kripke
structure whose derivable fact `(satRel φ φ, [w, 0, 0, 0])` means `Holds M φ w`. The fragment is
the least-fixpoint half of CTL in negation normal form: `⊤`, atomic propositions and their
negations, `∧`, `∨`, `EX`, `AX`, `E[φ U ψ]` and `A[φ U ψ]` (so `EF`, `AF` too). `EG`, `AG` and
`R` are greatest fixpoints and are not here: a positive program derives only least-fixpoint
facts.

## The encoding

Relations: `lab(w, p)` and `nlab(w, p)` (proposition `p` holds / fails at world `w`),
`edge(w, k, k + 1, u)` (the `k`-th successor of `w` is `u`) and `deg(w, d)` (`w` has `d`
successors). Universal steps (`AX`, `AU`) walk the successor list: the chain fact `C(w, k)` means
every successor from index `k` on satisfies the operand, `C(w, d) :- deg(w, d)` starts it and
`C(w, k) :- edge(w, k, k1, u), X(u), C(w, k1)` extends it, so `C(w, 0)` covers all successors.
This is sound only because the EDB is the honest encoding (or a subset of it): one `deg` fact per
world and edges indexed `0 .. d - 1`; `ctlProgram_sound` assumes exactly that.

Subformulas are numbered by their first position in the postorder list `subs φ`; subformula
`ψ` has the relations `satRel φ ψ` and `chainRel φ ψ`. Equal subformulas share relations. -/
namespace Dsig.Horn.Ctl

open Dsig.Datalog.Positive

set_option autoImplicit false

structure Kripke where
  worlds : Nat
  props : Nat
  succs : Nat → List Nat
  label : Nat → Nat → Bool

inductive Ctl where
  | tt
  | prop (p : Nat)
  | nprop (p : Nat)
  | and (a b : Ctl)
  | or (a b : Ctl)
  | ex (a : Ctl)
  | ax (a : Ctl)
  | eu (a b : Ctl)
  | au (a b : Ctl)
  deriving Repr, DecidableEq

/-- CTL semantics. `EU` and `AU` are least fixpoints: the inductive definition admits only
finite unfoldings.

At a deadlocked world (no successor) `AX a` holds vacuously and `EX a` fails, as usual. `A[a U b]`
is read over maximal paths: at a deadlock it needs `b`, because `auStep` requires a successor.
The fixpoint reading `μZ. b ∨ (a ∧ AX Z)` would accept `a` alone there. The two agree on every
structure whose worlds all have a successor (the usual CTL assumption), and
`ctl_au_without_first_edge_accepts_deadlock` shows the circuit follows this reading. -/
inductive Holds (M : Kripke) : Ctl → Nat → Prop where
  | tt {w : Nat} : Holds M .tt w
  | prop {w p : Nat} : M.label w p = true → Holds M (.prop p) w
  | nprop {w p : Nat} : M.label w p = false → Holds M (.nprop p) w
  | and {a b : Ctl} {w : Nat} : Holds M a w → Holds M b w → Holds M (.and a b) w
  | orL {a b : Ctl} {w : Nat} : Holds M a w → Holds M (.or a b) w
  | orR {a b : Ctl} {w : Nat} : Holds M b w → Holds M (.or a b) w
  | ex {a : Ctl} {w u : Nat} : u ∈ M.succs w → Holds M a u → Holds M (.ex a) w
  | ax {a : Ctl} {w : Nat} : (∀ u ∈ M.succs w, Holds M a u) → Holds M (.ax a) w
  | euNow {a b : Ctl} {w : Nat} : Holds M b w → Holds M (.eu a b) w
  | euStep {a b : Ctl} {w u : Nat} :
      Holds M a w → u ∈ M.succs w → Holds M (.eu a b) u → Holds M (.eu a b) w
  | auNow {a b : Ctl} {w : Nat} : Holds M b w → Holds M (.au a b) w
  | auStep {a b : Ctl} {w : Nat} : Holds M a w → M.succs w ≠ [] →
      (∀ u ∈ M.succs w, Holds M (.au a b) u) → Holds M (.au a b) w

/-! ## The program -/

def labRel : Nat := 1
def nlabRel : Nat := 2
def edgeRel : Nat := 3
def degRel : Nat := 4

/-- Subformulas in postorder; the formula itself is last. -/
def subs : Ctl → List Ctl
  | .tt => [.tt]
  | .prop p => [.prop p]
  | .nprop p => [.nprop p]
  | .and a b => subs a ++ subs b ++ [.and a b]
  | .or a b => subs a ++ subs b ++ [.or a b]
  | .ex a => subs a ++ [.ex a]
  | .ax a => subs a ++ [.ax a]
  | .eu a b => subs a ++ subs b ++ [.eu a b]
  | .au a b => subs a ++ subs b ++ [.au a b]

def satRel (φ ψ : Ctl) : Nat := 5 + 2 * (subs φ).idxOf ψ
def chainRel (φ ψ : Ctl) : Nat := 6 + 2 * (subs φ).idxOf ψ

private def v (i : Nat) : Term := .var i
private def c (n : Nat) : Term := .const n

/-- The universal walk over `w`'s successors for operand relation `x`, into chain relation
`ch`: `C(w, d) :- deg(w, d)` and `C(w, k) :- edge(w, k, k1, u), X(u), C(w, k1)`. -/
def chainRules (ch x : Nat) : List Rule :=
  [⟨⟨ch, [v 0, v 1]⟩, [⟨degRel, [v 0, v 1]⟩]⟩,
   ⟨⟨ch, [v 0, v 1]⟩, [⟨edgeRel, [v 0, v 1, v 2, v 3]⟩, ⟨x, [v 3]⟩, ⟨ch, [v 0, v 2]⟩]⟩]

/-- The rules of subformula `ψ` of `φ`. -/
def nodeRules (φ : Ctl) : Ctl → List Rule
  | .tt => [⟨⟨satRel φ .tt, [v 0]⟩, [⟨degRel, [v 0, v 1]⟩]⟩]
  | .prop p => [⟨⟨satRel φ (.prop p), [v 0]⟩, [⟨labRel, [v 0, c p]⟩]⟩]
  | .nprop p => [⟨⟨satRel φ (.nprop p), [v 0]⟩, [⟨nlabRel, [v 0, c p]⟩]⟩]
  | .and a b => [⟨⟨satRel φ (.and a b), [v 0]⟩, [⟨satRel φ a, [v 0]⟩, ⟨satRel φ b, [v 0]⟩]⟩]
  | .or a b => [⟨⟨satRel φ (.or a b), [v 0]⟩, [⟨satRel φ a, [v 0]⟩]⟩,
                ⟨⟨satRel φ (.or a b), [v 0]⟩, [⟨satRel φ b, [v 0]⟩]⟩]
  | .ex a => [⟨⟨satRel φ (.ex a), [v 0]⟩, [⟨edgeRel, [v 0, v 1, v 2, v 3]⟩, ⟨satRel φ a, [v 3]⟩]⟩]
  | .ax a => ⟨⟨satRel φ (.ax a), [v 0]⟩, [⟨chainRel φ (.ax a), [v 0, c 0]⟩]⟩ ::
      chainRules (chainRel φ (.ax a)) (satRel φ a)
  | .eu a b => [⟨⟨satRel φ (.eu a b), [v 0]⟩, [⟨satRel φ b, [v 0]⟩]⟩,
                ⟨⟨satRel φ (.eu a b), [v 0]⟩,
                  [⟨satRel φ a, [v 0]⟩, ⟨edgeRel, [v 0, v 1, v 2, v 3]⟩, ⟨satRel φ (.eu a b), [v 3]⟩]⟩]
  | .au a b => [⟨⟨satRel φ (.au a b), [v 0]⟩, [⟨satRel φ b, [v 0]⟩]⟩,
                ⟨⟨satRel φ (.au a b), [v 0]⟩,
                  [⟨satRel φ a, [v 0]⟩, ⟨edgeRel, [v 0, c 0, v 1, v 2]⟩,
                   ⟨chainRel φ (.au a b), [v 0, c 0]⟩]⟩] ++
      chainRules (chainRel φ (.au a b)) (satRel φ (.au a b))

/-- One copy of each distinct subformula's rules (`subs` repeats shared subformulas). -/
def ctlProgram (φ : Ctl) : Program := ⟨4, (subs φ).eraseDups.flatMap (nodeRules φ)⟩

/-- The honest encoding of `M`. -/
def kripkeEdb (M : Kripke) : List Fact :=
  (List.range M.worlds).flatMap fun w =>
    ((List.range M.props).map fun p =>
      (if M.label w p then labRel else nlabRel, [w, p, 0, 0])) ++
    ((List.range (M.succs w).length).map fun k => (edgeRel, [w, k, k + 1, (M.succs w).getD k 0])) ++
    [(degRel, [w, (M.succs w).length, 0, 0])]

def goalOf (φ : Ctl) (w : Nat) : Fact := (satRel φ φ, [w, 0, 0, 0])

/-! ## Subformulas -/

theorem mem_subs_self : ∀ φ : Ctl, φ ∈ subs φ := by
  intro φ; cases φ <;> simp [subs]

theorem subs_trans {x y : Ctl} (hx : x ∈ subs y) : ∀ {z : Ctl}, y ∈ subs z → x ∈ subs z := by
  intro z hz
  induction z with
  | tt | prop _ | nprop _ =>
    simp only [subs, List.mem_singleton] at hz; subst hz; exact hx
  | and a b iha ihb | or a b iha ihb | eu a b iha ihb | au a b iha ihb =>
    simp only [subs, List.mem_append, List.mem_singleton] at hz ⊢
    rcases hz with (h | h) | rfl
    · exact Or.inl (Or.inl (iha h))
    · exact Or.inl (Or.inr (ihb h))
    · simp only [subs, List.mem_append, List.mem_singleton] at hx
      exact hx
  | ex a iha | ax a iha =>
    simp only [subs, List.mem_append, List.mem_singleton] at hz ⊢
    rcases hz with h | rfl
    · exact Or.inl (iha h)
    · simpa [subs] using hx

theorem idxOf_inj {l : List Ctl} {x y : Ctl} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have ex := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hx)
  have ey := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hy)
  simp only [h] at ex
  exact ex.symm.trans ey

/-! ## Soundness -/

section
variable (M : Kripke) (φ : Ctl)

/-- What a fact derivable from (a subset of) `kripkeEdb M` means. -/
def Meaning (f : Fact) : Prop :=
  (∃ w p, f = (labRel, [w, p, 0, 0]) ∧ M.label w p = true) ∨
  (∃ w p, f = (nlabRel, [w, p, 0, 0]) ∧ M.label w p = false) ∨
  (∃ w k u, f = (edgeRel, [w, k, k + 1, u]) ∧ (M.succs w)[k]? = some u) ∨
  (∃ w, f = (degRel, [w, (M.succs w).length, 0, 0])) ∨
  (∃ ψ ∈ subs φ, ∃ w, f = (satRel φ ψ, [w, 0, 0, 0]) ∧ Holds M ψ w) ∨
  (∃ ψ ∈ subs φ, ∃ x w k, f = (chainRel φ ψ, [w, k, 0, 0]) ∧
    (ψ = .ax x ∨ ∃ a b, ψ = .au a b ∧ x = ψ) ∧
    ∀ j u, k ≤ j → (M.succs w)[j]? = some u → Holds M x u)

end

theorem meaning_edb (M : Kripke) (φ : Ctl) {f : Fact} (h : f ∈ kripkeEdb M) : Meaning M φ f := by
  unfold kripkeEdb at h
  obtain ⟨w, -, hf⟩ := List.mem_flatMap.1 h
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hf
  rcases hf with (⟨p, -, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
  · cases hl : M.label w p
    · exact Or.inr (Or.inl ⟨w, p, by simp, hl⟩)
    · exact Or.inl ⟨w, p, by simp, hl⟩
  · refine Or.inr (Or.inr (Or.inl ⟨w, k, (M.succs w).getD k 0, rfl, ?_⟩))
    simp [List.getD, List.getElem?_eq_getElem hk]
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩)))

theorem satRel_ge (φ ψ : Ctl) : 5 ≤ satRel φ ψ := by unfold satRel; omega
theorem chainRel_ge (φ ψ : Ctl) : 6 ≤ chainRel φ ψ := by unfold chainRel; omega
theorem satRel_ne_chainRel (φ ψ χ : Ctl) : satRel φ ψ ≠ chainRel φ χ := by
  unfold satRel chainRel; omega

/-- A sat fact of a subformula means that subformula. -/
theorem meaning_sat {M : Kripke} {φ ψ : Ctl} (hψ : ψ ∈ subs φ) {w : Nat}
    (h : Meaning M φ (satRel φ ψ, [w, 0, 0, 0])) : Holds M ψ w := by
  have g5 := satRel_ge φ ψ
  rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he⟩ |
      ⟨χ, hχ, w', he, hh⟩ | ⟨χ, _, _, _, _, he, _⟩
  · have := congrArg Prod.fst he; simp only [labRel] at this; omega
  · have := congrArg Prod.fst he; simp only [nlabRel] at this; omega
  · have := congrArg Prod.fst he; simp only [edgeRel] at this; omega
  · have := congrArg Prod.fst he; simp only [degRel] at this; omega
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨hr, rfl, -⟩ := he
    have : (subs φ).idxOf ψ = (subs φ).idxOf χ := by unfold satRel at hr; omega
    rw [idxOf_inj hψ hχ this]; exact hh
  · exact absurd (congrArg Prod.fst he) (satRel_ne_chainRel φ ψ χ)

/-- A chain fact of a universal subformula covers the successors from its index on. -/
theorem meaning_chain {M : Kripke} {φ ψ x : Ctl} (hψ : ψ ∈ subs φ)
    (hx : ψ = .ax x ∨ ∃ a b, ψ = .au a b ∧ x = ψ) {w k : Nat}
    (h : Meaning M φ (chainRel φ ψ, [w, k, 0, 0])) :
    ∀ j u, k ≤ j → (M.succs w)[j]? = some u → Holds M x u := by
  have g6 := chainRel_ge φ ψ
  rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he⟩ |
      ⟨χ, _, _, he, _⟩ | ⟨χ, hχ, x', w', k', he, hx', hall⟩
  · have := congrArg Prod.fst he; simp only [labRel] at this; omega
  · have := congrArg Prod.fst he; simp only [nlabRel] at this; omega
  · have := congrArg Prod.fst he; simp only [edgeRel] at this; omega
  · have := congrArg Prod.fst he; simp only [degRel] at this; omega
  · exact absurd (congrArg Prod.fst he).symm (satRel_ne_chainRel φ χ ψ)
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨hr, rfl, rfl, -⟩ := he
    have : (subs φ).idxOf ψ = (subs φ).idxOf χ := by unfold chainRel at hr; omega
    have hψχ := idxOf_inj hψ hχ this
    subst hψχ
    have : x' = x := by
      rcases hx with rfl | ⟨a, b, rfl, rfl⟩ <;> rcases hx' with h' | ⟨a', b', h', rfl⟩
      · cases h'; rfl
      · cases h'
      · cases h'
      · rfl
    subst this
    exact hall

theorem meaning_edge {M : Kripke} {φ : Ctl} {w k k1 u : Nat}
    (h : Meaning M φ (edgeRel, [w, k, k1, u])) : k1 = k + 1 ∧ (M.succs w)[k]? = some u := by
  rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨w', k', u', he, hs⟩ | ⟨_, he⟩ |
      ⟨χ, _, _, he, _⟩ | ⟨χ, _, _, _, _, he, _⟩
  · have := congrArg Prod.fst he; simp [labRel, edgeRel] at this
  · have := congrArg Prod.fst he; simp [nlabRel, edgeRel] at this
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := he
    exact ⟨rfl, hs⟩
  · have := congrArg Prod.fst he; simp [degRel, edgeRel] at this
  · have := congrArg Prod.fst he; have := satRel_ge φ χ; simp [edgeRel] at *; omega
  · have := congrArg Prod.fst he; have := chainRel_ge φ χ; simp [edgeRel] at *; omega

theorem meaning_deg {M : Kripke} {φ : Ctl} {w d : Nat}
    (h : Meaning M φ (degRel, [w, d, 0, 0])) : d = (M.succs w).length := by
  rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨w', he⟩ |
      ⟨χ, _, _, he, _⟩ | ⟨χ, _, _, _, _, he, _⟩
  · have := congrArg Prod.fst he; simp [labRel, degRel] at this
  · have := congrArg Prod.fst he; simp [nlabRel, degRel] at this
  · have := congrArg Prod.fst he; simp [edgeRel, degRel] at this
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl, -⟩ := he
    rfl
  · have := congrArg Prod.fst he; have := satRel_ge φ χ; simp [degRel] at *; omega
  · have := congrArg Prod.fst he; have := chainRel_ge φ χ; simp [degRel] at *; omega

theorem meaning_lab {M : Kripke} {φ : Ctl} {w p : Nat}
    (h : Meaning M φ (labRel, [w, p, 0, 0])) : M.label w p = true := by
  rcases h with ⟨w', p', he, hl⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he⟩ |
      ⟨χ, _, _, he, _⟩ | ⟨χ, _, _, _, _, he, _⟩
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl, -⟩ := he; exact hl
  · have := congrArg Prod.fst he; simp [labRel, nlabRel] at this
  · have := congrArg Prod.fst he; simp [labRel, edgeRel] at this
  · have := congrArg Prod.fst he; simp [labRel, degRel] at this
  · have := congrArg Prod.fst he; have := satRel_ge φ χ; simp [labRel] at *; omega
  · have := congrArg Prod.fst he; have := chainRel_ge φ χ; simp [labRel] at *; omega

theorem meaning_nlab {M : Kripke} {φ : Ctl} {w p : Nat}
    (h : Meaning M φ (nlabRel, [w, p, 0, 0])) : M.label w p = false := by
  rcases h with ⟨_, _, he, _⟩ | ⟨w', p', he, hl⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he⟩ |
      ⟨χ, _, _, he, _⟩ | ⟨χ, _, _, _, _, he, _⟩
  · have := congrArg Prod.fst he; simp [labRel, nlabRel] at this
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨-, rfl, rfl, -⟩ := he; exact hl
  · have := congrArg Prod.fst he; simp [nlabRel, edgeRel] at this
  · have := congrArg Prod.fst he; simp [nlabRel, degRel] at this
  · have := congrArg Prod.fst he; have := satRel_ge φ χ; simp [nlabRel] at *; omega
  · have := congrArg Prod.fst he; have := chainRel_ge φ χ; simp [nlabRel] at *; omega

/-- `C(w, d) :- deg(w, d)` and `C(w, k) :- edge(w, k, k1, u), X(u), C(w, k1)` preserve the chain
meaning. -/
theorem chainRules_sound {M : Kripke} {φ ψ x : Ctl} (hψ : ψ ∈ subs φ) (hxs : x ∈ subs φ)
    (hx : ψ = .ax x ∨ ∃ a b, ψ = .au a b ∧ x = ψ) {r : Rule}
    (hr : r ∈ chainRules (chainRel φ ψ) (satRel φ x)) (env : Nat → Nat)
    (hb : ∀ a ∈ r.body, Meaning M φ (a.ground 4 env)) : Meaning M φ (r.head.ground 4 env) := by
  simp only [chainRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hd : Meaning M φ (degRel, [env 0, env 1, 0, 0]) := hb _ List.mem_cons_self
    have hlen := meaning_deg hd
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, hψ, x, env 0, env 1, rfl, hx, ?_⟩))))
    intro j u hj hu
    have := (List.getElem?_eq_none_iff.2 (by omega : (M.succs (env 0)).length ≤ j))
    rw [this] at hu; cases hu
  · have he : Meaning M φ (edgeRel, [env 0, env 1, env 2, env 3]) := hb _ List.mem_cons_self
    have hu : Meaning M φ (satRel φ x, [env 3, 0, 0, 0]) :=
      hb _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : Meaning M φ (chainRel φ ψ, [env 0, env 2, 0, 0]) :=
      hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨hk1, hs⟩ := meaning_edge he
    have hux := meaning_sat hxs hu
    have hall := meaning_chain hψ hx hc
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, hψ, x, env 0, env 1, rfl, hx, ?_⟩))))
    intro j u hj hju
    rcases Nat.lt_or_ge j (env 1 + 1) with hlt | hge
    · have : j = env 1 := by omega
      subst this
      rw [hs] at hju; cases hju; exact hux
    · exact hall j u (by omega) hju

theorem mem_of_getElem? {l : List Nat} {k u : Nat} (h : l[k]? = some u) : u ∈ l := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.getElem_mem hk

/-- Every rule of `ctlProgram φ` preserves `Meaning`. -/
theorem rule_sound (M : Kripke) (φ : Ctl) {r : Rule} (hr : r ∈ (ctlProgram φ).rules)
    (env : Nat → Nat) (hb : ∀ a ∈ r.body, Meaning M φ (a.ground 4 env)) :
    Meaning M φ (r.head.ground 4 env) := by
  obtain ⟨ψ, hψ, hr⟩ := List.mem_flatMap.1 hr
  rw [List.mem_eraseDups] at hψ
  have sat : ∀ {w : Nat}, Holds M ψ w → Meaning M φ (satRel φ ψ, [w, 0, 0, 0]) :=
    fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ψ, hψ, _, rfl, h⟩))))
  have b0 : ∀ {a : Atom} {rest : List Atom}, r.body = a :: rest → Meaning M φ (a.ground 4 env) :=
    fun h => hb _ (h ▸ List.mem_cons_self)
  have b1 : ∀ {a a' : Atom} {rest : List Atom}, r.body = a :: a' :: rest →
      Meaning M φ (a'.ground 4 env) :=
    fun h => hb _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have b2 : ∀ {a a' a'' : Atom} {rest : List Atom}, r.body = a :: a' :: a'' :: rest →
      Meaning M φ (a''.ground 4 env) :=
    fun h => hb _ (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have child : ∀ {y : Ctl}, y ∈ subs ψ → y ∈ subs φ := fun hy => subs_trans hy hψ
  cases ψ with
  | tt =>
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    exact sat Holds.tt
  | prop p =>
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    exact sat (Holds.prop (meaning_lab (b0 rfl)))
  | nprop p =>
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    exact sat (Holds.nprop (meaning_nlab (b0 rfl)))
  | and a b =>
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    exact sat (Holds.and (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl))
      (meaning_sat (child (by simp [subs, mem_subs_self])) (b1 rfl)))
  | or a b =>
    simp only [nodeRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact sat (Holds.orL (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl)))
    · exact sat (Holds.orR (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl)))
  | ex a =>
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    obtain ⟨-, hs⟩ := meaning_edge (b0 rfl)
    exact sat (Holds.ex (mem_of_getElem? hs)
      (meaning_sat (child (by simp [subs, mem_subs_self])) (b1 rfl)))
  | ax a =>
    simp only [nodeRules, List.mem_cons] at hr
    rcases hr with rfl | hr
    · have hall := meaning_chain hψ (Or.inl rfl) (b0 rfl)
      refine sat (Holds.ax fun u hu => ?_)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      exact hall j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj)
    · exact chainRules_sound hψ (child (by simp [subs, mem_subs_self])) (Or.inl rfl) hr env hb
  | eu a b =>
    simp only [nodeRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact sat (Holds.euNow (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl)))
    · obtain ⟨-, hs⟩ := meaning_edge (b1 rfl)
      exact sat (Holds.euStep (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl))
        (mem_of_getElem? hs) (meaning_sat hψ (b2 rfl)))
  | au a b =>
    simp only [nodeRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | hr
    · exact sat (Holds.auNow (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl)))
    · obtain ⟨-, hs⟩ := meaning_edge (b1 rfl)
      have hall := meaning_chain hψ (Or.inr ⟨a, b, rfl, rfl⟩) (b2 rfl)
      refine sat (Holds.auStep (meaning_sat (child (by simp [subs, mem_subs_self])) (b0 rfl))
        (List.ne_nil_of_mem (mem_of_getElem? hs)) fun u hu => ?_)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      exact hall j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj)
    · exact chainRules_sound hψ hψ (Or.inr ⟨a, b, rfl, rfl⟩) hr env hb

theorem derives_meaning (M : Kripke) (φ : Ctl) {edb : List Fact}
    (hedb : ∀ f ∈ edb, f ∈ kripkeEdb M) {f : Fact} (h : Derives (ctlProgram φ) edb f) :
    Meaning M φ f := by
  induction h with
  | edb hf => exact meaning_edb M φ (hedb _ hf)
  | fire env hr _ ih => exact rule_sound M φ hr env ih

/-- **Soundness.** A derivation of `satRel φ φ (w)` from (a subset of) the encoding of `M` means
`M, w ⊨ φ`. -/
theorem ctlProgram_sound (M : Kripke) (φ : Ctl) {edb : List Fact}
    (hedb : ∀ f ∈ edb, f ∈ kripkeEdb M) {w : Nat} (h : Derives (ctlProgram φ) edb (goalOf φ w)) :
    Holds M φ w :=
  meaning_sat (mem_subs_self φ) (derives_meaning M φ hedb h)

end Dsig.Horn.Ctl
