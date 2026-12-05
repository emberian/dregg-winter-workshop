import Dsig.Horn.Gfp
import Dsig.Horn.Ctl

/-! # Invariants: `EG` and `AG` through the greatest-fixpoint descriptor

`nuProgram φ` is a Datalog program over the same encoding `kripkeEdb M` as `Dsig.Horn.Ctl`, for
the greatest-fixpoint half of CTL: `⊤`, literals, `∧`, `∨`, `EX`, `AX`, `EG`, `AG`. Its
semantics is the greatest model (`GfpDerives`, certified by `gfpDescriptor`), so the prover
commits an *invariant*: `EG a` is `S(w) :- A(w), edge(w, k, k1, u), S(u)` with no base case, and
`AG a` is `S(w) :- A(w), C(w, 0)` with the universal walk `C` over `S` itself.

The specification (`HoldsNu`) does not mention fixpoints: `EG a` at `w` is an infinite path from
`w` along which `a` holds, `AG a` at `w` is `a` at every world reachable from `w`.

`nuProgram_sound`: every fact in a post-fixpoint of `nuProgram φ` over (a subset of) the honest
encoding means its subformula. `nuCtlDescriptor_sound` composes it with
`hornGfpDescriptor_sound`.

There are no least-fixpoint operators here, and there cannot be: `gfp_reading_of_eu_rules_accepts_unfounded_eu`
shows the `E[p U q]` rules of `Dsig.Horn.Ctl` admit a self-justifying cycle in a post-fixpoint, at
a world where `E[p U q]` is false. `eg_without_successor_accepts_deadlock` shows `EG` needs its successor
atom: without it a deadlocked world satisfies `EG p`. -/
namespace Dsig.Horn.CtlNu

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Ir Dsig.Piop
open Dsig.Horn.Ctl (Kripke kripkeEdb labRel nlabRel edgeRel degRel chainRules mem_of_getElem?)

set_option autoImplicit false

inductive NuCtl where
  | tt
  | prop (p : Nat)
  | nprop (p : Nat)
  | and (a b : NuCtl)
  | or (a b : NuCtl)
  | ex (a : NuCtl)
  | ax (a : NuCtl)
  | eg (a : NuCtl)
  | ag (a : NuCtl)
  deriving Repr, DecidableEq

/-- `v` is reachable from `w` in zero or more steps. -/
inductive Reach (M : Kripke) : Nat → Nat → Prop where
  | refl (w : Nat) : Reach M w w
  | step {w u v : Nat} : u ∈ M.succs w → Reach M u v → Reach M w v

def HoldsNu (M : Kripke) : NuCtl → Nat → Prop
  | .tt, _ => True
  | .prop p, w => M.label w p = true
  | .nprop p, w => M.label w p = false
  | .and a b, w => HoldsNu M a w ∧ HoldsNu M b w
  | .or a b, w => HoldsNu M a w ∨ HoldsNu M b w
  | .ex a, w => ∃ u ∈ M.succs w, HoldsNu M a u
  | .ax a, w => ∀ u ∈ M.succs w, HoldsNu M a u
  | .eg a, w => ∃ f : Nat → Nat, f 0 = w ∧ ∀ n, f (n + 1) ∈ M.succs (f n) ∧ HoldsNu M a (f n)
  | .ag a, w => ∀ u, Reach M w u → HoldsNu M a u

/-! ## The program -/

def subs : NuCtl → List NuCtl
  | .tt => [.tt]
  | .prop p => [.prop p]
  | .nprop p => [.nprop p]
  | .and a b => subs a ++ subs b ++ [.and a b]
  | .or a b => subs a ++ subs b ++ [.or a b]
  | .ex a => subs a ++ [.ex a]
  | .ax a => subs a ++ [.ax a]
  | .eg a => subs a ++ [.eg a]
  | .ag a => subs a ++ [.ag a]

def satRel (φ ψ : NuCtl) : Nat := 5 + 2 * (subs φ).idxOf ψ
def chainRel (φ ψ : NuCtl) : Nat := 6 + 2 * (subs φ).idxOf ψ

private def v (i : Nat) : Term := .var i
private def c (n : Nat) : Term := .const n

def nodeRules (φ : NuCtl) : NuCtl → List Rule
  | .tt => [⟨⟨satRel φ .tt, [v 0]⟩, [⟨degRel, [v 0, v 1]⟩]⟩]
  | .prop p => [⟨⟨satRel φ (.prop p), [v 0]⟩, [⟨labRel, [v 0, c p]⟩]⟩]
  | .nprop p => [⟨⟨satRel φ (.nprop p), [v 0]⟩, [⟨nlabRel, [v 0, c p]⟩]⟩]
  | .and a b => [⟨⟨satRel φ (.and a b), [v 0]⟩, [⟨satRel φ a, [v 0]⟩, ⟨satRel φ b, [v 0]⟩]⟩]
  | .or a b => [⟨⟨satRel φ (.or a b), [v 0]⟩, [⟨satRel φ a, [v 0]⟩]⟩,
                ⟨⟨satRel φ (.or a b), [v 0]⟩, [⟨satRel φ b, [v 0]⟩]⟩]
  | .ex a => [⟨⟨satRel φ (.ex a), [v 0]⟩, [⟨edgeRel, [v 0, v 1, v 2, v 3]⟩, ⟨satRel φ a, [v 3]⟩]⟩]
  | .ax a => ⟨⟨satRel φ (.ax a), [v 0]⟩, [⟨chainRel φ (.ax a), [v 0, c 0]⟩]⟩ ::
      chainRules (chainRel φ (.ax a)) (satRel φ a)
  | .eg a => [⟨⟨satRel φ (.eg a), [v 0]⟩,
      [⟨satRel φ a, [v 0]⟩, ⟨edgeRel, [v 0, v 1, v 2, v 3]⟩, ⟨satRel φ (.eg a), [v 3]⟩]⟩]
  | .ag a => ⟨⟨satRel φ (.ag a), [v 0]⟩, [⟨satRel φ a, [v 0]⟩, ⟨chainRel φ (.ag a), [v 0, c 0]⟩]⟩ ::
      chainRules (chainRel φ (.ag a)) (satRel φ (.ag a))

/-- One copy of each distinct subformula's rules. -/
def nuProgram (φ : NuCtl) : Program := ⟨4, (subs φ).eraseDups.flatMap (nodeRules φ)⟩

def goalOf (φ : NuCtl) (w : Nat) : Fact := (satRel φ φ, [w, 0, 0, 0])

/-! ## Subformulas -/

theorem mem_subs_self : ∀ φ : NuCtl, φ ∈ subs φ := by
  intro φ; cases φ <;> simp [subs]

theorem subs_trans {x y : NuCtl} (hx : x ∈ subs y) : ∀ {z : NuCtl}, y ∈ subs z → x ∈ subs z := by
  intro z hz
  induction z with
  | tt | prop _ | nprop _ =>
    simp only [subs, List.mem_singleton] at hz; subst hz; exact hx
  | and a b iha ihb | or a b iha ihb =>
    simp only [subs, List.mem_append, List.mem_singleton] at hz ⊢
    rcases hz with (h | h) | rfl
    · exact Or.inl (Or.inl (iha h))
    · exact Or.inl (Or.inr (ihb h))
    · simp only [subs, List.mem_append, List.mem_singleton] at hx; exact hx
  | ex a iha | ax a iha | eg a iha | ag a iha =>
    simp only [subs, List.mem_append, List.mem_singleton] at hz ⊢
    rcases hz with h | rfl
    · exact Or.inl (iha h)
    · simpa [subs] using hx

theorem idxOf_inj {l : List NuCtl} {x y : NuCtl} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have ex := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hx)
  have ey := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hy)
  simp only [h] at ex
  exact ex.symm.trans ey

theorem satRel_ne_chainRel (φ ψ χ : NuCtl) : satRel φ ψ ≠ chainRel φ χ := by
  unfold satRel chainRel; omega

theorem head_rel_ge {φ : NuCtl} {r : Rule} (hr : r ∈ (nuProgram φ).rules) : 5 ≤ r.head.rel := by
  obtain ⟨ψ, -, hr⟩ := List.mem_flatMap.1 hr
  cases ψ <;> simp only [nodeRules, chainRules, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl <;> simp [satRel, chainRel] <;> omega

/-! ## Soundness -/

theorem chainRules_heads (ch sx : Nat) : ∀ r ∈ chainRules ch sx, r.head.rel = ch := by
  intro r hr
  simp only [chainRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl


theorem ground_unary {rel r' w : Nat} {env : Nat → Nat}
    (h : Atom.ground 4 env ⟨rel, [Term.var 0]⟩ = (r', [w, 0, 0, 0])) : env 0 = w := by
  have h' : ((rel, [env 0, 0, 0, 0]) : Fact) = (r', [w, 0, 0, 0]) := h
  injection h' with _ h2
  injection h2

theorem ground_binary {rel r' w k : Nat} {env : Nat → Nat}
    (h : Atom.ground 4 env ⟨rel, [Term.var 0, Term.var 1]⟩ = (r', [w, k, 0, 0])) :
    env 0 = w ∧ env 1 = k := by
  have h' : ((rel, [env 0, env 1, 0, 0]) : Fact) = (r', [w, k, 0, 0]) := h
  injection h' with _ h2
  injection h2 with h3 h4
  injection h4 with h5
  exact ⟨h3, h5⟩

theorem kripkeEdb_rel {M : Kripke} {f : Fact} (h : f ∈ kripkeEdb M) : f.1 ≤ 4 := by
  unfold kripkeEdb at h
  obtain ⟨w, -, hf⟩ := List.mem_flatMap.1 h
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
  rcases hf with (⟨p, -, rfl⟩ | ⟨k, -, rfl⟩) | rfl
  · cases M.label w p <;> simp [labRel, nlabRel]
  · simp [edgeRel]
  · simp [degRel]


section
variable {M : Kripke} {φ : NuCtl} {edb : List Fact} {S : Fact → Prop}
variable (hedb : ∀ f ∈ edb, f ∈ kripkeEdb M) (hS : PostFixed (nuProgram φ) edb S)
include hedb hS

/-- A fact of `S` whose relation is an EDB relation is an honest EDB fact. -/
theorem edb_of_S {f : Fact} (hf : S f) (hrel : f.1 < 5) : Dsig.Horn.Ctl.Meaning M .tt f := by
  rcases hS f hf with he | ⟨r, hr, env, hhead, -⟩
  · exact Dsig.Horn.Ctl.meaning_edb M .tt (hedb _ he)
  · have := head_rel_ge hr
    have : r.head.rel = f.1 := congrArg Prod.fst hhead
    omega

theorem S_edge {w k k1 u : Nat} (hf : S (edgeRel, [w, k, k1, u])) :
    k1 = k + 1 ∧ (M.succs w)[k]? = some u :=
  Dsig.Horn.Ctl.meaning_edge (edb_of_S hedb hS hf (by simp [edgeRel]))

theorem S_deg {w d : Nat} (hf : S (degRel, [w, d, 0, 0])) : d = (M.succs w).length :=
  Dsig.Horn.Ctl.meaning_deg (edb_of_S hedb hS hf (by simp [degRel]))

theorem S_lab {w p : Nat} (hf : S (labRel, [w, p, 0, 0])) : M.label w p = true :=
  Dsig.Horn.Ctl.meaning_lab (edb_of_S hedb hS hf (by simp [labRel]))

theorem S_nlab {w p : Nat} (hf : S (nlabRel, [w, p, 0, 0])) : M.label w p = false :=
  Dsig.Horn.Ctl.meaning_nlab (edb_of_S hedb hS hf (by simp [nlabRel]))

/-- A fact of `S` with relation `satRel φ ψ` or `chainRel φ ψ` is the head of one of `ψ`'s rules. -/
theorem S_unfold {ψ : NuCtl} (hψ : ψ ∈ subs φ) {f : Fact} (hf : S f)
    (hrel : f.1 = satRel φ ψ ∨ f.1 = chainRel φ ψ) :
    ∃ r ∈ nodeRules φ ψ, ∃ env : Nat → Nat, r.head.ground 4 env = f ∧
      ∀ a ∈ r.body, S (a.ground 4 env) := by
  rcases hS f hf with he | ⟨r, hr, env, hhead, hbody⟩
  · have h4 := kripkeEdb_rel (hedb _ he)
    have h5 : 5 ≤ f.1 := by
      rcases hrel with h | h <;> rw [h] <;> simp [satRel, chainRel] <;> omega
    omega
  · obtain ⟨χ, hχ, hr⟩ := List.mem_flatMap.1 hr
    rw [List.mem_eraseDups] at hχ
    have hrel' : r.head.rel = satRel φ ψ ∨ r.head.rel = chainRel φ ψ := by
      have := congrArg Prod.fst hhead; simp only [Atom.ground] at this; rw [this]; exact hrel
    -- the rule's head relation is `satRel φ χ` or `chainRel φ χ`, so `χ = ψ`
    have hχψ : χ = ψ := by
      have hh : r.head.rel = satRel φ χ ∨ r.head.rel = chainRel φ χ := by
        cases χ <;> simp only [nodeRules, chainRules, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl | rfl | rfl <;> simp
      rcases hh with h1 | h1 <;> rcases hrel' with h2 | h2 <;> rw [h1] at h2
      · exact idxOf_inj hχ hψ (by unfold satRel at h2; omega)
      · exact absurd h2 (satRel_ne_chainRel φ χ ψ)
      · exact absurd h2.symm (satRel_ne_chainRel φ ψ χ)
      · exact idxOf_inj hχ hψ (by unfold chainRel at h2; omega)
    subst hχψ
    exact ⟨r, hr, env, hhead, hbody⟩

/-- A chain fact in `S` covers every successor from its index on. -/
theorem S_chain {ψ : NuCtl} (hψ : ψ ∈ subs φ) {x : Nat}
    (hrules : ∀ r ∈ nodeRules φ ψ, r.head.rel = chainRel φ ψ → r ∈ chainRules (chainRel φ ψ) x)
    {w : Nat} : ∀ n k, (M.succs w).length - k = n → S (chainRel φ ψ, [w, k, 0, 0]) →
      ∀ j u, k ≤ j → (M.succs w)[j]? = some u → S (x, [u, 0, 0, 0]) := by
  intro n
  induction n with
  | zero =>
    intro k hn hc j u hj hu
    have := (List.getElem?_eq_some_iff.1 hu).1
    -- `k ≥ |succs w|`: only the `deg` rule can produce `C(w, k)`, and then `j ≥ k` has no successor
    exact absurd this (by omega)
  | succ n ih =>
    intro k hn hc j u hj hu
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hc (Or.inr rfl)
    have hrc := hrules r hr (by have := congrArg Prod.fst hhead; simpa [Atom.ground] using this)
    simp only [chainRules, List.mem_cons, List.not_mem_nil, or_false] at hrc
    have hh : env 0 = w ∧ env 1 = k := by
      rcases hrc with rfl | rfl <;> exact ground_binary hhead
    rcases hrc with rfl | rfl
    · have hd : env 1 = (M.succs (env 0)).length := S_deg hedb hS (hbody _ List.mem_cons_self)
      rw [hh.1, hh.2] at hd
      omega
    · have he : env 2 = env 1 + 1 ∧ (M.succs (env 0))[env 1]? = some (env 3) :=
        S_edge hedb hS (hbody _ List.mem_cons_self)
      have hxu : S (x, [env 3, 0, 0, 0]) := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc1 : S (chainRel φ ψ, [env 0, env 2, 0, 0]) :=
        hbody _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hh.1, hh.2] at he
      rw [hh.1] at hc1
      obtain ⟨hk1, hs⟩ := he
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have : j = k := by omega
        subst this
        rw [hs] at hu; cases hu
        exact hxu
      · have hk : k < (M.succs w).length := (List.getElem?_eq_some_iff.1 hs).1
        rw [hk1] at hc1
        exact ih (k + 1) (by omega) hc1 j u hge hu

/-- **Soundness.** Every sat fact in a post-fixpoint of `nuProgram φ` over (a subset of) the
honest encoding of `M` means its subformula. -/
theorem nuProgram_sound : ∀ ψ, ψ ∈ subs φ → ∀ w, S (satRel φ ψ, [w, 0, 0, 0]) → HoldsNu M ψ w := by
  intro ψ
  induction ψ with
  | tt => intro _ _ _; trivial
  | prop p =>
    intro hψ w hw
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hw (Or.inl rfl)
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    have h0 := ground_unary hhead
    have : M.label (env 0) p = true := S_lab hedb hS (hbody _ List.mem_cons_self)
    rw [h0] at this; exact this
  | nprop p =>
    intro hψ w hw
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hw (Or.inl rfl)
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    have h0 := ground_unary hhead
    have : M.label (env 0) p = false := S_nlab hedb hS (hbody _ List.mem_cons_self)
    rw [h0] at this; exact this
  | and a b iha ihb =>
    intro hψ w hw
    have ha : a ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    have hb : b ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hw (Or.inl rfl)
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    have h0 := ground_unary hhead
    have h1 : S (satRel φ a, [env 0, 0, 0, 0]) := hbody _ List.mem_cons_self
    have h2 : S (satRel φ b, [env 0, 0, 0, 0]) := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h0] at h1 h2
    exact ⟨iha ha w h1, ihb hb w h2⟩
  | or a b iha ihb =>
    intro hψ w hw
    have ha : a ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    have hb : b ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hw (Or.inl rfl)
    simp only [nodeRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have h0 := ground_unary hhead
      have h1 : S (satRel φ a, [env 0, 0, 0, 0]) := hbody _ List.mem_cons_self
      rw [h0] at h1
      exact Or.inl (iha ha w h1)
    · have h0 := ground_unary hhead
      have h1 : S (satRel φ b, [env 0, 0, 0, 0]) := hbody _ List.mem_cons_self
      rw [h0] at h1
      exact Or.inr (ihb hb w h1)
  | ex a iha =>
    intro hψ w hw
    have ha : a ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hw (Or.inl rfl)
    simp only [nodeRules, List.mem_singleton] at hr; subst hr
    have h0 := ground_unary hhead
    have he : env 2 = env 1 + 1 ∧ (M.succs (env 0))[env 1]? = some (env 3) :=
      S_edge hedb hS (hbody _ List.mem_cons_self)
    have h1 : S (satRel φ a, [env 3, 0, 0, 0]) := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h0] at he
    exact ⟨_, mem_of_getElem? he.2, iha ha _ h1⟩
  | ax a iha =>
    intro hψ w hw
    have ha : a ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hw (Or.inl rfl)
    simp only [nodeRules, List.mem_cons] at hr
    rcases hr with rfl | hr
    · have h0 := ground_unary hhead
      have hc : S (chainRel φ (.ax a), [env 0, 0, 0, 0]) := hbody _ List.mem_cons_self
      rw [h0] at hc
      have hall := S_chain hedb hS hψ (x := satRel φ a)
        (fun r hr _ => by
          simp only [nodeRules, List.mem_cons] at hr
          rcases hr with rfl | hr
          · simp [satRel, chainRel] at *
          · exact hr) _ 0 rfl hc
      intro u hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      exact iha ha _ (hall j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj))
    · have := chainRules_heads _ _ r hr
      have h' := congrArg Prod.fst hhead
      simp only [Atom.ground] at h'
      rw [this] at h'
      exact absurd h'.symm (satRel_ne_chainRel φ _ _)
  | eg a iha =>
    intro hψ w hw
    have ha : a ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    -- one step of the invariant: `a` holds and some successor is again in it
    have step : ∀ x, S (satRel φ (.eg a), [x, 0, 0, 0]) →
        HoldsNu M a x ∧ ∃ u ∈ M.succs x, S (satRel φ (.eg a), [u, 0, 0, 0]) := by
      intro x hx
      obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hx (Or.inl rfl)
      simp only [nodeRules, List.mem_singleton] at hr; subst hr
      have h0 := ground_unary hhead
      have h1 : S (satRel φ a, [env 0, 0, 0, 0]) := hbody _ List.mem_cons_self
      have he : env 2 = env 1 + 1 ∧ (M.succs (env 0))[env 1]? = some (env 3) :=
        S_edge hedb hS (hbody _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h3 : S (satRel φ (.eg a), [env 3, 0, 0, 0]) :=
        hbody _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [h0] at h1 he
      exact ⟨iha ha x h1, _, mem_of_getElem? he.2, h3⟩
    let Inv := {x : Nat // S (satRel φ (.eg a), [x, 0, 0, 0])}
    let next : Inv → Inv := fun x => ⟨Classical.choose (step x.1 x.2).2,
      (Classical.choose_spec (step x.1 x.2).2).2⟩
    let path : Nat → Inv := fun n => Nat.rec ⟨w, hw⟩ (fun _ x => next x) n
    refine ⟨fun n => (path n).1, rfl, fun n => ⟨?_, (step _ (path n).2).1⟩⟩
    exact (Classical.choose_spec (step (path n).1 (path n).2).2).1
  | ag a iha =>
    intro hψ w hw
    have ha : a ∈ subs φ := subs_trans (by simp [subs, mem_subs_self]) hψ
    have step : ∀ x, S (satRel φ (.ag a), [x, 0, 0, 0]) →
        HoldsNu M a x ∧ ∀ u ∈ M.succs x, S (satRel φ (.ag a), [u, 0, 0, 0]) := by
      intro x hx
      obtain ⟨r, hr, env, hhead, hbody⟩ := S_unfold hedb hS hψ hx (Or.inl rfl)
      simp only [nodeRules, List.mem_cons] at hr
      rcases hr with rfl | hr
      · have h0 := ground_unary hhead
        have h1 : S (satRel φ a, [env 0, 0, 0, 0]) := hbody _ List.mem_cons_self
        have hc : S (chainRel φ (.ag a), [env 0, 0, 0, 0]) :=
          hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [h0] at h1 hc
        have hall := S_chain hedb hS hψ (x := satRel φ (.ag a))
          (fun r hr _ => by
            simp only [nodeRules, List.mem_cons] at hr
            rcases hr with rfl | hr
            · simp [satRel, chainRel] at *
            · exact hr) _ 0 rfl hc
        refine ⟨iha ha x h1, fun u hu => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact hall j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj)
      · have := chainRules_heads _ _ r hr
        have h' := congrArg Prod.fst hhead
        simp only [Atom.ground] at h'
        rw [this] at h'
        exact absurd h'.symm (satRel_ne_chainRel φ _ _)
    intro u hu
    induction hu with
    | refl x => exact (step x hw).1
    | step hs _ ih => exact ih ((step _ hw).2 _ hs)

end

/-- From a post-fixpoint to the formula. -/
theorem gfpDerives_sound (M : Kripke) (φ : NuCtl) {edb : List Fact}
    (hedb : ∀ f ∈ edb, f ∈ kripkeEdb M) {w : Nat} (h : GfpDerives (nuProgram φ) edb (goalOf φ w)) :
    HoldsNu M φ w := by
  obtain ⟨S, hS, hg⟩ := h
  exact nuProgram_sound hedb hS φ (mem_subs_self φ) w hg

/-! ## Through the descriptor -/

def nuCircuit (φ : NuCtl) (logRows logRange : Nat) : DatalogCircuit :=
  Dsig.Horn.circuitOf (Dsig.Horn.canonProgram (nuProgram φ)) logRows logRange

/-- **Soundness of an invariant certificate.** -/
theorem nuCtlDescriptor_sound (M : Kripke) (φ : NuCtl) (logRows logRange : Nat)
    (hwf : (nuCircuit φ logRows logRange).wf = true) (pub w : TableAssignment)
    (h : Sat (Dsig.Horn.gfpDescriptor (nuCircuit φ logRows logRange)) pub w)
    (hedb : ∀ f ∈ edbFacts (nuCircuit φ logRows logRange) pub, f ∈ kripkeEdb M) (world : Nat)
    (hgoal : goalFact (nuCircuit φ logRows logRange) pub = goalOf φ world) :
    HoldsNu M φ world := by
  have hd := Dsig.Horn.hornGfpDescriptor_sound _ logRows logRange hwf pub w h
  rw [← nuCircuit, hgoal] at hd
  exact gfpDerives_sound M φ hedb hd

end Dsig.Horn.CtlNu
