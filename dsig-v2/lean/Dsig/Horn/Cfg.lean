import Dsig.Datalog.Positive

/-! # Context-free membership as positive Datalog

`cfgProgram G` is the Datalog program whose least model over `wordEdb w` contains
`(ntRel A, [i, j, 0])` exactly when the nonterminal `A` generates the subword `w[i, j)`: the
CYK/Earley chart as derivable facts. A production `A → X₁ … X_k` becomes the rule

```
A(v₀, v_k) :- X₁(v₀, v₁), …, X_k(v_{k-1}, v_k)
```

where a terminal `a` is the atom `tok(v_{m-1}, a, v_m)` and an empty production is
`A(v₀, v₀) :- pos(v₀)`. No normal form is needed: every grammar is accepted as written.

The word is the extensional database: `tok(i, w[i], i + 1)` for `i < |w|` and `pos(i)` for
`i ≤ |w|`. `cfgProgram_sound` needs only that the EDB is contained in that encoding, so a verifier
that sets the public EDB rows to `wordEdb w` gets `Gen G A w` from a derivation of
`(ntRel A, [0, |w|, 0])`. The parse tree is the private derivation.

`Dsig.Horn.CfgDescriptor` composes this with the `datalog` descriptor's soundness theorem. -/
namespace Dsig.Horn.Cfg

open Dsig.Datalog.Positive

set_option autoImplicit false

inductive Sym where
  | t (a : Nat)
  | n (A : Nat)
  deriving Repr, DecidableEq

structure Grammar where
  start : Nat
  prods : List (Nat × List Sym)
  deriving Repr, DecidableEq

mutual
/-- `Gen G A w`: the nonterminal `A` derives the word `w`. -/
inductive Gen (G : Grammar) : Nat → List Nat → Prop where
  | prod {A : Nat} {rhs : List Sym} {w : List Nat} : (A, rhs) ∈ G.prods → GenSeq G rhs w → Gen G A w

/-- `GenSeq G rhs w`: the sentential form `rhs` derives `w`. -/
inductive GenSeq (G : Grammar) : List Sym → List Nat → Prop where
  | nil : GenSeq G [] []
  | t {a : Nat} {rest : List Sym} {w : List Nat} : GenSeq G rest w → GenSeq G (.t a :: rest) (a :: w)
  | n {A : Nat} {rest : List Sym} {u v : List Nat} :
      Gen G A u → GenSeq G rest v → GenSeq G (.n A :: rest) (u ++ v)
end

def Grammar.Language (G : Grammar) (w : List Nat) : Prop := Gen G G.start w

/-! ## The program -/

def tokRel : Nat := 1
def posRel : Nat := 2
def ntRel (A : Nat) : Nat := A + 3

def symAtom (m : Nat) : Sym → Atom
  | .t a => ⟨tokRel, [.var m, .const a, .var (m + 1)]⟩
  | .n B => ⟨ntRel B, [.var m, .var (m + 1)]⟩

def bodyAtoms : List Sym → Nat → List Atom
  | [], _ => []
  | X :: rest, m => symAtom m X :: bodyAtoms rest (m + 1)

def prodRule (p : Nat × List Sym) : Rule :=
  match p.2 with
  | [] => ⟨⟨ntRel p.1, [.var 0, .var 0]⟩, [⟨posRel, [.var 0]⟩]⟩
  | rhs => ⟨⟨ntRel p.1, [.var 0, .var rhs.length]⟩, bodyAtoms rhs 0⟩

def cfgProgram (G : Grammar) : Program := ⟨3, G.prods.map prodRule⟩

/-- The word as facts: `tok(i, w[i], i + 1)` and `pos(i)`, padded to width 3. -/
def wordEdb (w : List Nat) : List Fact :=
  (List.range w.length).map (fun i => (tokRel, [i, w.getD i 0, i + 1])) ++
    (List.range (w.length + 1)).map (fun i => (posRel, [i, 0, 0]))

/-- The fact the verifier asks for: the start symbol spans the whole word. -/
def goalOf (G : Grammar) (w : List Nat) : Fact := (ntRel G.start, [0, w.length, 0])

/-! ## Soundness -/

/-- `w[i, j)`. -/
def slice (w : List Nat) (i j : Nat) : List Nat := (w.drop i).take (j - i)

theorem slice_append (w : List Nat) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    slice w i k = slice w i j ++ slice w j k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hjk
  unfold slice
  rw [show i + d + e - i = d + e by omega, show i + d - i = d by omega,
    show i + d + e - (i + d) = e by omega, List.take_add, List.drop_drop]

theorem slice_self (w : List Nat) (i : Nat) : slice w i i = [] := by
  simp [slice]

theorem slice_succ (w : List Nat) {i : Nat} (hi : i < w.length) :
    slice w i (i + 1) = [w.getD i 0] := by
  unfold slice
  rw [show i + 1 - i = 1 by omega]
  simp [List.take_one, List.getD, hi]

/-- What every derivable fact of `cfgProgram G` over (a subset of) `wordEdb w` means. -/
def Meaning (G : Grammar) (w : List Nat) (f : Fact) : Prop :=
  (f.1 = tokRel ∧ ∃ i, i < w.length ∧ f.2 = [i, w.getD i 0, i + 1]) ∨
  (f.1 = posRel ∧ ∃ i, i ≤ w.length ∧ f.2 = [i, 0, 0]) ∨
  (∃ A i j, f = (ntRel A, [i, j, 0]) ∧ i ≤ j ∧ j ≤ w.length ∧ Gen G A (slice w i j))

theorem meaning_edb (G : Grammar) (w : List Nat) {f : Fact} (h : f ∈ wordEdb w) : Meaning G w f := by
  unfold wordEdb at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨rfl, i, List.mem_range.1 hi, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact Or.inr (Or.inl ⟨rfl, i, Nat.lt_succ_iff.1 (List.mem_range.1 hi), rfl⟩)

theorem ntRel_ne_tok (A : Nat) : ntRel A ≠ tokRel := by unfold ntRel tokRel; omega
theorem ntRel_ne_pos (A : Nat) : ntRel A ≠ posRel := by unfold ntRel posRel; omega
theorem ntRel_inj {A B : Nat} (h : ntRel A = ntRel B) : A = B := by unfold ntRel at h; omega

/-- A nonterminal fact's meaning. -/
theorem meaning_nt {G : Grammar} {w : List Nat} {B i j : Nat}
    (h : Meaning G w (ntRel B, [i, j, 0])) : i ≤ j ∧ j ≤ w.length ∧ Gen G B (slice w i j) := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨A, i', j', he, hij, hj, hg⟩
  · exact absurd h1 (ntRel_ne_tok B)
  · exact absurd h1 (ntRel_ne_pos B)
  · simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨hA, rfl, rfl, -⟩ := he
    rw [ntRel_inj hA]
    exact ⟨hij, hj, hg⟩

theorem ground_symAtom_t (env : Nat → Nat) (m a : Nat) :
    (symAtom m (.t a)).ground 3 env = (tokRel, [env m, a, env (m + 1)]) := rfl

theorem ground_symAtom_n (env : Nat → Nat) (m B : Nat) :
    (symAtom m (.n B)).ground 3 env = (ntRel B, [env m, env (m + 1), 0]) := rfl

/-- The body of a production, read through `Meaning`, is a chain of positions spanning a
derivation of the right-hand side. -/
theorem bodyAtoms_sound (G : Grammar) (w : List Nat) (env : Nat → Nat) :
    ∀ (rhs : List Sym) (m : Nat), (∀ a ∈ bodyAtoms rhs m, Meaning G w (a.ground 3 env)) →
      env m ≤ env (m + rhs.length) ∧ GenSeq G rhs (slice w (env m) (env (m + rhs.length))) ∧
        (rhs = [] ∨ env (m + rhs.length) ≤ w.length)
  | [], m, _ => by simp [slice_self, GenSeq.nil]
  | X :: rest, m, hb => by
    have hX := hb _ List.mem_cons_self
    have hrest : ∀ a ∈ bodyAtoms rest (m + 1), Meaning G w (a.ground 3 env) :=
      fun a ha => hb a (List.mem_cons_of_mem _ ha)
    have hlen : m + (X :: rest).length = (m + 1) + rest.length := by simp; omega
    rw [hlen]
    -- the first symbol spans `[env m, env (m+1))` with `env (m+1) ≤ |w|`
    have first : env m ≤ env (m + 1) ∧ env (m + 1) ≤ w.length ∧
        ∀ (rest' : List Sym) (v : List Nat), GenSeq G rest' v →
          GenSeq G (X :: rest') (slice w (env m) (env (m + 1)) ++ v) := by
      cases X with
      | t a =>
        rw [ground_symAtom_t] at hX
        rcases hX with ⟨-, i, hi, he⟩ | ⟨h1, _⟩ | ⟨A, _, _, he, _⟩
        · simp only [List.cons.injEq] at he
          obtain ⟨h1, rfl, h3, -⟩ := he
          refine ⟨by omega, by omega, fun rest' v hv => ?_⟩
          rw [h1, h3, slice_succ w hi]
          exact GenSeq.t hv
        · exact absurd h1 (by unfold tokRel posRel; omega)
        · exact absurd (congrArg Prod.fst he) (Ne.symm (ntRel_ne_tok A))
      | n B =>
        rw [ground_symAtom_n] at hX
        obtain ⟨hij, hj, hg⟩ := meaning_nt hX
        exact ⟨hij, hj, fun rest' v hv => GenSeq.n hg hv⟩
    obtain ⟨h1, h1w, hg1⟩ := first
    match rest, hrest with
    | [], _ =>
      refine ⟨h1, ?_, Or.inr h1w⟩
      have := hg1 [] [] GenSeq.nil
      simpa using this
    | Y :: rest', hrest =>
      obtain ⟨h2, hg2, hw2⟩ := bodyAtoms_sound G w env (Y :: rest') (m + 1) hrest
      have hw2' : env (m + 1 + (Y :: rest').length) ≤ w.length := by
        rcases hw2 with h | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact h
      refine ⟨Nat.le_trans h1 h2, ?_, Or.inr hw2'⟩
      rw [slice_append w h1 h2]
      exact hg1 _ _ hg2

/-- Every fact derivable from a subset of the word's encoding means what it says. -/
theorem derives_meaning (G : Grammar) (w : List Nat) {edb : List Fact}
    (hedb : ∀ f ∈ edb, f ∈ wordEdb w) {f : Fact} (h : Derives (cfgProgram G) edb f) :
    Meaning G w f := by
  induction h with
  | edb hf => exact meaning_edb G w (hedb _ hf)
  | @fire r env hr _ ih =>
    obtain ⟨⟨A, rhs⟩, hp, rfl⟩ := List.mem_map.1 hr
    match rhs, hp, ih with
    | [], hp, ih =>
      have hpos : Meaning G w (posRel, [env 0, 0, 0]) := ih _ List.mem_cons_self
      rcases hpos with ⟨h1, _⟩ | ⟨-, i, hi, he⟩ | ⟨B, _, _, he, _⟩
      · exact absurd h1 (by unfold tokRel posRel; omega)
      · simp only [List.cons.injEq] at he
        refine Or.inr (Or.inr ⟨A, env 0, env 0, rfl, Nat.le_refl _, by omega, ?_⟩)
        rw [slice_self]
        exact Gen.prod hp GenSeq.nil
      · exact absurd (congrArg Prod.fst he) (Ne.symm (ntRel_ne_pos B))
    | X :: rest, hp, ih =>
      obtain ⟨hle, hg, hw⟩ := bodyAtoms_sound G w env (X :: rest) 0 ih
      have hw' : env (0 + (X :: rest).length) ≤ w.length := by
        rcases hw with h | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact h
      simp only [Nat.zero_add] at hle hg hw'
      exact Or.inr (Or.inr ⟨A, env 0, env (X :: rest).length, rfl, hle, hw', Gen.prod hp hg⟩)

theorem slice_full (w : List Nat) : slice w 0 w.length = w := by
  simp [slice]

/-- **Soundness.** A derivation of the goal from (a subset of) the word's encoding is a parse. -/
theorem cfgProgram_sound (G : Grammar) (w : List Nat) {edb : List Fact}
    (hedb : ∀ f ∈ edb, f ∈ wordEdb w) (h : Derives (cfgProgram G) edb (goalOf G w)) :
    G.Language w := by
  have := meaning_nt (derives_meaning G w hedb h)
  rw [slice_full] at this
  exact this.2.2

end Dsig.Horn.Cfg
