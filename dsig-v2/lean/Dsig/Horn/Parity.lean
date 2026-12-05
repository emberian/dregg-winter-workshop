import Dsig.Horn.Gfp
import Dsig.Horn.Lex

/-! # Parity games through the greatest-fixpoint descriptor: progress measures as Horn clauses

Alternation (`νX. μY. …`, Büchi and parity acceptance) needs no new descriptor. A *progress
measure* (Jurdziński 2000) ranks each position by a `d`-tuple of naturals, one component per odd
priority `1, 3, …, 2d - 1`, most significant first. At a position of priority `p` the move to `u`
must satisfy `ρ(u) ≤ ρ(v)` lexicographically on the components of priority `≥ p`, strictly
when `p` is odd. Eve picks one such move; Adam's moves must all satisfy it.

`parityProgram d` states this as Datalog read with greatest-fixpoint semantics
(`Dsig.Horn.GfpDerives`, certified by `gfpDescriptor`):

* `win(v, c₀ … c_{d-1})` is a ranked winning position and `eveWins(v) :- win(v, c⃗)`.
* An Eve position of priority `p` has one rule per *disjunct* of the truncated comparison: strict
  at component `i` (components above `i` shared with the successor's, `lt(e_i, c_i)`, components
  below free), or, for even `p`, equal on the compared prefix.
* An Adam position walks its indexed successor list with a chain relation per priority, as AX does
  in `Dsig.Horn.CtlNu`.
* Comparisons are facts: `lt(a, b)` for `a < b < N` and `num(a)` for `a < N` are public EDB rows.
  `N` bounds which ranks a certificate can use (completeness), not soundness:
  `parityProgram_sound` reads `lt` as `<` and needs nothing of `num`.
  This is what keeps the descriptor unchanged: `gfpDescriptor` has no rank bounds and no arithmetic,
  so a rank column there would constrain nothing. The price is `N(N - 1)/2 + N` public rows.

`parityProgram_sound`: a post-fixpoint of the program over (a subset of) the honest encoding
containing `eveWins(v₀)` gives Eve a positional strategy, valid at every reachable Eve
position, whose every play satisfies the parity condition (the largest priority seen infinitely
often is even). The argument: choose at each position the lexicographically least rank in the
post-fixpoint (`Lex.exists_lex_min`); along a play priorities are at most `2d`, so a largest
recurring one exists (pigeonhole, `exists_max_infOften`); once priorities above an odd `q` stop
occurring, the prefix of components of priority `≥ q` never increases and strictly decreases at
each visit to `q` (`Lex.no_lex_descent`). Components need no bound for this. -/
namespace Dsig.Horn.Parity

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Horn.Lex
open Dsig.Horn (PostFixed GfpDerives)

set_option autoImplicit false

/-! ## Games -/

structure Game where
  positions : Nat
  /-- `true`: Eve chooses the move. -/
  eve : Nat → Bool
  prio : Nat → Nat
  succs : Nat → List Nat

/-- Positions reachable from `v₀` when Eve plays `σ`. -/
inductive Reach (G : Game) (σ : Nat → Nat) (v₀ : Nat) : Nat → Prop where
  | refl : Reach G σ v₀ v₀
  | step {v u : Nat} : Reach G σ v₀ v → u ∈ G.succs v → (G.eve v = true → u = σ v) → Reach G σ v₀ u

def IsPlay (G : Game) (σ : Nat → Nat) (v₀ : Nat) (π : Nat → Nat) : Prop :=
  π 0 = v₀ ∧ ∀ n, π (n + 1) ∈ G.succs (π n) ∧ (G.eve (π n) = true → π (n + 1) = σ (π n))

def InfOften (G : Game) (π : Nat → Nat) (q : Nat) : Prop := ∀ n, ∃ m, n ≤ m ∧ G.prio (π m) = q

/-- The largest priority seen infinitely often exists and is even. -/
def ParityWin (G : Game) (π : Nat → Nat) : Prop :=
  ∃ q, q % 2 = 0 ∧ InfOften G π q ∧ ∀ q', q < q' → ¬ InfOften G π q'

/-- Eve wins from `v₀`: a positional strategy, a legal move at every Eve position it reaches, all
of whose infinite plays satisfy the parity condition. Legality excludes Eve dead ends on reachable
positions; a play reaching an Adam position without moves has no infinite continuation, and Eve
wins it. -/
def EveWins (G : Game) (v₀ : Nat) : Prop :=
  ∃ σ : Nat → Nat, (∀ v, Reach G σ v₀ v → G.eve v = true → σ v ∈ G.succs v) ∧
    ∀ π, IsPlay G σ v₀ π → ParityWin G π

/-! ## Facts -/

/-- A fact with `args`, padded with zeros to width `w`. Every use has `args.length ≤ w`; past it
the padding is empty and the fact is wider than the program's. -/
def mk (w rel : Nat) (args : List Nat) : Fact := (rel, args ++ List.replicate (w - args.length) 0)

theorem mk_inj {w r r' : Nat} {a a' : List Nat} (h : mk w r a = mk w r' a') (hl : a.length = a'.length) :
    r = r' ∧ a = a' := by
  simp only [mk, Prod.mk.injEq] at h
  exact ⟨h.1, (List.append_inj h.2 hl).1⟩

theorem ground_eq (w : Nat) (env : Nat → Nat) (rel : Nat) (as : List Term) (h : as.length ≤ w) :
    Atom.ground w env ⟨rel, as⟩ = mk w rel (as.map (Term.eval env)) := by
  unfold Atom.ground mk
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Atom.termAt]
    by_cases hj : j < as.length
    · rw [List.getElem_append_left (by simpa using hj)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · rw [List.getElem_append_right (by simpa using hj)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : as.length ≤ j)]
      rfl

/-! ## The program -/

section
variable (d : Nat)

/-- Fact width: `win` has `1 + d` arguments, the chains `2 + d`, `move` 4. -/
def width : Nat := max 4 (d + 2)

def posRel : Nat := 1
def moveRel : Nat := 2
def degRel : Nat := 3
def ltRel : Nat := 4
def numRel : Nat := 5
def winsRel : Nat := 6
def winRel : Nat := 7
def chainRel (p : Nat) : Nat := 8 + p

/-- The number of rank components a priority-`p` move compares (those of priority `≥ p`). -/
def kOf (p : Nat) : Nat := d - p / 2

/-- Variables: `v = 0, k = 1, k1 = 2, u = 3`, the head's components `c t = 4 + t`, the
successor's `e t = 4 + d + t`. -/
def cV (t : Nat) : Nat := 4 + t
def eV (t : Nat) : Nat := 4 + d + t

/-- The ways a priority-`p` comparison can hold: strict at component `i < kOf p`, or (for even
`p`) equal on the compared prefix. -/
def disjuncts (p : Nat) : List (Option Nat) :=
  (List.range (kOf d p)).map some ++ (if p % 2 = 0 then [none] else [])

/-- The variable of the successor's component `t`: shared with the head's above the strict
component (or on the compared prefix for `none`). -/
def sV (p : Nat) (δ : Option Nat) (t : Nat) : Nat :=
  match δ with
  | some i => if t < i then cV t else eV d t
  | none => if t < kOf d p then cV t else eV d t

/-- `lt(e_i, c_i)`, and `num` for every head component no other atom binds (range restriction
needs some atom to bind it). So every head component lies below `N` over `gameEdb`: compared ones
through `lt` or equality with the successor's, the others through `num`. The successor's
components the comparison does not read are not constrained here. -/
def cmpAtoms (p : Nat) (δ : Option Nat) : List Atom :=
  match δ with
  | some i => ⟨ltRel, [.var (eV d i), .var (cV i)]⟩ ::
      ((List.range d).filter (fun t => decide (i < t))).map fun t => ⟨numRel, [.var (cV t)]⟩
  | none => ((List.range d).filter (fun t => decide (kOf d p ≤ t))).map fun t => ⟨numRel, [.var (cV t)]⟩

def cs : List Term := (List.range d).map fun t => .var (cV t)
def ss (p : Nat) (δ : Option Nat) : List Term := (List.range d).map fun t => .var (sV d p δ t)

def winAtom (v : Term) (args : List Term) : Atom := ⟨winRel, v :: args⟩
def chainAtom (p : Nat) (v k : Term) (args : List Term) : Atom := ⟨chainRel p, v :: k :: args⟩

private def T (i : Nat) : Term := .var i

def eveRule (p : Nat) (δ : Option Nat) : Rule :=
  ⟨winAtom (T 0) (cs d),
    [⟨posRel, [T 0, .const 1, .const p]⟩, ⟨moveRel, [T 0, T 1, T 2, T 3]⟩, winAtom (T 3) (ss d p δ)] ++
      cmpAtoms d p δ⟩

def adamRule (p : Nat) : Rule :=
  ⟨winAtom (T 0) (cs d), [⟨posRel, [T 0, .const 0, .const p]⟩, chainAtom p (T 0) (.const 0) (cs d)]⟩

def chainBase (p : Nat) : Rule :=
  ⟨chainAtom p (T 0) (T 1) (cs d),
    ⟨degRel, [T 0, T 1]⟩ :: (List.range d).map fun t => ⟨numRel, [.var (cV t)]⟩⟩

def chainStep (p : Nat) (δ : Option Nat) : Rule :=
  ⟨chainAtom p (T 0) (T 1) (cs d),
    [⟨moveRel, [T 0, T 1, T 2, T 3]⟩, winAtom (T 3) (ss d p δ)] ++ cmpAtoms d p δ ++
      [chainAtom p (T 0) (T 2) (cs d)]⟩

def winsRule : Rule := ⟨⟨winsRel, [T 0]⟩, [winAtom (T 0) (cs d)]⟩

/-- The rules of priority `p`, for a given list of comparison disjuncts. -/
def prioRulesWith (ds : List (Option Nat)) (p : Nat) : List Rule :=
  ds.map (eveRule d p) ++ [adamRule d p, chainBase d p] ++ ds.map (chainStep d p)

/-- The program for any choice of disjuncts per priority; `parityProgram` uses `disjuncts`. -/
def parityProgramWith (ds : Nat → List (Option Nat)) : Program :=
  ⟨width d, winsRule d :: (List.range (2 * d + 1)).flatMap fun p => prioRulesWith d (ds p) p⟩

def parityProgram : Program := parityProgramWith d (disjuncts d)

/-! ## The honest encoding -/

def gameEdb (G : Game) (N : Nat) : List Fact :=
  (List.range G.positions).flatMap (fun v =>
    mk (width d) posRel [v, if G.eve v then 1 else 0, G.prio v] ::
    ((List.range (G.succs v).length).map fun k =>
      mk (width d) moveRel [v, k, k + 1, (G.succs v).getD k 0]) ++
    [mk (width d) degRel [v, (G.succs v).length]]) ++
  (List.range N).flatMap (fun b => (List.range b).map fun a => mk (width d) ltRel [a, b]) ++
  (List.range N).map (fun a => mk (width d) numRel [a])

def goalOf (v : Nat) : Fact := mk (width d) winsRel [v]

end

/-! ## The comparison -/

/-- `ρ(u)` against `ρ(v)` at priority `p`: lexicographically `≤` on the first `kOf p` components,
`<` when `p` is odd. -/
def Cmp (d p : Nat) (c e : List Nat) : Prop :=
  if p % 2 = 1 then LexLt (e.take (kOf d p)) (c.take (kOf d p))
  else LexLe (e.take (kOf d p)) (c.take (kOf d p))

theorem lexLt_of_getElem : ∀ {a b : List Nat} (i : Nat) (hi : i < a.length) (hib : i < b.length),
    (∀ t (ha : t < i), a[t]'(Nat.lt_trans ha hi) = b[t]'(Nat.lt_trans ha hib)) → a[i] < b[i] → LexLt a b
  | x :: xs, y :: ys, 0, _, _, _, hlt => Or.inl hlt
  | x :: xs, y :: ys, i + 1, hi, hib, hagree, hlt => by
    refine Or.inr ⟨hagree 0 (Nat.succ_pos _), lexLt_of_getElem i (by simpa using hi) (by simpa using hib)
      (fun t ht => hagree (t + 1) (Nat.succ_lt_succ ht)) hlt⟩

/-- The meaning of one disjunct's atoms: the successor's rank compares as `Cmp` says. -/
theorem cmp_of_disjunct {d p : Nat} {δ : Option Nat} (hδ : δ ∈ disjuncts d p) (env : Nat → Nat)
    (hlt : ∀ i, δ = some i → env (eV d i) < env (cV i)) :
    Cmp d p ((List.range d).map fun t => env (cV t)) ((List.range d).map fun t => env (sV d p δ t)) := by
  have hk : kOf d p ≤ d := Nat.sub_le _ _
  unfold disjuncts at hδ
  rcases List.mem_append.1 hδ with hδ | hδ
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hδ
    have hi := List.mem_range.1 hi
    have hstrict : LexLt (((List.range d).map fun t => env (sV d p (some i) t)).take (kOf d p))
        (((List.range d).map fun t => env (cV t)).take (kOf d p)) := by
      refine lexLt_of_getElem i (by simp; omega) (by simp; omega) (fun t ht => ?_) ?_
      · simp [sV, ht]
      · simp only [List.getElem_take, List.getElem_map, List.getElem_range, sV, Nat.lt_irrefl, ↓reduceIte]
        exact hlt i rfl
    unfold Cmp
    split
    · exact hstrict
    · exact Or.inl hstrict
  · split at hδ
    · rename_i hp
      simp only [List.mem_singleton] at hδ
      subst hδ
      unfold Cmp
      split
      · omega
      refine Or.inr (List.ext_getElem (by simp) fun t h1 h2 => ?_)
      simp only [List.length_take, List.length_map, List.length_range] at h1
      simp [sV, show t < kOf d p by omega]
    · simp at hδ

/-! ## Soundness -/

theorem mem_of_getElem' {l : List Nat} {k u : Nat} (h : l[k]? = some u) : u ∈ l := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.getElem_mem hk

def winFact (d v : Nat) (c : List Nat) : Fact := mk (width d) winRel (v :: c)
def chainFact (d p v k : Nat) (c : List Nat) : Fact := mk (width d) (chainRel p) (v :: k :: c)

theorem width_ge (d : Nat) : 4 ≤ width d ∧ d + 2 ≤ width d := ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

theorem mem_rules {d : Nat} {r : Rule} (hr : r ∈ (parityProgram d).rules) :
    r = winsRule d ∨ ∃ p, p < 2 * d + 1 ∧
      ((∃ δ ∈ disjuncts d p, r = eveRule d p δ) ∨ r = adamRule d p ∨ r = chainBase d p ∨
        (∃ δ ∈ disjuncts d p, r = chainStep d p δ)) := by
  simp only [parityProgram, parityProgramWith, List.mem_cons, List.mem_flatMap, List.mem_range] at hr
  rcases hr with rfl | ⟨p, hp, hr⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨p, hp, ?_⟩
    simp only [prioRulesWith, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((⟨δ, hδ, rfl⟩ | rfl | rfl) | ⟨δ, hδ, rfl⟩)
    · exact Or.inl ⟨δ, hδ, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨δ, hδ, rfl⟩))

theorem mem_gameEdb {d : Nat} {G : Game} {N : Nat} {f : Fact} (h : f ∈ gameEdb d G N) :
    (∃ v, v < G.positions ∧ f = mk (width d) posRel [v, if G.eve v then 1 else 0, G.prio v]) ∨
    (∃ v k, k < (G.succs v).length ∧ f = mk (width d) moveRel [v, k, k + 1, (G.succs v).getD k 0]) ∨
    (∃ v, f = mk (width d) degRel [v, (G.succs v).length]) ∨
    (∃ a b, a < b ∧ f = mk (width d) ltRel [a, b]) ∨
    (∃ a, f = mk (width d) numRel [a]) := by
  unfold gameEdb at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_cons.1 h with h | h
      · exact Or.inl ⟨v, List.mem_range.1 hv, h⟩
      rcases List.mem_append.1 h with h | h
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
        exact Or.inr (Or.inl ⟨v, k, List.mem_range.1 hk, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨v, List.mem_singleton.1 h⟩))
    · obtain ⟨b, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, List.mem_range.1 ha, rfl⟩)))
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))

theorem mk_rel (w r : Nat) (a : List Nat) : (mk w r a).1 = r := rfl

section
variable {d : Nat} {G : Game} {N : Nat} {edb : List Fact} {S : Fact → Prop}
variable (hedb : ∀ f ∈ edb, f ∈ gameEdb d G N) (hS : PostFixed (parityProgram d) edb S)
include hedb hS

omit hedb hS in
theorem head_rel_ge {r : Rule} (hr : r ∈ (parityProgram d).rules) : winsRel ≤ r.head.rel := by
  rcases mem_rules hr with rfl | ⟨p, -, ⟨δ, -, rfl⟩ | rfl | rfl | ⟨δ, -, rfl⟩⟩ <;>
    simp [winsRule, eveRule, adamRule, chainBase, chainStep, winAtom, chainAtom, winsRel, winRel, chainRel] <;>
    omega

theorem edb_of_S {f : Fact} (hf : S f) (hrel : f.1 < winsRel) : f ∈ gameEdb d G N := by
  rcases hS f hf with he | ⟨r, hr, env, hhead, -⟩
  · exact hedb _ he
  · have := head_rel_ge hr
    have h2 : r.head.rel = f.1 := by rw [← hhead]; rfl
    omega

theorem S_pos {v o p : Nat} (hf : S (mk (width d) posRel [v, o, p])) :
    v < G.positions ∧ o = (if G.eve v then 1 else 0) ∧ p = G.prio v := by
  rcases mem_gameEdb (edb_of_S hedb hS hf (by show posRel < winsRel; decide)) with ⟨v', hv, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, h⟩
  · obtain ⟨-, h⟩ := mk_inj h rfl
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    exact ⟨hv, rfl, rfl⟩
  all_goals (have := congrArg Prod.fst h; simp [mk, posRel, moveRel, degRel, ltRel, numRel] at this)

theorem S_move {v k k1 u : Nat} (hf : S (mk (width d) moveRel [v, k, k1, u])) :
    k1 = k + 1 ∧ (G.succs v)[k]? = some u := by
  rcases mem_gameEdb (edb_of_S hedb hS hf (by show moveRel < winsRel; decide)) with ⟨_, _, h⟩ | ⟨v', k', hk, h⟩ | ⟨_, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, h⟩
  · have := congrArg Prod.fst h; simp [mk, posRel, moveRel] at this
  · obtain ⟨-, h⟩ := mk_inj h rfl
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
    exact ⟨rfl, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]⟩
  all_goals (have := congrArg Prod.fst h; simp [mk, moveRel, degRel, ltRel, numRel] at this)

theorem S_deg {v k : Nat} (hf : S (mk (width d) degRel [v, k])) : k = (G.succs v).length := by
  rcases mem_gameEdb (edb_of_S hedb hS hf (by show degRel < winsRel; decide)) with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨v', h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, h⟩
  · have := congrArg Prod.fst h; simp [mk, posRel, degRel] at this
  · have := congrArg Prod.fst h; simp [mk, moveRel, degRel] at this
  · obtain ⟨-, h⟩ := mk_inj h rfl
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rfl
  all_goals (have := congrArg Prod.fst h; simp [mk, degRel, ltRel, numRel] at this)

theorem S_lt {a b : Nat} (hf : S (mk (width d) ltRel [a, b])) : a < b := by
  rcases mem_gameEdb (edb_of_S hedb hS hf (by show ltRel < winsRel; decide)) with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ |
      ⟨a', b', hab, h⟩ | ⟨_, h⟩
  · have := congrArg Prod.fst h; simp [mk, posRel, ltRel] at this
  · have := congrArg Prod.fst h; simp [mk, moveRel, ltRel] at this
  · have := congrArg Prod.fst h; simp [mk, degRel, ltRel] at this
  · obtain ⟨-, h⟩ := mk_inj h rfl
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact hab
  · have := congrArg Prod.fst h; simp [mk, numRel, ltRel] at this

end

theorem ground_win (d : Nat) (env : Nat → Nat) (v : Nat) (f : Nat → Nat) :
    Atom.ground (width d) env (winAtom (.var v) ((List.range d).map fun t => .var (f t))) =
      winFact d (env v) ((List.range d).map fun t => env (f t)) := by
  unfold winAtom winFact
  rw [ground_eq _ _ _ _ (by simp; have := (width_ge d).2; omega)]
  simp [Term.eval, Function.comp_def]

theorem ground_chain (d p : Nat) (env : Nat → Nat) (v : Nat) (k : Term) (f : Nat → Nat) :
    Atom.ground (width d) env (chainAtom p (.var v) k ((List.range d).map fun t => .var (f t))) =
      chainFact d p (env v) (k.eval env) ((List.range d).map fun t => env (f t)) := by
  unfold chainAtom chainFact
  rw [ground_eq _ _ _ _ (by simp; have := (width_ge d).2; omega)]
  simp [Term.eval, Function.comp_def]

theorem ground_small (d : Nat) (env : Nat → Nat) (rel : Nat) (as : List Term) (h : as.length ≤ 4) :
    Atom.ground (width d) env ⟨rel, as⟩ = mk (width d) rel (as.map (Term.eval env)) :=
  ground_eq _ _ _ _ (Nat.le_trans h (width_ge d).1)

theorem winFact_inj {d v v' : Nat} {c c' : List Nat} (h : winFact d v c = winFact d v' c')
    (hl : c.length = c'.length) : v = v' ∧ c = c' := by
  obtain ⟨-, h⟩ := mk_inj h (by simp [hl])
  simpa using h

theorem chainFact_inj {d p p' v v' k k' : Nat} {c c' : List Nat}
    (h : chainFact d p v k c = chainFact d p' v' k' c') (hl : c.length = c'.length) :
    p = p' ∧ v = v' ∧ k = k' ∧ c = c' := by
  obtain ⟨hr, h⟩ := mk_inj h (by simp [hl])
  simp only [chainRel] at hr
  simp only [List.cons.injEq] at h
  exact ⟨by omega, h.1, h.2.1, h.2.2⟩

theorem cs_eq (d : Nat) : cs d = (List.range d).map fun t => Term.var (cV t) := rfl
theorem ss_eq (d p : Nat) (δ : Option Nat) :
    ss d p δ = (List.range d).map fun t => Term.var (sV d p δ t) := rfl

section
variable {d : Nat} {G : Game} {N : Nat} {edb : List Fact} {S : Fact → Prop}
variable (hedb : ∀ f ∈ edb, f ∈ gameEdb d G N) (hS : PostFixed (parityProgram d) edb S)
include hedb hS

omit hS in
theorem not_edb_of_rel {f : Fact} (he : f ∈ edb) (hrel : winsRel ≤ f.1) : False := by
  rcases mem_gameEdb (hedb _ he) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [mk, posRel, moveRel, degRel, ltRel, numRel, winsRel] at hrel

/-- The comparison atoms of a disjunct, true in `S`, give `Cmp`. -/
theorem cmp_of_body {p : Nat} {δ : Option Nat} (hδ : δ ∈ disjuncts d p) (env : Nat → Nat)
    (hbody : ∀ a ∈ cmpAtoms d p δ, S (a.ground (width d) env)) :
    Cmp d p ((List.range d).map fun t => env (cV t)) ((List.range d).map fun t => env (sV d p δ t)) := by
  refine cmp_of_disjunct hδ env fun i hi => ?_
  subst hi
  have h := hbody ⟨ltRel, [.var (eV d i), .var (cV i)]⟩ (by simp [cmpAtoms])
  rw [ground_small _ _ _ _ (by simp)] at h
  exact S_lt hedb hS h

/-- A chain fact in `S` covers every successor from its index on. -/
theorem S_chain {p v : Nat} {c : List Nat} (hc : c.length = d) :
    ∀ n k, (G.succs v).length - k = n → S (chainFact d p v k c) →
      ∀ j u, k ≤ j → (G.succs v)[j]? = some u →
        ∃ e, e.length = d ∧ S (winFact d u e) ∧ Cmp d p c e := by
  intro n
  induction n with
  | zero =>
    intro k hn _ j u hj hu
    have := (List.getElem?_eq_some_iff.1 hu).1
    omega
  | succ n ih =>
    intro k hn hck j u hj hu
    rcases hS _ hck with he | ⟨r, hr, env, hhead, hbody⟩
    · exact (not_edb_of_rel hedb he (by simp [chainFact, mk, chainRel, winsRel]; omega)).elim
    have hrel : r.head.rel = chainRel p := by
      have := congrArg Prod.fst hhead
      exact this
    rcases mem_rules hr with rfl | ⟨p', -, ⟨δ, -, rfl⟩ | rfl | rfl | ⟨δ, hδ, rfl⟩⟩
    · simp [winsRule, winsRel, chainRel] at hrel; omega
    · simp [eveRule, winAtom, winRel, chainRel] at hrel; omega
    · simp [adamRule, winAtom, winRel, chainRel] at hrel; omega
    · -- `C(v, d) :- deg(v, d), num(c…)`: `k` is the degree, so there is no successor at `j ≥ k`
      have hh : Atom.ground (width d) env (chainAtom p' (.var 0) (.var 1)
          ((List.range d).map fun t => .var (cV t))) = chainFact d p v k c := hhead
      rw [ground_chain] at hh
      obtain ⟨-, rfl, hk, -⟩ := chainFact_inj hh (by simp [hc])
      have hd : S (Atom.ground (width d) env ⟨degRel, [T 0, T 1]⟩) := hbody _ (by simp [chainBase])
      rw [ground_small _ _ _ _ (by simp)] at hd
      have hdeg := S_deg hedb hS hd
      have hlt := (List.getElem?_eq_some_iff.1 hu).1
      simp [Term.eval, T] at hk hdeg
      omega
    · have hh : Atom.ground (width d) env (chainAtom p' (.var 0) (.var 1)
          ((List.range d).map fun t => .var (cV t))) = chainFact d p v k c := hhead
      rw [ground_chain] at hh
      obtain ⟨hpp, rfl, hk, hcv⟩ := chainFact_inj hh (by simp [hc])
      subst hpp
      simp only [Term.eval] at hk
      have hm : S (Atom.ground (width d) env ⟨moveRel, [T 0, T 1, T 2, T 3]⟩) := hbody _ (by simp [chainStep])
      rw [ground_small _ _ _ _ (by simp)] at hm
      simp only [List.map, T, Term.eval] at hm
      obtain ⟨hk1, hsucc⟩ := S_move hedb hS hm
      have hw : S (Atom.ground (width d) env (winAtom (.var 3)
          ((List.range d).map fun t => .var (sV d p' δ t)))) := hbody _ (by simp [chainStep, ss, T])
      rw [ground_win] at hw
      have hcmp := cmp_of_body hedb hS hδ env fun a ha => hbody a (by simp [chainStep, ha])
      have hnext : S (Atom.ground (width d) env (chainAtom p' (.var 0) (.var 2)
          ((List.range d).map fun t => .var (cV t)))) := hbody _ (by simp [chainStep, cs, T])
      rw [ground_chain] at hnext
      simp only [Term.eval] at hnext
      rw [hcv] at hcmp hnext
      rw [hk] at hsucc hk1
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have : j = k := by omega
        subst this
        rw [hsucc] at hu; cases hu
        exact ⟨_, by simp, hw, hcmp⟩
      · have hlen := (List.getElem?_eq_some_iff.1 hsucc).1
        rw [hk1] at hnext
        exact ih (k + 1) (by omega) hnext j u hge hu

/-- One step of a ranked winning position: Eve has a move, or all of Adam's moves, to ranked
winning positions compared as `Cmp` says at the position's priority. -/
theorem S_win_step {v : Nat} {c : List Nat} (hc : c.length = d) (hf : S (winFact d v c)) :
    G.prio v < 2 * d + 1 ∧
    ((G.eve v = true ∧ ∃ u ∈ G.succs v, ∃ e, e.length = d ∧ S (winFact d u e) ∧ Cmp d (G.prio v) c e) ∨
     (G.eve v = false ∧ ∀ u ∈ G.succs v, ∃ e, e.length = d ∧ S (winFact d u e) ∧ Cmp d (G.prio v) c e)) := by
  rcases hS _ hf with he | ⟨r, hr, env, hhead, hbody⟩
  · exact (not_edb_of_rel hedb he (by simp [winFact, mk, winRel, winsRel])).elim
  have hrel : r.head.rel = winRel := congrArg Prod.fst hhead
  rcases mem_rules hr with rfl | ⟨p, hp, ⟨δ, hδ, rfl⟩ | rfl | rfl | ⟨δ, -, rfl⟩⟩
  · simp [winsRule, winsRel, winRel] at hrel
  · have hh : Atom.ground (width d) env (winAtom (.var 0)
        ((List.range d).map fun t => .var (cV t))) = winFact d v c := hhead
    rw [ground_win] at hh
    obtain ⟨hv, hcv⟩ := winFact_inj hh (by simp [hc])
    have hpos : S (Atom.ground (width d) env ⟨posRel, [T 0, .const 1, .const p]⟩) := hbody _ (by simp [eveRule])
    rw [ground_small _ _ _ _ (by simp)] at hpos
    simp only [List.map, T, Term.eval, hv] at hpos
    obtain ⟨-, hbit, hprio⟩ := S_pos hedb hS hpos
    subst hprio
    have heve : G.eve v = true := by cases h : G.eve v <;> simp [h] at hbit ⊢
    have hm : S (Atom.ground (width d) env ⟨moveRel, [T 0, T 1, T 2, T 3]⟩) := hbody _ (by simp [eveRule])
    rw [ground_small _ _ _ _ (by simp)] at hm
    simp only [List.map, T, Term.eval, hv] at hm
    obtain ⟨-, hsucc⟩ := S_move hedb hS hm
    have hw : S (Atom.ground (width d) env (winAtom (.var 3)
        ((List.range d).map fun t => .var (sV d (G.prio v) δ t)))) := hbody _ (by simp [eveRule, ss, T])
    rw [ground_win] at hw
    have hcmp := cmp_of_body hedb hS hδ env fun a ha => hbody a (by simp [eveRule, ha])
    rw [hcv] at hcmp
    exact ⟨hp, Or.inl ⟨heve, _, mem_of_getElem' hsucc, _, by simp, hw, hcmp⟩⟩
  · have hh : Atom.ground (width d) env (winAtom (.var 0)
        ((List.range d).map fun t => .var (cV t))) = winFact d v c := hhead
    rw [ground_win] at hh
    obtain ⟨hv, hcv⟩ := winFact_inj hh (by simp [hc])
    have hpos : S (Atom.ground (width d) env ⟨posRel, [T 0, .const 0, .const p]⟩) := hbody _ (by simp [adamRule])
    rw [ground_small _ _ _ _ (by simp)] at hpos
    simp only [List.map, T, Term.eval, hv] at hpos
    obtain ⟨-, hbit, hprio⟩ := S_pos hedb hS hpos
    have hadam : G.eve v = false := by cases h : G.eve v <;> simp [h] at hbit ⊢
    have hch : S (Atom.ground (width d) env (chainAtom p (.var 0) (.const 0)
        ((List.range d).map fun t => .var (cV t)))) := hbody _ (by simp [adamRule, cs, T])
    rw [ground_chain] at hch
    simp only [Term.eval, hv, hcv] at hch
    refine ⟨hprio ▸ hp, Or.inr ⟨hadam, fun u hu => ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    rw [← hprio]
    exact S_chain hedb hS hc _ 0 rfl hch j _ (Nat.zero_le _) (List.getElem?_eq_getElem hj)
  · simp [chainBase, chainAtom, chainRel, winRel] at hrel; omega
  · simp [chainStep, chainAtom, chainRel, winRel] at hrel; omega

end

/-! ## From the certificate to a winning strategy -/

theorem cmp_le {d p : Nat} {c e : List Nat} (h : Cmp d p c e) :
    LexLe (e.take (kOf d p)) (c.take (kOf d p)) := by
  unfold Cmp at h; split at h
  · exact Or.inl h
  · exact h

theorem cmp_lt {d p : Nat} {c e : List Nat} (hp : p % 2 = 1) (h : Cmp d p c e) :
    LexLt (e.take (kOf d p)) (c.take (kOf d p)) := by
  unfold Cmp at h; simp only [hp, ↓reduceIte] at h; exact h

/-- A smaller successor rank keeps the comparison. -/
theorem cmp_of_le {d p : Nat} {c e e' : List Nat} (h : Cmp d p c e) (hle : LexLe e' e) : Cmp d p c e' := by
  have ht := LexLe.take (kOf d p) hle
  unfold Cmp at h ⊢
  by_cases hp : p % 2 = 1
  · simp only [hp, ↓reduceIte] at h ⊢; exact lexLt_of_le_of_lt ht h
  · simp only [hp, ↓reduceIte] at h ⊢; exact lexLe_trans ht h

/-- Comparing at a priority `p ≤ q` bounds the comparison of the shorter prefix of `q`. -/
theorem cmp_prefix {d p q : Nat} {c e : List Nat} (hpq : p ≤ q) (h : Cmp d p c e) :
    LexLe (e.take (kOf d q)) (c.take (kOf d q)) := by
  have hk : kOf d q ≤ kOf d p := by unfold kOf; have := Nat.div_le_div_right (c := 2) hpq; omega
  have := LexLe.take (kOf d q) (cmp_le h)
  rwa [List.take_take, List.take_take, Nat.min_eq_left hk] at this

/-- A play whose priorities are bounded by `M` has a priority at most `M` that recurs. -/
theorem exists_infOften {G : Game} : ∀ (M : Nat) (π : Nat → Nat), (∀ n, G.prio (π n) ≤ M) →
    ∃ q, q ≤ M ∧ InfOften G π q
  | 0, π, hb => ⟨0, Nat.le_refl _, fun n => ⟨n, Nat.le_refl _, by have := hb n; omega⟩⟩
  | M + 1, π, hb => by
    by_cases hM : InfOften G π (M + 1)
    · exact ⟨M + 1, Nat.le_refl _, hM⟩
    · have hb' : ∃ b, ∀ n, b ≤ n → G.prio (π n) ≠ M + 1 := by
        apply Classical.byContradiction
        intro h
        apply hM
        intro n
        apply Classical.byContradiction
        intro hn
        exact h ⟨n, fun m hm heq => hn ⟨m, hm, heq⟩⟩
      obtain ⟨b, hbb⟩ := hb'
      obtain ⟨q, hq, hinf⟩ := exists_infOften (G := G) M (fun n => π (n + b))
        (fun n => by have := hb (n + b); have := hbb (n + b) (Nat.le_add_left _ _); omega)
      refine ⟨q, Nat.le_succ_of_le hq, fun n => ?_⟩
      obtain ⟨m, hm, hmq⟩ := hinf n
      exact ⟨m + b, Nat.le_trans hm (Nat.le_add_right _ _), hmq⟩

/-- Among the recurring priorities at most `M`, a largest one. -/
theorem exists_max_infOften {G : Game} {π : Nat → Nat} {M : Nat} (hb : ∀ n, G.prio (π n) ≤ M) :
    ∃ q, InfOften G π q ∧ ∀ q', q < q' → ¬ InfOften G π q' := by
  obtain ⟨q0, hq0, hinf0⟩ := exists_infOften M π hb
  obtain ⟨j, ⟨q, hqM, hj, hq⟩, hmin⟩ :=
    exists_min_nat (fun j => ∃ q, q ≤ M ∧ j = M - q ∧ InfOften G π q) ⟨_, q0, hq0, rfl, hinf0⟩
  refine ⟨q, hq, fun q' hqq' hq' => ?_⟩
  have hq'M : q' ≤ M := by
    obtain ⟨m, -, hm⟩ := hq' 0
    have := hb m; omega
  have := hmin (M - q') ⟨q', hq'M, rfl, hq'⟩
  omega

/-- Past some point, a play sees no priority above `q` (given none above `q` recurs and all are
at most `M`). -/
theorem eventually_le {G : Game} {π : Nat → Nat} {q : Nat}
    (hfin : ∀ q', q < q' → ¬ InfOften G π q') :
    ∀ M, ∃ n0, ∀ n, n0 ≤ n → G.prio (π n) ≤ M → G.prio (π n) ≤ q
  | 0 => ⟨0, fun n _ h => by omega⟩
  | M + 1 => by
    obtain ⟨n0, hn0⟩ := eventually_le hfin M
    by_cases hM : M + 1 ≤ q
    · exact ⟨0, fun n _ h => by omega⟩
    · have hno := hfin (M + 1) (by omega)
      have hb' : ∃ b, ∀ n, b ≤ n → G.prio (π n) ≠ M + 1 := by
        apply Classical.byContradiction
        intro h
        apply hno
        intro n
        apply Classical.byContradiction
        intro hn
        exact h ⟨n, fun m hm heq => hn ⟨m, hm, heq⟩⟩
      obtain ⟨b, hb⟩ := hb'
      refine ⟨max n0 b, fun n hn h => hn0 n (Nat.le_trans (Nat.le_max_left _ _) hn) ?_⟩
      have := hb n (Nat.le_trans (Nat.le_max_right _ _) hn)
      omega

section
variable {d : Nat} {G : Game} {N : Nat} {edb : List Fact} {S : Fact → Prop}
variable (hedb : ∀ f ∈ edb, f ∈ gameEdb d G N) (hS : PostFixed (parityProgram d) edb S)
include hedb hS

/-- **Soundness of a progress-measure certificate.** A post-fixpoint of `parityProgram d` over
(a subset of) the honest encoding of `G` that contains `eveWins(v₀)` means Eve wins from `v₀`. -/
theorem parityProgram_sound {v₀ : Nat} (hg : S (goalOf d v₀)) : EveWins G v₀ := by
  classical
  let Good : Nat → Prop := fun v => ∃ c, c.length = d ∧ S (winFact d v c)
  -- the goal is the head of `eveWins(v) :- win(v, c⃗)`
  have hgood0 : Good v₀ := by
    rcases hS _ hg with he | ⟨r, hr, env, hhead, hbody⟩
    · exact (not_edb_of_rel hedb he (by simp [goalOf, mk, winsRel])).elim
    have hrel : r.head.rel = winsRel := congrArg Prod.fst hhead
    rcases mem_rules hr with rfl | ⟨p, -, ⟨δ, -, rfl⟩ | rfl | rfl | ⟨δ, -, rfl⟩⟩
    · have hh : Atom.ground (width d) env ⟨winsRel, [.var 0]⟩ = goalOf d v₀ := hhead
      rw [ground_small _ _ _ _ (by simp)] at hh
      obtain ⟨-, hv⟩ := mk_inj hh rfl
      simp only [List.map, Term.eval, List.cons.injEq, and_true] at hv
      have hw : S (Atom.ground (width d) env (winAtom (.var 0)
          ((List.range d).map fun t => .var (cV t)))) := hbody _ (by simp [winsRule, cs, T])
      rw [ground_win, hv] at hw
      exact ⟨_, by simp, hw⟩
    all_goals simp [eveRule, adamRule, chainBase, chainStep, winAtom, chainAtom, winRel, chainRel,
      winsRel] at hrel <;> omega
  -- the least rank of each ranked position
  have hmin : ∀ v, Good v → ∃ m, (m.length = d ∧ S (winFact d v m)) ∧
      ∀ c, c.length = d ∧ S (winFact d v c) → LexLe m c := fun v hv =>
    exists_lex_min d (fun c => c.length = d ∧ S (winFact d v c)) (fun _ h => h.1) hv
  let ρ : Nat → List Nat := fun v => if h : Good v then Classical.choose (hmin v h) else []
  have hρ : ∀ v (h : Good v), ((ρ v).length = d ∧ S (winFact d v (ρ v))) ∧
      ∀ c, c.length = d ∧ S (winFact d v c) → LexLe (ρ v) c := fun v h => by
    simp only [ρ, h, ↓reduceDIte]; exact Classical.choose_spec (hmin v h)
  -- one step, at the least rank
  have step : ∀ v, Good v → G.prio v < 2 * d + 1 ∧
      ((G.eve v = true ∧ ∃ u ∈ G.succs v, Good u ∧ Cmp d (G.prio v) (ρ v) (ρ u)) ∨
       (G.eve v = false ∧ ∀ u ∈ G.succs v, Good u ∧ Cmp d (G.prio v) (ρ v) (ρ u))) := by
    intro v hv
    obtain ⟨⟨hlen, hS'⟩, -⟩ := hρ v hv
    obtain ⟨hp, hstep⟩ := S_win_step hedb hS hlen hS'
    have lift : ∀ u e, e.length = d → S (winFact d u e) → Cmp d (G.prio v) (ρ v) e →
        Good u ∧ Cmp d (G.prio v) (ρ v) (ρ u) := fun u e hl he hc =>
      ⟨⟨e, hl, he⟩, cmp_of_le hc ((hρ u ⟨e, hl, he⟩).2 e ⟨hl, he⟩)⟩
    refine ⟨hp, ?_⟩
    rcases hstep with ⟨heve, u, hu, e, hl, he, hc⟩ | ⟨hadam, hall⟩
    · exact Or.inl ⟨heve, u, hu, lift u e hl he hc⟩
    · refine Or.inr ⟨hadam, fun u hu => ?_⟩
      obtain ⟨e, hl, he, hc⟩ := hall u hu
      exact lift u e hl he hc
  have eveMove : ∀ v, Good v → G.eve v = true →
      ∃ u, u ∈ G.succs v ∧ Good u ∧ Cmp d (G.prio v) (ρ v) (ρ u) := by
    intro v hv he
    rcases (step v hv).2 with ⟨-, u, hu, h⟩ | ⟨ha, -⟩
    · exact ⟨u, hu, h⟩
    · rw [he] at ha; cases ha
  let σ : Nat → Nat := fun v =>
    if h : Good v ∧ G.eve v = true then Classical.choose (eveMove v h.1 h.2) else 0
  have hσ : ∀ v, Good v → G.eve v = true →
      σ v ∈ G.succs v ∧ Good (σ v) ∧ Cmp d (G.prio v) (ρ v) (ρ (σ v)) := fun v hv he => by
    simp only [σ, hv, he, and_self, ↓reduceDIte]
    exact Classical.choose_spec (eveMove v hv he)
  -- every move a play can make keeps the position ranked and the comparison
  have move : ∀ v u, Good v → u ∈ G.succs v → (G.eve v = true → u = σ v) →
      Good u ∧ Cmp d (G.prio v) (ρ v) (ρ u) := by
    intro v u hv hu hσv
    by_cases he : G.eve v = true
    · rw [hσv he]; exact (hσ v hv he).2
    · rcases (step v hv).2 with ⟨h, -⟩ | ⟨-, hall⟩
      · exact absurd h he
      · exact hall u hu
  have reachGood : ∀ v, Reach G σ v₀ v → Good v := by
    intro v hr
    induction hr with
    | refl => exact hgood0
    | step _ hu hσv ih => exact (move _ _ ih hu hσv).1
  refine ⟨σ, fun v hr he => (hσ v (reachGood v hr) he).1, fun π hπ => ?_⟩
  · obtain ⟨h0, hstepπ⟩ := hπ
    have hgood : ∀ n, Good (π n) := by
      intro n
      induction n with
      | zero => rw [h0]; exact hgood0
      | succ n ih => exact (move _ _ ih (hstepπ n).1 (hstepπ n).2).1
    have hcmp : ∀ n, Cmp d (G.prio (π n)) (ρ (π n)) (ρ (π (n + 1))) := fun n =>
      (move _ _ (hgood n) (hstepπ n).1 (hstepπ n).2).2
    have hbound : ∀ n, G.prio (π n) ≤ 2 * d := fun n => by have := (step _ (hgood n)).1; omega
    obtain ⟨q, hinf, hfin⟩ := exists_max_infOften hbound
    refine ⟨q, ?_, hinf, hfin⟩
    -- the largest recurring priority is even: otherwise the rank prefix of `q` descends forever
    apply Classical.byContradiction
    intro hodd
    have hq : q % 2 = 1 := by omega
    obtain ⟨n0, hn0⟩ := eventually_le hfin (2 * d)
    have hbelow : ∀ n, n0 ≤ n → G.prio (π n) ≤ q := fun n hn =>
      hn0 n hn (by have := (step _ (hgood n)).1; omega)
    have hk : kOf d q ≤ d := Nat.sub_le _ _
    refine no_lex_descent (kOf d q) (fun n => (ρ (π n)).take (kOf d q)) n0
      (fun n => by simp [(hρ _ (hgood n)).1.1, Nat.min_eq_left hk]) (fun n hn => ?_) (fun n => ?_)
    · exact cmp_prefix (hbelow n hn) (hcmp n)
    · obtain ⟨m, hm, hmq⟩ := hinf (max n n0)
      refine ⟨m, Nat.le_trans (Nat.le_max_left _ _) hm, ?_⟩
      have := hcmp m
      rw [hmq] at this
      exact cmp_lt hq this

end

end Dsig.Horn.Parity
