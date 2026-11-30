import Dsig.Emit.DatalogSound
import Dsig.Horn.Cfg
import Dsig.Tooth

/-! # Parse certificates through the `datalog` descriptor

`cfgCircuit G logRows logRange` is the `datalog` circuit of `cfgProgram G`, with `vars` and
`slots` computed the way `Dsig.Emit.Datalog.parseDatalog` computes them, so the `.dl` text
`cfgDlText G` that `dsig-emit datalog` compiles is this circuit (`#guard` below checks it for the
fixture grammar).

`cfgDescriptor_sound` is the only theorem a parse certificate needs, and it has no circuit
reasoning of its own: `compileDatalogDescriptor_sound` turns a satisfying assignment into a
derivation, and `cfgProgram_sound` turns the derivation into a parse. The verifier sets the
public EDB rows to the word's encoding and the goal to `(ntRel G.start, [0, |w|, 0])`; the parse
tree stays in the committed columns.

Teeth (semantic: each names a weakening of the translation or of the verifier and a word outside
the language that the weakened version accepts):

* `tooth_cfg_prover_edb`: if the prover chooses the EDB, a forged `tok` fact parses `b` as `a`.
* `tooth_cfg_any_letter`: a translation whose terminal atoms forget the letter parses `b`.
* `tooth_cfg_unchained`: a translation whose body atoms do not share positions parses `aabb`
  with `S → a b`. -/
namespace Dsig.Horn.Cfg

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Ir Dsig.Piop

set_option autoImplicit false

/-- Variables a production's rule uses: positions `0 .. k`. -/
def prodVars (p : Nat × List Sym) : Nat := if p.2.isEmpty then 1 else p.2.length + 1

def cfgCircuit (G : Grammar) (logRows logRange : Nat) : DatalogCircuit :=
  { prog := cfgProgram G
    vars := G.prods.foldl (fun m p => max m (prodVars p)) 0
    slots := (cfgProgram G).rules.foldl (fun m r => max m r.body.length) 0
    logRows := logRows, logRange := logRange }

/-- **Soundness of a parse certificate.** A satisfying assignment of the `datalog` descriptor of
`cfgProgram G`, whose public EDB rows encode `word` and whose public goal is the start symbol
over the whole word, means `word ∈ L(G)`. -/
theorem cfgDescriptor_sound (G : Grammar) (logRows logRange : Nat)
    (hwf : (cfgCircuit G logRows logRange).wf = true) (pub w : TableAssignment)
    (h : Sat (compileDatalogDescriptor (cfgCircuit G logRows logRange)) pub w) (word : List Nat)
    (hedb : ∀ f ∈ edbFacts (cfgCircuit G logRows logRange) pub, f ∈ wordEdb word)
    (hgoal : goalFact (cfgCircuit G logRows logRange) pub = goalOf G word) :
    G.Language word := by
  have hd := Dsig.Emit.Datalog.Sound.compileDatalogDescriptor_sound _ hwf pub w h
  rw [hgoal] at hd
  exact cfgProgram_sound G word hedb hd

/-! ## The `.dl` text

Relations are declared `tok/3`, `pos/1`, then one binary relation per nonterminal `0 .. n-1`,
so the parser numbers them `1`, `2`, `A + 3`. Variables are `v0 .. vk` in order of first
occurrence, which is the order `numberTerms` assigns. -/

def numNonterminals (G : Grammar) : Nat :=
  G.prods.foldl (fun m p => max m (p.2.foldl (fun m s => match s with
    | .n B => max m (B + 1) | .t _ => m) (p.1 + 1))) (G.start + 1)

private def symText (m : Nat) : Sym → String
  | .t a => s!"tok(v{m}, {a}, v{m + 1})"
  | .n B => s!"n{B}(v{m}, v{m + 1})"

def prodText (p : Nat × List Sym) : String :=
  match p.2 with
  | [] => s!"n{p.1}(v0, v0) :- pos(v0).\n"
  | rhs => s!"n{p.1}(v0, v{rhs.length}) :- " ++
      ", ".intercalate (rhs.zipIdx.map fun (X, m) => symText m X) ++ ".\n"

def cfgDlText (G : Grammar) (logRows logRange : Nat) : String :=
  ".decl tok(i: number, a: number, j: number)\n.decl pos(i: number)\n" ++
  String.join ((List.range (numNonterminals G)).map fun A => s!".decl n{A}(i: number, j: number)\n") ++
  s!".circuit log_rows {logRows} log_range {logRange}\n" ++
  String.join (G.prods.map prodText)

/-! ## Fixture: balanced brackets with an empty production

`S → ε | ( S ) S` over the letters `( = 1`, `) = 2`. -/

def bracketGrammar : Grammar :=
  { start := 0, prods := [(0, []), (0, [.t 1, .n 0, .t 2, .n 0])] }

example : (cfgCircuit bracketGrammar 5 5).wf = true := by decide

#guard ((parseDatalog (cfgDlText bracketGrammar 5 5)).toOption.map (·.circuit)) ==
  some (cfgCircuit bracketGrammar 5 5)

/-! ## Teeth -/

/-- `S → a` with `a = 1`; the word `[2]` is not in its language. -/
def oneLetter : Grammar := { start := 0, prods := [(0, [.t 1])] }

theorem oneLetter_rejects_two : ¬ oneLetter.Language [2] := by
  intro h
  cases h with
  | prod hp hs =>
    simp only [oneLetter, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    cases hs

/-- If the prover chooses the EDB, the fact `tok(0, 1, 1)` parses the word `[2]`. -/
#tooth tooth_cfg_prover_edb :
    Derives (cfgProgram oneLetter) [(tokRel, [0, 1, 1])] (goalOf oneLetter [2]) ∧
      ¬ ((tokRel, [0, 1, 1]) ∈ wordEdb [2]) ∧ ¬ oneLetter.Language [2] :=
  ⟨Derives.fire (r := prodRule (0, [.t 1])) (fun v => if v = 0 then 0 else 1)
      List.mem_cons_self (fun a ha => by
        simp only [prodRule, bodyAtoms, symAtom, List.mem_singleton] at ha
        subst ha; exact Derives.edb List.mem_cons_self),
    by decide, oneLetter_rejects_two⟩

/-- A terminal atom that forgets its letter. -/
def symAtomAnyLetter (m : Nat) : Sym → Atom
  | .t _ => ⟨tokRel, [.var m, .var 1000, .var (m + 1)]⟩
  | .n B => ⟨ntRel B, [.var m, .var (m + 1)]⟩

def anyLetterProgram (G : Grammar) : Program :=
  ⟨3, G.prods.map fun p => ⟨⟨ntRel p.1, [.var 0, .var p.2.length]⟩,
    p.2.zipIdx.map fun (X, m) => symAtomAnyLetter m X⟩⟩

/-- Forgetting the letter parses `[2]` with `S → 1` from the honest EDB. -/
#tooth tooth_cfg_any_letter :
    Derives (anyLetterProgram oneLetter) (wordEdb [2]) (goalOf oneLetter [2]) ∧
      ¬ oneLetter.Language [2] :=
  ⟨Derives.fire (r := ⟨⟨ntRel 0, [.var 0, .var 1]⟩, [symAtomAnyLetter 0 (.t 1)]⟩)
      (fun v => if v = 0 then 0 else if v = 1 then 1 else 2) List.mem_cons_self (fun a ha => by
        simp only [List.mem_singleton] at ha
        subst ha; exact Derives.edb (by decide)),
    oneLetter_rejects_two⟩

/-- `S → a b` with `a = 1`, `b = 2`. -/
def ab : Grammar := { start := 0, prods := [(0, [.t 1, .t 2])] }

theorem ab_rejects_aabb : ¬ ab.Language [1, 1, 2, 2] := by
  intro h
  cases h with
  | prod hp hs =>
    simp only [ab, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    cases hs with
    | t hs => cases hs

/-- Body atoms with their own positions: `S(v0, v3) :- tok(v0, a, v1), tok(v2, b, v3)`. -/
def unchainedAb : Program :=
  ⟨3, [⟨⟨ntRel 0, [.var 0, .var 3]⟩,
    [⟨tokRel, [.var 0, .const 1, .var 1]⟩, ⟨tokRel, [.var 2, .const 2, .var 3]⟩]⟩]⟩

/-- Unchained positions parse `aabb` with `S → a b` from the honest EDB. -/
#tooth tooth_cfg_unchained :
    Derives unchainedAb (wordEdb [1, 1, 2, 2]) (goalOf ab [1, 1, 2, 2]) ∧
      ¬ ab.Language [1, 1, 2, 2] :=
  ⟨Derives.fire (r := unchainedAb.rules[0]) (fun v => [0, 1, 3, 4].getD v 0) List.mem_cons_self
      (fun a ha => by
        simp only [unchainedAb, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl <;> exact Derives.edb (by decide)),
    ab_rejects_aabb⟩

end Dsig.Horn.Cfg
