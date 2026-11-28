import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Automata.AdvancedZoo

/-! # Certificate descriptors

Descriptor generators for the angelic certificate checkers, emitted to
`crates/dsig-certs/descriptors/`.

## `nfa_absence`: `w ∉ L(A)` from an upper-closed subset trace

`compileNfaAbsenceDescriptor A logRows` compiles the certificate of
`Dsig.Automata.checkNfaUpperSubset` for a fixed NFA `A : Nfa (Fin σ) n` into one trace table
with one row per input position. The word is committed as a one-hot symbol vector over the
alphabet `Fin σ` extended with a padding symbol `σ` that loops on every state; the padded word
is accepted by the padded automaton iff its unpadded projection is accepted by `A`.

Row `i` holds the state set `cur` before the letter and a superset `nxt` of its successor set.
Gates (all bit columns are boolean, `sel` is one-hot):
* `init`:  on row 0, every initial state is in `cur`.
* `close_r`: `(1 - nxt_r) * Σ_x sel_x * Σ_{q ∈ pred(r, x)} cur_q = 0`. The inner sum is a count of
  at most `n < p61` ones, so it vanishes iff no active predecessor reaches `r` on the row's letter.
* `final`: on the last row, `nxt` contains no accepting state.
The bus `nfa_run` chains `nxt` of row `i` to `cur` of row `i + 1` through 30-bit packed limbs,
anchored by the boundary table at positions `0` and `T`.

The circuit size is `O(T · (n + σ + |E|))` field operations; the subset construction is never
determinised.
-/
namespace Dsig.Emit.Certs

open Dsig.Ir
open Dsig.Automata

set_option autoImplicit false

/-- `Σ xs`, using the IR's arity rules (`add` needs two or more terms). -/
def sumE : List EmitExpr → EmitExpr
  | [] => .const 0
  | [x] => x
  | xs => .add xs

def limbBits : Nat := 30

def curCol (q : Nat) : String := s!"c{q}"
def nxtCol (q : Nat) : String := s!"n{q}"
def selCol (x : Nat) : String := s!"s{x}"

/-- Number of 30-bit limbs needed for `n` state bits (at least one). -/
def limbCount (n : Nat) : Nat := max 1 ((n + limbBits - 1) / limbBits)

/-- The `k`-th packed limb `Σ_j 2^j bit_(30k+j)` of a state-bit vector. -/
def packLimb (col : Nat → String) (n k : Nat) : EmitExpr :=
  sumE ((List.range limbBits).filterMap fun j =>
    let q := limbBits * k + j
    if q < n then some (if j = 0 then .col (col q) else .mul [.const (2 ^ j), .col (col q)]) else none)

def packed (col : Nat → String) (n : Nat) : List EmitExpr :=
  (List.range (limbCount n)).map (packLimb col n)

/-- Predecessors of `r` on letter `x` (the padding letter `σ` is the identity). -/
def preds {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) (x : Nat) : List Nat :=
  if h : x < σ then
    ((List.finRange n).filter fun q => A.edge q ⟨x, h⟩ r).map Fin.val
  else [r.val]

def closeGate {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) : EmitPolyGate :=
  let terms := (List.range (σ + 1)).filterMap fun x =>
    match preds A r x with
    | [] => none
    | ps => some (EmitExpr.mul [.col (selCol x), sumE (ps.map fun q => .col (curCol q))])
  { name := s!"close_{r.val}"
    table := "step"
    expr := .mul [.sub (.const 1) (.col (nxtCol r.val)), sumE terms] }

def compileNfaAbsenceDescriptor {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) : CanonicalDescriptor :=
  let T := 1 <<< logRows
  let states := List.finRange n
  let inits := (states.filter A.init).map Fin.val
  let accs := (states.filter A.accept).map Fin.val
  let limbs := limbCount n
  let firstVals := 1 :: (List.range (T - 1)).map fun _ => 0
  let lastVals := (List.range (T - 1)).map (fun _ => 0) ++ [1]
  let boolGates :=
    (List.range (σ + 1)).map (fun x => mkBoolGate s!"bool_s{x}" "step" (selCol x)) ++
    states.map (fun q => mkBoolGate s!"bool_c{q.val}" "step" (curCol q.val)) ++
    states.map (fun q => mkBoolGate s!"bool_n{q.val}" "step" (nxtCol q.val))
  let onehot : EmitPolyGate :=
    { name := "onehot", table := "step",
      expr := .sub (sumE ((List.range (σ + 1)).map fun x => .col (selCol x))) (.const 1) }
  let initGate : List EmitPolyGate :=
    if inits.isEmpty then [] else
      [{ name := "init", table := "step",
         expr := .mul [.col "is_first", sumE (inits.map fun q => .sub (.const 1) (.col (curCol q)))] }]
  let finalGate : List EmitPolyGate :=
    if accs.isEmpty then [] else
      [{ name := "final", table := "step",
         expr := .mul [.col "is_last", sumE (accs.map fun q => .col (nxtCol q))] }]
  let closeGates := (states.filter fun r => !(List.range (σ + 1)).all fun x => (preds A r x).isEmpty).map
    (closeGate A)
  { tables := [
      { name := "step"
        logRows := logRows
        columns :=
          [.preprocessedIndex "i", .preprocessedValues "is_first" firstVals,
           .preprocessedValues "is_last" lastVals] ++
          (List.range (σ + 1)).map (fun x => .committed (selCol x)) ++
          states.map (fun q => .committed (curCol q.val)) ++
          states.map (fun q => .committed (nxtCol q.val)) },
      { name := "bnd"
        logRows := 1
        columns :=
          [.preprocessedValues "pos" [0, T], .preprocessedValues "push" [1, 0],
           .preprocessedValues "pop" [0, 1]] ++
          (List.range limbs).map (fun k => .committed s!"limb{k}") }
    ]
    polyGates := boolGates ++ [onehot] ++ initGate ++ closeGates ++ finalGate
    logupPulls := []
    linmemBuses := [
      { name := "nfa_run"
        terms := [
          { op := "push", table := "step", multiplicity := .const 1,
            tuple := .add [.col "i", .const 1] :: packed nxtCol n },
          { op := "pop", table := "step", multiplicity := .const 1,
            tuple := .col "i" :: packed curCol n },
          { op := "push", table := "bnd", multiplicity := .col "push",
            tuple := .col "pos" :: (List.range limbs).map fun k => .col s!"limb{k}" },
          { op := "pop", table := "bnd", multiplicity := .col "pop",
            tuple := .col "pos" :: (List.range limbs).map fun k => .col s!"limb{k}" }
        ] }
    ]
    beforeBounds := []
    keccakCalls := [] }

/-! ### Emitted instances -/

/-- `(a|b)* a (a|b)^k`: the `k`-th letter from the end is `a` (`0`). `k + 2` states; its minimal
DFA has `2^(k+1)` states. -/
def kthFromEndNfa (k : Nat) : Nfa (Fin 2) (k + 2) where
  init q := q.val == 0
  accept q := q.val == k + 1
  edge q x r :=
    (q.val == 0 && r.val == 0) ||
    (q.val == 0 && x.val == 0 && r.val == 1) ||
    (1 ≤ q.val && q.val ≤ k && r.val == q.val + 1)

/-- A secret-scanner blocklist over a 5-class alphabet: any occurrence of `A K I A` followed
by at least four key characters. Classes: `0 = 'A'`, `1 = 'K'`, `2 = 'I'`, `3` = other
`[A-Z0-9]`, `4` = anything else. States: `0` scanning, `1..4` matched `A`, `AK`, `AKI`,
`AKIA`, `5..8` key characters, `8` sticky accept. -/
def akiaNfa : Nfa (Fin 5) 9 where
  init q := q.val == 0
  accept q := q.val == 8
  edge q x r :=
    let keyChar := x.val ≤ 3
    (q.val == 0 && r.val == 0) ||
    (q.val == 0 && x.val == 0 && r.val == 1) ||
    (q.val == 1 && x.val == 1 && r.val == 2) ||
    (q.val == 2 && x.val == 2 && r.val == 3) ||
    (q.val == 3 && x.val == 0 && r.val == 4) ||
    (4 ≤ q.val && q.val ≤ 7 && keyChar && r.val == q.val + 1) ||
    (q.val == 8 && r.val == 8)

def nfaKthFromEndDescriptor : CanonicalDescriptor := compileNfaAbsenceDescriptor (kthFromEndNfa 20) 6
def nfaAkiaDescriptor : CanonicalDescriptor := compileNfaAbsenceDescriptor akiaNfa 7

def certEmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("nfa_absence_kth20", nfaKthFromEndDescriptor),
  ("nfa_absence_akia", nfaAkiaDescriptor)
]

#guard certEmittedDescriptors.all (fun (_, d) => (validateDescriptor d).isOk)

end Dsig.Emit.Certs
