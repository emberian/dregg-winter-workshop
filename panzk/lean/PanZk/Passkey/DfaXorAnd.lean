import PanZk.Zkvm.XorAnd
import Dsig.Automata.Compositional

/-! # `PanZk.Passkey.DfaXorAnd` — a byte automaton as XOR-AND rows

For any `A : FinDfa` over bytes and a *sink* state (absorbing, not accepting), `dfaCircuit A sink
n pad` reads `n` bytes from its input wires (bit `j` of byte `i` is wire `8 i + j`) and has one
output form. `dfaCircuit_sound` proves one direction: a satisfying assignment whose output is `1`
holds bytes that `A` accepts followed by `pad` zeros. The other direction, that the honest wires
of accepted bytes give `1`, is checked in Rust on the vectors (`tests/cdj_xorand.rs`), not proved.

The state is kept one-hot over the states other than the sink (`Plan.sts`); the sink is the
all-zero vector. Per byte:

* `oneHot` decodes the 8 bits into 256 minterms (255 AND rows);
* one row per byte class: bytes whose transitions agree on every tracked state form a class
  (`rep`), and the class wire is the XOR of its minterms. Its `A` form is the constant `1`, so
  the row is linear: VOLE-in-the-head derives it and commits nothing;
* one AND row per pair `(q, t)` of tracked states with some class leading `q` to `t`:
  `state q · (XOR of those classes)`; the next state bit `t` is the XOR of its pairs.

After the last byte, acceptance after `pad` zeros is a fixed function of the state, so the
output is the XOR of the tracked states it accepts from, and the padding costs no rows.

The plan is computed once from `A` (`plan`), so the emitter does not re-run the automaton per
byte; soundness is stated for the plan `plan` computes, for every automaton. -/

namespace PanZk.Passkey.DfaXorAnd

open PanZk.Zkvm.XorAnd
open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)

set_option autoImplicit false

/-- The number little-endian bit forms denote. -/
def bitsVal (w : Nat → Bool) : List Lin → Nat
  | [] => 0
  | b :: bs => (if b.val w then 1 else 0) + 2 * bitsVal w bs

/-- The XOR of a list of forms. -/
def xorL : List Lin → Lin
  | [] => Lin.const false
  | l :: ls => l.add (xorL ls)

/-- `h · b` for every `h`. -/
def prods (b : Lin) : List Lin → B (List Lin)
  | [] => pure []
  | h :: hs => do
    let p ← emit h b (Lin.const false)
    let ps ← prods b hs
    pure (p :: ps)

/-- `[h₀ (1 + b), h₀ b, h₁ (1 + b), h₁ b, ...]` from `hs` and `ps = [h₀ b, h₁ b, ...]`. -/
def interleave : List Lin → List Lin → List Lin
  | h :: hs, p :: ps => h.add p :: p :: interleave hs ps
  | _, _ => []

/-- The `2 ^ bs.length` minterms of `bs`: entry `a` is `1` exactly when `bitsVal bs = a`. -/
def oneHot : List Lin → B (List Lin)
  | [] => pure [Lin.const true]
  | b :: bs => do
    let hs ← oneHot bs
    let ps ← prods b hs
    pure (interleave hs ps)

/-- The bytes, as the bits of input wires: byte `i` is wires `8 i .. 8 i + 7`. -/
def byteForms (n : Nat) : List (List Lin) :=
  (List.range n).map fun i => (List.range 8).map fun j => Lin.wire (8 * i + j)

/-! ## The plan -/

/-- What `dfaCircuit` reads off the automaton once. -/
structure Plan where
  /-- The tracked states: every state but the sink. -/
  sts : List Nat
  /-- One representative byte per class. -/
  reps : List Nat
  /-- For each representative, the bytes of its class. -/
  members : List (Nat × List Nat)
  /-- For each tracked target `t`, the tracked sources with some class leading to `t`, and
  those classes' representatives. -/
  tbl : List (Nat × List (Nat × List Nat))

/-- A byte's transitions on the tracked states. -/
def col (A : FinDfa) (sts : List Nat) (a : Nat) : List Nat := sts.map fun q => A.step q a

/-- The least byte whose transitions on the tracked states are `a`'s. -/
def rep (A : FinDfa) (sts : List Nat) (a : Nat) : Nat :=
  ((List.range 256).find? fun a' => col A sts a' == col A sts a).getD a

/-- `rep` of every byte, computing each byte's transitions once. -/
def repTable (A : FinDfa) (sts : List Nat) : List Nat :=
  let cl := (List.range 256).map (col A sts)
  (List.range 256).map fun a => ((List.range 256).find? fun a' => cl.getD a' [] == cl.getD a []).getD a

def plan (A : FinDfa) (sink : Nat) : Plan :=
  let sts := (List.range A.numStates).filter (· != sink)
  let rl := repTable A sts
  let reps := (List.range 256).filter fun a => rl.getD a a == a
  let members := reps.map fun r => (r, (List.range 256).filter fun a => rl.getD a a == r)
  let tbl := sts.map fun t =>
    (t, sts.filterMap fun q =>
      match reps.filter (fun r => A.step q r == t) with
      | [] => none
      | rs => some (q, rs))
  { sts, reps, members, tbl }

/-! ## The circuit -/

/-- The form of a tracked state (the constant `0` for a state not in the list). -/
def look (st : List (Nat × Lin)) (q : Nat) : Lin :=
  ((st.find? fun e => e.1 == q).map Prod.snd).getD (Lin.const false)

/-- One class row per representative: the XOR of its members' minterms, as a linear row. -/
def classRows (m : List Lin) : List (Nat × List Nat) → B (List (Nat × Lin))
  | [] => pure []
  | (r, as) :: rest => do
    let c ← emit (Lin.const true) (xorL (as.map fun a => m.getD a (Lin.const false))) (Lin.const false)
    let cs ← classRows m rest
    pure ((r, c) :: cs)

/-- The pair rows of one target: `state q · (XOR of the classes)` for each source `q`. -/
def pairRows (st cls : List (Nat × Lin)) : List (Nat × List Nat) → B (List Lin)
  | [] => pure []
  | (q, rs) :: rest => do
    let p ← emit (look st q) (xorL (rs.map (look cls))) (Lin.const false)
    let ps ← pairRows st cls rest
    pure (p :: ps)

/-- The next state: for each tracked target, the XOR of its pair rows. -/
def nextRows (st cls : List (Nat × Lin)) : List (Nat × List (Nat × List Nat)) → B (List (Nat × Lin))
  | [] => pure []
  | (t, srcs) :: rest => do
    let ps ← pairRows st cls srcs
    let ns ← nextRows st cls rest
    pure ((t, xorL ps) :: ns)

/-- One byte: decode it, form the classes, step the state. -/
def stepB (P : Plan) (st : List (Nat × Lin)) (bs : List Lin) : B (List (Nat × Lin)) := do
  let m ← oneHot bs
  let cls ← classRows m P.members
  nextRows st cls P.tbl

def runB (P : Plan) : List (Nat × Lin) → List (List Lin) → B (List (Nat × Lin))
  | st, [] => pure st
  | st, bs :: rest => do
    let st' ← stepB P st bs
    runB P st' rest

/-- The initial one-hot state. -/
def initState (A : FinDfa) (P : Plan) : List (Nat × Lin) :=
  P.sts.map fun q => (q, Lin.const (q == A.init))

/-- The one-hot state starting from an arbitrary state `q0` (for prefix-folded suffix circuits). -/
def initStateFrom (P : Plan) (q0 : Nat) : List (Nat × Lin) :=
  P.sts.map fun q => (q, Lin.const (q == q0))

/-- The output: the XOR of the tracked states from which `pad` zeros reach acceptance. -/
def accForm (A : FinDfa) (P : Plan) (pad : Nat) (st : List (Nat × Lin)) : Lin :=
  xorL (P.sts.filterMap fun q =>
    if A.acc (finDfaRunFrom A q (List.replicate pad 0)) then some (look st q) else none)

/-- The circuit of `A` on `n` input bytes followed by `pad` zeros. -/
def dfaCircuit (A : FinDfa) (sink n pad : Nat) : Circuit :=
  let P := plan A sink
  circuit (8 * n) (runB P (initState A P) (byteForms n)) fun st => [accForm A P pad st]

/-- The circuit of `A` starting from state `q0`, on `n` input bytes followed by `pad` zeros. -/
def dfaCircuitFrom (A : FinDfa) (sink q0 n pad : Nat) : Circuit :=
  let P := plan A sink
  circuit (8 * n) (runB P (initStateFrom P q0) (byteForms n)) fun st => [accForm A P pad st]

end PanZk.Passkey.DfaXorAnd
