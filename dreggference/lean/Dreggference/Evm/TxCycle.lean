-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dreggference.Evm.StateHolds
import Dreggference.Evm.TxEnvelope
import PanZk.Zkvm.CycleSound

/-!
# Operations of a block as one receipt of the recursive cycle

A transaction circuit of this lane proves one transaction between two state roots. Registered as
a step program of the recursive cycle (`PanZk.Zkvm.CycleSound`), its state is the Ethereum state
root (four words, `root`) and each step publishes words naming what it ran. This module states,
for any such step relation, what a receipt the cycle's receiver decides means for Jaune. A step
names a body operation (`BodyOperation`: a transaction, a system call, the withdrawals, a request
call), the unit Jaune's `Body.step` runs and `Body.runStreaming` folds over a block.

* `Meaning N gas S R`: the step relation `R` is an operation of Jaune. For every state root `s`
  and `t` and published words `x` with `R s x t`, every block, every body prefix `p` whose state
  a trie `T` with root `s` holds (`StateHolds.Holds`), and every operation the words name given the
  gas the block has used (`N x block g op`, which for a transaction includes its signature and
  its gas limit against the block's): Jaune's `Body.step` on it succeeds, adds `gas x` to the
  block's execution gas and to the cumulative gas of the receipts, and a trie with root `t`
  holds the state after; or two of the byte strings the step's statement hashes have one
  Keccak-256 digest (`StepClash`: a list `S` admits for the step, `p` and `T`). `TxNames` is the naming of a
  transaction step: the transaction the words name, its signature recovering to the named
  sender, its gas limit within the block's gas left.
* `run_chain`: a chain of such steps (`Executed`, as the cycle extracts it) is Jaune's fold of the
  operations the words name, `List.foldlM (Body.step block)`, from every prefix whose state is
  held at the first root, to a state held at the last root; or a clash at one step, on the prefix
  the fold reached before it and the trie holding that prefix's state (`ChainClash`).
* `Listed cs ports`: the step relation of a registration whose Step programs are the circuits
  `cs`: a step is an application of one of them. `meaning_listed`: when every listed circuit's
  relation has the meaning, so has the list's. A one-element list is the registered relation
  (`listed_one`).
* `receipt`: a receipt the receiver decides (`CycleSound.Decision`), outside the failure event and
  under the cycle's one named premise `Residual`, is a history of `value count` steps from a
  first state root the registration admits to the receipt's state root, with the published
  words under the receipt's rolling digest, whose Jaune fold succeeds from every state held at
  the first root and ends at a state held only at the receipt's root, or has a clash at one step
  (`ChainClash`). `receipt_words`: the same
  for the words a receiver retains, or a clash of the rolling digest.

The words name an operation; they do not contain it. A signature, a chain id and the bytes of a
transaction are the block statement's (its transaction trie and the signature circuit); the
theorems take every operation the words name.
-/

namespace Dreggference.Evm.TxCycle
open Jaune
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit Dreggference.Evm.StateHolds
open Dsig.Compiler.SlabCircuit
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleCounter (Word value)
open PanZk.Zkvm.CycleSound
set_option autoImplicit false

/-! ## Slab circuits as step programs -/

/-- A slab multiplication row as a word-circuit multiplication row (the same linear forms). -/
def slabMulToWord (r : SlabMul64Row) : IntMul64Row :=
  ⟨slabLinToWord r.lhs, slabLinToWord r.rhs, slabLinToWord r.lo, slabLinToWord r.hi⟩

theorem slabMulToWord_sat_iff (r : SlabMul64Row) (w : Nat → BitVec 64) :
    (slabMulToWord r).Sat w ↔ r.Sat w := by
  simp only [IntMul64Row.Sat, SlabMul64Row.Sat, slabMulToWord, slabLinToWord_eval]

/-- A slab circuit's rows as the word circuit a cycle registers (`WPRG`, the same wire tags),
with `inputWords` declared inputs and a four-word state out at word 4. -/
def stepCircuit (c : SlabCircuit) (inputWords : Nat) : WordCircuit :=
  { numWords := c.numWords, inputWords := inputWords, outputOffset := 4, outputWords := 4,
    andRows := c.andRows.map slabRowToWord, mulRows := c.mulRows.map slabMulToWord }

/-! ## What a transaction step means -/

/-- The state root a cycle state of four words holds: its 32 bytes, eight to a word, each word
little-endian (`TrieCircuit.pubBytes`). -/
def root (s : List Word) : Raw := pubBytes s 0

/-- What a step's published words say of a body operation: `N x block g op` when the words `x`
name the operation `op` of `block`, run after the block has used `g` execution gas. -/
abbrev Names := List Word → BlockContext → Nat → BodyOperation → Prop

/-- What a step's statement hashes: `S s x t block p op T Q` when `Q` lists the byte strings that
the statement of the step from root `s` to root `t` with published words `x` hashes, for the
operation `op` on the body prefix `p`, whose state the trie `T` holds. -/
abbrev Seen := List Word → List Word → List Word → BlockContext → Body.Prefix → BodyOperation → StateTrie.Node →
  List Raw → Prop

/-- Two of the byte strings a step's statement hashes (a list `S` admits) have one Keccak-256
digest. -/
abbrev StepClash (S : Seen) (s x t : List Word) (block : BlockContext) (p : Body.Prefix) (op : BodyOperation)
    (T : StateTrie.Node) : Prop :=
  ∃ Q, S s x t block p op T Q ∧ StateTrie.Clash Q

/-- **A step relation that is an operation of Jaune.** Whenever `R s x t`: for every block, every
body prefix `p` whose state a trie `T` with root `s` holds and every operation the words `x` name
after the gas `p` has used, Jaune's `Body.step` on it succeeds, adds `gas x` to the block's
execution gas and to the receipts' cumulative gas, and a trie with root `t` holds the state after
(the only trie holding it: `roots_of_held`); or two of the byte strings the step's statement hashes
collide (`StepClash S`). -/
def Meaning (N : Names) (gas : List Word → Nat) (S : Seen) (R : List Word → List Word → List Word → Prop) : Prop :=
  ∀ s x t, R s x t → ∀ (block : BlockContext) (p : Body.Prefix) (op : BodyOperation),
    N x block p.executionGasUsed op →
    ∀ T, Holds T p.state → rootOf T = root s →
    StepClash S s x t block p op T ∨ ∃ q, Body.step block p op = .ok q ∧
      q.executionGasUsed = p.executionGasUsed + gas x ∧
      q.cumulativeGasUsed = p.cumulativeGasUsed + gas x ∧
      ∃ U, Holds U q.state ∧ rootOf U = root t

/-- The naming of a transaction step, from what its words say of a transaction `Tx x block tx
snd` (sent by `snd`): the operation runs a transaction at some index that the words name, whose
signature recovers to `snd` and whose gas limit is within the block's gas left. -/
def TxNames (Tx : List Word → BlockContext → Jaune.Transaction → Address → Prop) : Names :=
  fun x block g op => ∃ tx index snd, op = .transaction tx index ∧ Tx x block tx snd ∧
    recoverSender block.chainId tx = .ok snd ∧ tx.gasLimit ≤ block.gasLimit - g

theorem Meaning.mono {N : Names} {gas : List Word → Nat} {S : Seen} {R Q : List Word → List Word → List Word → Prop}
    (h : Meaning N gas S R) (sub : ∀ s x t, Q s x t → R s x t) : Meaning N gas S Q :=
  fun s x t q => h s x t (sub s x t q)

/-- Jaune's step on a transaction is its `Transaction.run` followed by the prefix of the state
and block output it returns. -/
theorem step_transaction {block : BlockContext} {p : Body.Prefix} {tx : Jaune.Transaction}
    {index : Nat} {r : Transaction.Result} {out : BlockOutput}
    (h : Transaction.run block p.state p.toBlockOutput tx index = .ok (r, out)) :
    Body.step block p (.transaction tx index) = .ok (Body.Prefix.ofBlockOutput r.state out) := by
  simp only [Body.step, Body.stepWith, h, bind, Except.bind, pure, Except.pure]

/-! ## A chain of steps is Jaune's fold -/

/-- The operations are named, in order, by the published words of the entries, each after the
gas the steps before it state, starting from `g` used. -/
def Named (N : Names) (gas : List Word → Nat) (block : BlockContext) : Nat → List Entry → List BodyOperation → Prop
  | _, [], [] => True
  | g, e :: es, op :: ops => N e.pub block g op ∧ Named N gas block (g + gas e.pub) es ops
  | _, _, _ => False

/-- The gas the entries' words state. -/
def gasOf (gas : List Word → Nat) (es : List Entry) : Nat := (es.map fun e => gas e.pub).sum

/-- A chain in the order Jaune runs it: from `s`, each entry a step to its state. -/
inductive Chain (R : List Word → List Word → List Word → Prop) : List Word → List Entry → List Word → Prop
  | nil {s} : Chain R s [] s
  | cons {s e es t} : R s e.pub e.after → Chain R e.after es t → Chain R s (e :: es) t

theorem Chain.snoc {R : List Word → List Word → List Word → Prop} {s m x t : List Word} :
    ∀ {es : List Entry}, Chain R s es m → R m x t → Chain R s (es ++ [⟨x, t⟩]) t
  | [], .nil, h => .cons h .nil
  | _ :: _, .cons r c, h => .cons r (Chain.snoc c h)

/-- The cycle's extracted history (`Executed`, latest entry first) is a chain in run order. -/
theorem chain_of_executed {R : List Word → List Word → List Word → Prop} {s t : List Word} {es : List Entry}
    (h : Executed R s es t) : Chain R s es.reverse t := by
  induction h with
  | nil => exact .nil
  | push _ r ih => simpa using ih.snoc r

/-- **A clash at one step of a chain**, from the root `s`: at the body prefix Jaune's fold has
reached before that step, from the trie holding that prefix's state, two of the byte strings the
step's statement hashes have one Keccak-256 digest. -/
inductive ChainClash (S : Seen) (block : BlockContext) : List Word → List Entry → List BodyOperation →
    Body.Prefix → StateTrie.Node → Prop
  | here {s : List Word} {e : Entry} {es : List Entry} {op : BodyOperation} {ops : List BodyOperation}
      {p : Body.Prefix} {T : StateTrie.Node} :
      StepClash S s e.pub e.after block p op T → ChainClash S block s (e :: es) (op :: ops) p T
  | next {s : List Word} {e : Entry} {es : List Entry} {op : BodyOperation} {ops : List BodyOperation}
      {p q : Body.Prefix} {T U : StateTrie.Node} :
      Body.step block p op = .ok q → Holds U q.state → rootOf U = root e.after →
      ChainClash S block e.after es ops q U → ChainClash S block s (e :: es) (op :: ops) p T

/-- **A chain of steps is Jaune's fold of the named operations.** For a step relation with
`Meaning N gas S`, a chain from root `s` to root `t` whose entries name the operations `ops`: for
every block and every prefix whose state a trie `T` with root `s` holds, folding Jaune's `Body.step`
over `ops` succeeds, adds the stated gas to both counters, and a trie with root `t` holds the
final state; or a clash at one step (`ChainClash`).

Who discharges the hypotheses: `hR` is the circuit family's theorem (`TxPlainCycle.plain_meaning`
for plain transfers); the chain is the cycle's extraction (`chain_of_executed` of `reaches_chain`);
`hn` is the block statement: its operations decoded against the words (for transactions also
the signatures and the header's gas limit); `hT`, `hroot` are the chain's state at the first root. -/
theorem run_chain {N : Names} {gas : List Word → Nat} {S : Seen} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas S R) (block : BlockContext) :
    ∀ {s t : List Word} {es : List Entry}, Chain R s es t →
    ∀ (p : Body.Prefix) (ops : List BodyOperation), Named N gas block p.executionGasUsed es ops →
    ∀ T, Holds T p.state → rootOf T = root s →
    ChainClash S block s es ops p T ∨ ∃ q, ops.foldlM (Body.step block) p = .ok q ∧
      q.executionGasUsed = p.executionGasUsed + gasOf gas es ∧
      q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf gas es ∧
      ∃ U, Holds U q.state ∧ rootOf U = root t
  | _, _, [], .nil, p, ops, hn, T, hT, hroot => by
    cases ops with
    | nil => exact .inr ⟨p, rfl, by simp [gasOf], by simp [gasOf], T, hT, hroot⟩
    | cons => exact hn.elim
  | _, _, e :: es, .cons r c, p, ops, hn, T, hT, hroot => by
    cases ops with
    | nil => exact hn.elim
    | cons op cs =>
      obtain ⟨hN, hrest⟩ := hn
      rcases hR _ _ _ r block p op hN T hT hroot with
        hcol | ⟨q, hq, hg, hcg, U, hU, hUr⟩
      · exact .inl (.here hcol)
      rw [← hg] at hrest
      rcases run_chain hR block c q cs hrest U hU hUr with hcol | ⟨q', hq', hg', hcg', V, hV, hVr⟩
      · exact .inl (.next hq hU hUr hcol)
      refine .inr ⟨q', ?_, ?_, ?_, V, hV, hVr⟩
      · rw [List.foldlM_cons, hq]
        exact hq'
      · rw [hg', hg]; simp [gasOf]; omega
      · rw [hcg', hcg]; simp [gasOf]; omega

/-- A state held by a trie with root `t` is held only by tries with root `t`. -/
theorem roots_of_held {st : State} {r : Raw} (h : ∃ U, Holds U st ∧ rootOf U = r) :
    ∀ U, Holds U st → rootOf U = r := by
  obtain ⟨U, hU, hr⟩ := h
  intro V hV
  rw [← holds_unique hU hV, hr]

#assert_std_axioms step_transaction chain_of_executed run_chain roots_of_held

/-! ## The step relation of a list of programs -/

/-- The step relation of a registration whose Step programs are `cs`, all under `ports`: a step
is an application of one of them. -/
def Listed (cs : List WordCircuit) (ports : Ports) (s x t : List Word) : Prop :=
  ∃ c ∈ cs, Relation c ports s x t

theorem listed_one (c : WordCircuit) (ports : Ports) (s x t : List Word) :
    Listed [c] ports s x t ↔ Relation c ports s x t := by
  simp [Listed]

/-- **Every listed program a transaction of Jaune: so is the list.** -/
theorem meaning_listed {N : Names} {gas : List Word → Nat} {S : Seen} {cs : List WordCircuit} {ports : Ports}
    (h : ∀ c ∈ cs, Meaning N gas S (Relation c ports)) : Meaning N gas S (Listed cs ports) := by
  intro s x t ⟨c, hc, hr⟩
  exact h c hc s x t hr

#assert_std_axioms listed_one meaning_listed

/-! ## What a decided receipt means -/

/-- **Every history the step relation executed is Jaune's fold.** For each history `es` (latest
entry first) that `R` executed from a root `s` to the words `fin`, every block, every body prefix
whose state a trie with root `s` holds, and every list of operations the history's words name in
order: Jaune's fold of `Body.step` over them succeeds, adds the gas the words state to both
counters, and the final state is held by a trie with root `r` and by no trie with another; or a
clash at one step of that history (`ChainClash`). -/
def Folds (N : Names) (gas : List Word → Nat) (S : Seen) (R : List Word → List Word → List Word → Prop)
    (fin : List Word) (r : Raw) : Prop :=
  ∀ s es, Executed R s es fin →
    ∀ (block : BlockContext) (p : Body.Prefix) (ops : List BodyOperation),
      Named N gas block p.executionGasUsed es.reverse ops →
      ∀ T, Holds T p.state → rootOf T = root s →
      ChainClash S block s es.reverse ops p T ∨ ∃ q, ops.foldlM (Body.step block) p = .ok q ∧
        q.executionGasUsed = p.executionGasUsed + gasOf gas es ∧
        q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf gas es ∧
        (∃ U, Holds U q.state ∧ rootOf U = r) ∧ ∀ U, Holds U q.state → rootOf U = r

/-- A step relation with `Meaning N gas S` folds every history it executed, to the final words'
root (`run_chain` of `chain_of_executed`). -/
theorem folds {N : Names} {gas : List Word → Nat} {S : Seen} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas S R) (fin : List Word) : Folds N gas S R fin (root fin) := by
  intro s es exec block p ops hn T hT hroot
  have hsum : gasOf gas es.reverse = gasOf gas es := by simp [gasOf, List.map_reverse, List.sum_reverse]
  rcases run_chain hR block (chain_of_executed exec) p ops hn T hT hroot with hcol | ⟨q, hq, hg, hcg, held⟩
  · exact .inl hcol
  exact .inr ⟨q, hq, hsum ▸ hg, hsum ▸ hcg, held, roots_of_held held⟩

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {play : Play ι} {e : Experiment A ι} {a : A} {f : PanZk.Zkvm.CycleSound.Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **A decided receipt is Jaune's run of the operations it binds.** For a registration without a
Join key whose step relation `R` has `Meaning N gas`: a receipt the receiver decides, outside the
failure event, was executed from a first state `s` the registration admits, through `value count`
entries (published words and state root after each step, in run order the reverse of `es`) whose
rolling digest from the leaf digest of `s` is the receipt's digest; and every history `R` executed
to the receipt's state is Jaune's fold of the operations its words name, ending at a state held by a
trie with the receipt's state root (`Folds`), or has a clash at one step.

Who discharges the hypotheses: `hR` is the circuit family's theorem (for plain transfers
`TxPlainCycle.plain_listed`); `res` is `CycleSound.Residual`, the cycle's one undischarged
premise (as in `Weth9Cycle.transfers` and `CyclePayment.payments`); `ok` is the receiver's
decision; `clean` excludes the failure event `adaptive` counts. -/
theorem receipt {N : Names} {gas : List Word → Nat} {S : Seen} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas S R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e R (fun _ _ _ _ => False) L H G k play κ count coins) :
    (∃ s es, e.start a s ∧ es.length = value count ∧ Executed R s es f.state ∧
      rolling H (L s) es = f.digest) ∧ Folds N gas S R f.state (root f.state) :=
  ⟨reaches_chain res ok clean, folds hR f.state⟩

/-- **The receipt for the words a receiver holds.** A receiver that retains the first root `s0`
and the entries `want` (in the cycle's order, latest first) whose rolling digest is the
receipt's: outside the failure event, a history with the receipt's digest was executed, and every
history with its length and digest is the retained one, or has a clash with it at one index, or
starts at another root with one leaf digest (`CycleSound.checked_request`); and every history
executed to the receipt's state is Jaune's fold of the operations its words name (`Folds`). So when
the executed history is the retained one, the receiver's words are Jaune's run; and when it is not,
the receiver holds a located clash with it.

Who discharges the hypotheses: as for `receipt`; `len` and `pinned` are the receiver's own
recomputation of the digest from the words it holds. -/
theorem receipt_words {N : Names} {gas : List Word → Nat} {S : Seen} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas S R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (s0 : List Word) (want : List Entry) (len : want.length = value count)
    (pinned : rolling H (L s0) want = f.digest) :
    (((∃ s es, e.start a s ∧ es.length = want.length ∧ Executed R s es f.state ∧
        rolling H (L s) es = f.digest) ∧
      ∀ s es, es.length = want.length → rolling H (L s) es = f.digest →
        (s = s0 ∧ es = want) ∨ Clash H (L s) (L s0) es want ∨ (s ≠ s0 ∧ L s = L s0)) ∨
      Failure e R (fun _ _ _ _ => False) L H G k play κ count coins) ∧
    Folds N gas S R f.state (root f.state) :=
  ⟨checked_request res ok s0 want len pinned, folds hR f.state⟩

#assert_std_axioms folds receipt receipt_words

/-! ## Steps under their own registrations, joined at their roots

Until one registration holds a Step key per circuit, each step can be its own one-step receipt
under the registration of its own program, started at the root the step before ended in. A
receiver that decides each and compares each receipt's first root with the previous receipt's
state root holds a chain of `Meant` steps: `run_chain` applies to it as to one receipt's
history, with no rolling digest over the whole run (each receipt binds its own words). -/

/-- A step of some relation that is an operation of Jaune. -/
def Meant (N : Names) (gas : List Word → Nat) (S : Seen) (s x t : List Word) : Prop :=
  ∃ R : List Word → List Word → List Word → Prop, Meaning N gas S R ∧ R s x t

theorem meant_meaning (N : Names) (gas : List Word → Nat) (S : Seen) : Meaning N gas S (Meant N gas S) :=
  fun s x t ⟨_, hR, r⟩ => hR s x t r

/-- Changing the published words while keeping the receipt digest forces a clash at that
step, even if the retained first state is also different. -/
#tooth tooth_one_changed_publication :
    ∀ (L : Leaf) (H : Compress) (s s₀ x x₀ t : List Word), x ≠ x₀ →
      H (L s) x t = H (L s₀) x₀ t → Clash H (L s) (L s₀) [⟨x, t⟩] [⟨x₀, t⟩] := by
  intro L H s s₀ x x₀ t ne eq
  rcases unroll H (L s) (L s₀) [⟨x, t⟩] [⟨x₀, t⟩] rfl eq with ⟨_, same⟩ | clash
  · exact absurd (congrArg Entry.pub (List.cons.inj same).1) ne
  · exact clash

/-- **A decided one-step receipt is a step of its own registered relation.** The receipt
supplies an admitted initial state and a registered step. Independently, every two openings of
this receipt's digest at its final state agree, exhibit a clash at this step, or have distinct
initial states with one leaf digest and identical published words. The receiver can compare any
registered decoding with its retained state and publication by recomputing both digests. -/
theorem receipt_one {N : Names} {gas : List Word → Nat} {S : Seen} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas S R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e R (fun _ _ _ _ => False) L H G k play κ count coins)
    (one : value count = 1) :
    (∃ s x, e.start a s ∧ R s x f.state ∧ Meant N gas S s x f.state ∧
      H (L s) x f.state = f.digest) ∧
    ∀ s x s₀ x₀, H (L s) x f.state = f.digest → H (L s₀) x₀ f.state = f.digest →
      (s = s₀ ∧ x = x₀) ∨ Clash H (L s) (L s₀) [⟨x, f.state⟩] [⟨x₀, f.state⟩] ∨
        (s ≠ s₀ ∧ L s = L s₀ ∧ x = x₀) := by
  constructor
  · obtain ⟨s, es, st, len, exec, roll⟩ := reaches_chain res ok clean
    rw [one] at len
    match es, exec, len, roll with
    | [⟨x, t⟩], .push .nil r, _, roll => exact ⟨s, x, st, r, ⟨R, hR, r⟩, roll⟩
  · intro s x s₀ x₀ decoded pin
    rcases unroll H (L s) (L s₀) [⟨x, f.state⟩] [⟨x₀, f.state⟩] rfl (decoded.trans pin.symm) with
      ⟨same, entries⟩ | clash
    · have words := congrArg Entry.pub (List.cons.inj entries).1
      by_cases eq : s = s₀
      · exact .inl ⟨eq, words⟩
      · exact .inr (.inr ⟨eq, same, words⟩)
    · exact .inr (.inl clash)

#assert_std_axioms meant_meaning receipt_one tooth_one_changed_publication

#assert_std_axioms slabMulToWord_sat_iff Meaning.mono Chain.snoc

end Dreggference.Evm.TxCycle
