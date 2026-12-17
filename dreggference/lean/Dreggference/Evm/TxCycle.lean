-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.StateHolds
import Dreggference.Evm.TxEnvelope
import PanZk.Zkvm.CycleSound

/-!
# Transactions of a block as one receipt of the recursive cycle

A transaction circuit of this lane proves one transaction between two state roots. Registered as
a step program of the recursive cycle (`PanZk.Zkvm.CycleSound`), its state is the Ethereum state
root (four words, `root`) and each step publishes the words naming its transaction. This module
states, for any such step relation, what a receipt the cycle's receiver decides means for Jaune.

* `Meaning N gas R`: the step relation `R` is a transaction of Jaune. For every state root `s`
  and `t` and published words `x` with `R s x t`, every block, every body prefix `p` whose state
  a trie with root `s` holds (`StateHolds.Holds`), and every transaction `tx` the words name
  (`N x block tx snd`) whose signature recovers to the named sender and whose gas limit fits the
  block's remaining gas: Jaune's `Body.step` on that transaction succeeds, adds `gas x` to the
  block's execution gas and to the cumulative gas of the receipts, and every trie holding the
  state after has root `t`; or Keccak-256 has a collision.
* `run_chain`: a chain of such steps (`Executed`, as the cycle extracts it) is Jaune's fold of
  the transactions the words name: `List.foldlM (Body.step block)` over their operations, as
  `Body.runStreaming` folds a block's operations, succeeds from every prefix whose state is held
  at the first root, and every trie holding its final state has the last root.
* `Listed cs ports`: the step relation of a registration whose Step programs are the circuits
  `cs`: a step is an application of one of them. `meaning_listed`: when every listed circuit's
  relation has the meaning, so has the list's. A one-element list is the registered relation
  (`listed_one`).
* `receipt`: a receipt the receiver decides (`CycleSound.Decision`), outside the failure event and
  under the cycle's one named premise `Residual`, is a history of `value count` transactions from
  a first state root the registration admits to the receipt's state root, with the published
  words under the receipt's rolling digest, whose Jaune fold succeeds from every state held at
  the first root and ends at a state held only at the receipt's root. `receipt_words`: the same
  for the words a receiver retains, or a clash of the rolling digest.

The words name the transaction; they do not contain it. A signature, a chain id and the bytes of
the transaction are the block statement's (its transaction trie and the signature circuit); the
theorems take every transaction the words name.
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

/-- What a step's published words say of a transaction: `N x block tx snd` when the words `x`
name the transaction `tx` in `block`, sent by `snd`. -/
abbrev Names := List Word → BlockContext → Jaune.Transaction → Address → Prop

/-- **A step relation that is a transaction of Jaune.** Whenever `R s x t`: for every block, every
body prefix `p` whose state a trie with root `s` holds, every transaction `tx` at any index that
the words `x` name with sender `snd`, whose signature recovers to `snd` and whose gas limit is
within the block's gas left after `p`, Jaune's `Body.step` on the transaction succeeds, adds
`gas x` to the block's execution gas and to the receipts' cumulative gas, and a trie with root
`t` holds the state after (the only trie holding it: `roots_of_held`); or Keccak-256 has a
collision. -/
def Meaning (N : Names) (gas : List Word → Nat) (R : List Word → List Word → List Word → Prop) : Prop :=
  ∀ s x t, R s x t → ∀ (block : BlockContext) (p : Body.Prefix) (tx : Jaune.Transaction) (index : Nat)
    (snd : Address), N x block tx snd → recoverSender block.chainId tx = .ok snd →
    tx.gasLimit ≤ block.gasLimit - p.executionGasUsed →
    ∀ T, Holds T p.state → rootOf T = root s →
    Collision ∨ ∃ q, Body.step block p (.transaction tx index) = .ok q ∧
      q.executionGasUsed = p.executionGasUsed + gas x ∧
      q.cumulativeGasUsed = p.cumulativeGasUsed + gas x ∧
      ∃ U, Holds U q.state ∧ rootOf U = root t

theorem Meaning.mono {N : Names} {gas : List Word → Nat} {R Q : List Word → List Word → List Word → Prop}
    (h : Meaning N gas R) (sub : ∀ s x t, Q s x t → R s x t) : Meaning N gas Q :=
  fun s x t q => h s x t (sub s x t q)

/-- Jaune's step on a transaction is its `Transaction.run` followed by the prefix of the state
and block output it returns. -/
theorem step_transaction {block : BlockContext} {p : Body.Prefix} {tx : Jaune.Transaction}
    {index : Nat} {r : Transaction.Result} {out : BlockOutput}
    (h : Transaction.run block p.state p.toBlockOutput tx index = .ok (r, out)) :
    Body.step block p (.transaction tx index) = .ok (Body.Prefix.ofBlockOutput r.state out) := by
  simp only [Body.step, Body.stepWith, h, bind, Except.bind, pure, Except.pure]

/-! ## A chain of steps is Jaune's fold -/

/-- One transaction of the fold: the transaction, its index in the block and its sender. -/
structure Call where
  tx : Jaune.Transaction
  index : Nat
  sender : Address

/-- The body operation that runs the call. -/
def Call.op (c : Call) : BodyOperation := .transaction c.tx c.index

/-- The calls are named, in order, by the published words of the entries: each by its entry's
words, its signature recovering to the named sender, its gas limit within the block's gas left
when the steps before it have used the gas their words state, starting from `g` used. -/
def Named (N : Names) (gas : List Word → Nat) (block : BlockContext) : Nat → List Entry → List Call → Prop
  | _, [], [] => True
  | g, e :: es, c :: cs => N e.pub block c.tx c.sender ∧
      recoverSender block.chainId c.tx = .ok c.sender ∧
      c.tx.gasLimit ≤ block.gasLimit - g ∧ Named N gas block (g + gas e.pub) es cs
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

/-- **A chain of transaction steps is Jaune's fold of the named transactions.** For a step
relation with `Meaning N gas`, a chain from root `s` to root `t` whose entries name the calls:
for every block and every prefix whose state a trie with root `s` holds, folding Jaune's
`Body.step` over the calls' operations succeeds, adds the stated gas to both counters, and a trie
with root `t` holds the final state; or Keccak-256 has a collision.

Who discharges the hypotheses: `hR` is the circuit family's theorem (`TxPlainCycle.plain_meaning`
for plain transfers); the chain is the cycle's extraction (`chain_of_executed` of `reaches_chain`);
`hn` is the block statement: its transaction list decoded against the words, the signatures, and
the header's gas limit; `hT`, `hroot` are the chain's state at the first root. -/
theorem run_chain {N : Names} {gas : List Word → Nat} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas R) (block : BlockContext) :
    ∀ {s t : List Word} {es : List Entry}, Chain R s es t →
    ∀ (p : Body.Prefix) (calls : List Call), Named N gas block p.executionGasUsed es calls →
    ∀ T, Holds T p.state → rootOf T = root s →
    Collision ∨ ∃ q, (calls.map Call.op).foldlM (Body.step block) p = .ok q ∧
      q.executionGasUsed = p.executionGasUsed + gasOf gas es ∧
      q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf gas es ∧
      ∃ U, Holds U q.state ∧ rootOf U = root t
  | _, _, [], .nil, p, calls, hn, T, hT, hroot => by
    cases calls with
    | nil => exact .inr ⟨p, rfl, by simp [gasOf], by simp [gasOf], T, hT, hroot⟩
    | cons => exact hn.elim
  | _, _, e :: es, .cons r c, p, calls, hn, T, hT, hroot => by
    cases calls with
    | nil => exact hn.elim
    | cons call cs =>
      obtain ⟨hN, hrec, hfit, hrest⟩ := hn
      rcases hR _ _ _ r block p call.tx call.index call.sender hN hrec hfit T hT hroot with
        hcol | ⟨q, hq, hg, hcg, U, hU, hUr⟩
      · exact .inl hcol
      rw [← hg] at hrest
      rcases run_chain hR block c q cs hrest U hU hUr with hcol | ⟨q', hq', hg', hcg', V, hV, hVr⟩
      · exact .inl hcol
      refine .inr ⟨q', ?_, ?_, ?_, V, hV, hVr⟩
      · simp only [List.map_cons, List.foldlM_cons, Call.op] at hq' ⊢
        rw [show Body.step block p (BodyOperation.transaction call.tx call.index) = .ok q from hq]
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
theorem meaning_listed {N : Names} {gas : List Word → Nat} {cs : List WordCircuit} {ports : Ports}
    (h : ∀ c ∈ cs, Meaning N gas (Relation c ports)) : Meaning N gas (Listed cs ports) := by
  intro s x t ⟨c, hc, hr⟩
  exact h c hc s x t hr

#assert_std_axioms listed_one meaning_listed

/-! ## What a decided receipt means -/

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {play : Play ι} {e : Experiment A ι} {a : A} {f : PanZk.Zkvm.CycleSound.Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **A decided receipt of transaction steps is Jaune's run of the transactions it binds.** For a
registration without a Join key whose step relation `R` has `Meaning N gas`: a receipt the
receiver decides, outside the failure event, has a first state `s` the registration admits and
`value count` entries (published words and state root after each step, in run order the reverse
of `es`) whose rolling digest from the leaf digest of `s` is the receipt's digest; and for every
block, every body prefix whose state a trie with root `s` holds, and every list of transactions
those words name in order, Jaune's fold of `Body.step` over them succeeds, adds the gas the words
state to both counters, and the final state is held by a trie with the receipt's state root and
by no trie with another root; or Keccak-256 has a collision.

Who discharges the hypotheses: `hR` is the circuit family's theorem (for plain transfers
`TxPlainCycle.plain_listed`); `res` is `CycleSound.Residual`, the cycle's one undischarged
premise (as in `Weth9Cycle.transfers` and `CyclePayment.payments`); `ok` is the receiver's
decision; `clean` excludes the failure event `adaptive` counts; the naming of the transactions and
the state at the first root are the block statement's and the chain's (`run_chain`). -/
theorem receipt {N : Names} {gas : List Word → Nat} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A R (fun _ _ _ _ => False) L H G k play κ count coins) :
    ∃ s es, e.start a s ∧ es.length = value count ∧ rolling H (L s) es = f.digest ∧
      ∀ (block : BlockContext) (p : Body.Prefix) (calls : List Call),
        Named N gas block p.executionGasUsed es.reverse calls →
        ∀ T, Holds T p.state → rootOf T = root s →
        Collision ∨ ∃ q, (calls.map Call.op).foldlM (Body.step block) p = .ok q ∧
          q.executionGasUsed = p.executionGasUsed + gasOf gas es ∧
          q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf gas es ∧
          (∃ U, Holds U q.state ∧ rootOf U = root f.state) ∧
          ∀ U, Holds U q.state → rootOf U = root f.state := by
  obtain ⟨s, es, st, len, exec, roll⟩ := reaches_chain res ok clean
  refine ⟨s, es, st, len, roll, fun block p calls hn T hT hroot => ?_⟩
  have hsum : gasOf gas es.reverse = gasOf gas es := by simp [gasOf, List.map_reverse, List.sum_reverse]
  rcases run_chain hR block (chain_of_executed exec) p calls hn T hT hroot with hcol | ⟨q, hq, hg, hcg, held⟩
  · exact .inl hcol
  exact .inr ⟨q, hq, hsum ▸ hg, hsum ▸ hcg, held, roots_of_held held⟩

/-- **The receipt for the words a receiver holds.** A receiver that retains the first root `s0`
and the entries `want` (in the cycle's order, latest first) whose rolling digest is the
receipt's: either the registration admits `s0` and for every block, prefix held at `s0` and
transactions the retained words name, Jaune's fold succeeds and ends at a state held at the
receipt's root (or Keccak-256 has a collision); or the extracted history differs from the
retained one and the rolling digest has a clash at one index, or two starts with one leaf
digest (`CycleSound.checked_request`); or the failure event.

Who discharges the hypotheses: as for `receipt`; `len` and `pinned` are the receiver's own
recomputation of the digest from the words it holds. -/
theorem receipt_words {N : Names} {gas : List Word → Nat} {R : List Word → List Word → List Word → Prop}
    (hR : Meaning N gas R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (s0 : List Word) (want : List Entry) (len : want.length = value count)
    (pinned : rolling H (L s0) want = f.digest) :
    (e.start a s0 ∧ ∀ (block : BlockContext) (p : Body.Prefix) (calls : List Call),
        Named N gas block p.executionGasUsed want.reverse calls →
        ∀ T, Holds T p.state → rootOf T = root s0 →
        Collision ∨ ∃ q, (calls.map Call.op).foldlM (Body.step block) p = .ok q ∧
          q.executionGasUsed = p.executionGasUsed + gasOf gas want ∧
          q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf gas want ∧
          ∀ U, Holds U q.state → rootOf U = root f.state) ∨
    (∃ s es, e.start a s ∧ Executed R s es f.state ∧
      (Clash H (L s) (L s0) es want ∨ (s ≠ s0 ∧ L s = L s0))) ∨
    Failure A R (fun _ _ _ _ => False) L H G k play κ count coins := by
  rcases checked_request res ok s0 want len pinned with ⟨st, exec⟩ | clash | fail
  · refine .inl ⟨st, fun block p calls hn T hT hroot => ?_⟩
    have hsum : gasOf gas want.reverse = gasOf gas want := by
      simp [gasOf, List.map_reverse, List.sum_reverse]
    rcases run_chain hR block (chain_of_executed exec) p calls hn T hT hroot with hcol | ⟨q, hq, hg, hcg, held⟩
    · exact .inl hcol
    exact .inr ⟨q, hq, hsum ▸ hg, hsum ▸ hcg, roots_of_held held⟩
  · exact .inr (.inl clash)
  · exact .inr (.inr fail)

#assert_std_axioms receipt receipt_words

end Dreggference.Evm.TxCycle
