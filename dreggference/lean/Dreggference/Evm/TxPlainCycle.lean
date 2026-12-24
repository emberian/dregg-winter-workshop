-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxCycle
import Dreggference.Evm.TxPlainCircuit

/-!
# Plain value transfers as steps of the recursive cycle

`plainStep S n` is `TxPlainCircuit.plainTxCircuit S` registered as a step program
(`TxCycle.stepCircuit`): the state is the Ethereum state root, a step starts at the root before
(words 0-3), ends at the root after (words 4-7) and publishes the other forty public words
(`plainPorts`): sender, recipient, coinbase, value, fee cap, priority fee, base fee, nonce, gas
limit and gas used, each four little-endian limbs. Each shape `S` (the three accounts' paths and
the byte lengths of their fields) is its own program.

* `relation_plain`: the registered relation is the circuit's satisfaction with public words
  `s ++ t ++ x`.
* `PlainNames x block tx snd`: the words `x` name an EIP-1559 or legacy transfer `tx` with no
  call data in `block`, sent by `snd`. `plainNamesB` decides it (`plainNamesB_sound`), so a
  program evaluates the hypothesis on recorded transactions (`emit-evm-plain`).
* `plain_meaning`: every shape's step relation has `TxCycle.Meaning (TxNames PlainNames)
  plainGas`, through `plain_root` and `plain_root_legacy`. `plain_listed`: so has the step relation of any list of
  shapes.
* `plain_transfers`: a decided receipt of a registration whose Step programs are plain-transfer
  shapes is Jaune's run of the transfers it binds (`TxCycle.receipt` at `plain_listed`).
-/

namespace Dreggference.Evm.TxPlainCycle
open Jaune
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit Dreggference.Evm.StateHolds
open Dreggference.Evm.TxPlainCircuit Dreggference.Evm.TxCycle
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleCounter (Word value)
open PanZk.Zkvm.CycleSound
set_option autoImplicit false

/-- The ports of a plain-transfer step: state root before, state root after, the forty other
public words. This is `work::Ports` as `tests/evm_plain_cycle.rs` registers it. -/
def plainPorts : Ports := ⟨[0, 1, 2, 3], [4, 5, 6, 7], (List.range 40).map (8 + ·), []⟩

/-- A plain-transfer shape as a step program with `inputWords` declared inputs. -/
def plainStep (S : PlainShape) (inputWords : Nat) : WordCircuit :=
  stepCircuit (plainTxCircuit S) inputWords

/-- **The registered relation is the circuit's satisfaction.** Who discharges `hS`: `decide`
on the shape. -/
theorem relation_plain (S : PlainShape) (hS : S.ok = true) (inputWords : Nat) {s x t : List Word}
    (h : Relation (plainStep S inputWords) plainPorts s x t) :
    s.length = 4 ∧ t.length = 4 ∧ ∃ w, (plainTxCircuit S).Sat (s ++ t ++ x) w := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := h
  refine ⟨by simp [plainPorts], by simp [plainPorts], w, ?_⟩
  have hrows : ∀ r ∈ (plainTxCircuit S).andRows, r.Sat w := fun r hr =>
    (slabRowToWord_sat_iff r w).1 (sat.1 _ (List.mem_map_of_mem hr))
  have hmuls : ∀ r ∈ (plainTxCircuit S).mulRows, r.Sat w := fun r hr =>
    (slabMulToWord_sat_iff r w).1 (sat.2 _ (List.mem_map_of_mem hr))
  have hpub := (plainM_sound w S hS).pub_map SlabSt.empty
  rw [show (SlabSt.empty.pubIoRev.reverse).map w = [] from rfl, List.nil_append] at hpub
  have hpv : ((plainM S).run SlabSt.empty).1 = ((allocPubVec 48).run SlabSt.empty).1 := by
    simp only [plainM, SlabM.run_bind, SlabM.run_pure]
  have hio : (plainTxCircuit S).pubIoWords.map w =
      plainPorts.stateIn.map w ++ plainPorts.stateOut.map w ++ plainPorts.pub.map w := by
    show (((plainM S).run SlabSt.empty).2.pubIoRev.reverse).map w = _
    rw [hpub, hpv]
    rfl
  rw [← hio]
  exact (sat_iff_pubIo _ _ w).2 ⟨rfl, fun r hr => hrows r hr, hmuls,
    fun rd (hr : rd ∈ ([] : List ShoutReadRow)) => absurd hr List.not_mem_nil⟩

#assert_std_axioms relation_plain

/-! ## What the words name -/

/-- **The published words name a plain transfer.** Indices are of the published words `x` (the
circuit's public words 8-47: value `i` here is value `i + 2` of `TxPlainCircuit`'s table): the
sender (0), the recipient (1), the coinbase (2), the value (3), the fee cap (4), the priority fee
(5), the base fee (6), the nonce (7), the gas limit (8). The transaction has no call data and is
an EIP-1559 transaction of the block's chain with no access list, or a legacy transaction at
gas price `x 4 = x 5` whose `v` names the block's chain; the block is on a fork without state
gas. -/
structure PlainNames (x : List Word) (block : BlockContext) (tx : Jaune.Transaction) (snd : Address) :
    Prop where
  fork : block.fork ≠ .amsterdam
  data : tx.data = []
  kind : (∃ t : Address, tx.type = .eip1559 block.chainId (Sym.pubNat x 5) (Sym.pubNat x 4) (some t) [] ∧
      Sym.pubNat x 1 = t.toNat) ∨
    (∃ t : Address, tx.type = .legacy (Sym.pubNat x 4) (some t) ∧ Sym.pubNat x 5 = Sym.pubNat x 4 ∧
      checkTransactionChainId block tx = .ok () ∧ Sym.pubNat x 1 = t.toNat)
  sender : Sym.pubNat x 0 = snd.toNat
  coinbase : Sym.pubNat x 2 = block.coinbase.toNat
  value : Sym.pubNat x 3 = tx.value
  baseFee : Sym.pubNat x 6 = block.baseFeePerGas
  nonce : Sym.pubNat x 7 = tx.nonce.toNat
  gasLimit : Sym.pubNat x 8 = tx.gasLimit

/-- The gas a plain-transfer step states it uses (value 9 of its words, 21,000). -/
def plainGas (x : List Word) : Nat := Sym.pubNat x 9

/-- `PlainNames`, decided. -/
def plainNamesB (x : List Word) (block : BlockContext) (tx : Jaune.Transaction) (snd : Address) : Bool :=
  decide (block.fork ≠ .amsterdam) && decide (tx.data = []) &&
  (match tx.type with
    | .eip1559 cid prio maxFee (some t) al =>
      decide (cid = block.chainId) && decide (prio = Sym.pubNat x 5) && decide (maxFee = Sym.pubNat x 4) &&
        decide (al = []) && decide (Sym.pubNat x 1 = t.toNat)
    | .legacy gp (some t) =>
      decide (gp = Sym.pubNat x 4) && decide (Sym.pubNat x 5 = Sym.pubNat x 4) &&
        (match checkTransactionChainId block tx with | .ok () => true | .error _ => false) &&
        decide (Sym.pubNat x 1 = t.toNat)
    | _ => false) &&
  decide (Sym.pubNat x 0 = snd.toNat) && decide (Sym.pubNat x 2 = block.coinbase.toNat) &&
  decide (Sym.pubNat x 3 = tx.value) && decide (Sym.pubNat x 6 = block.baseFeePerGas) &&
  decide (Sym.pubNat x 7 = tx.nonce.toNat) && decide (Sym.pubNat x 8 = tx.gasLimit)

theorem plainNamesB_sound {x : List Word} {block : BlockContext} {tx : Jaune.Transaction} {snd : Address}
    (h : plainNamesB x block tx snd = true) : PlainNames x block tx snd := by
  simp only [plainNamesB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hf, hd⟩, hk⟩, hs⟩, hc⟩, hv⟩, hb⟩, hn⟩, hg⟩ := h
  refine ⟨hf, hd, ?_, hs, hc, hv, hb, hn, hg⟩
  revert hk
  cases hty : tx.type with
  | eip1559 cid prio maxFee to al =>
    cases to with
    | none => simp
    | some t =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ht⟩
      exact .inl ⟨t, rfl, ht⟩
  | legacy gp to =>
    cases to with
    | none => simp
    | some t =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨⟨⟨rfl, hp⟩, hcid⟩, ht⟩
      refine .inr ⟨t, rfl, hp, ?_, ht⟩
      revert hcid
      cases checkTransactionChainId block tx <;> simp
  | _ => simp

#assert_std_axioms plainNamesB_sound

/-! ## Words of the step and words of the circuit -/

theorem pubNat_words {s t x : List Word} (hs : s.length = 4) (ht : t.length = 4) (i : Nat) :
    Sym.pubNat (s ++ t ++ x) (i + 2) = Sym.pubNat x i := by
  unfold Sym.pubNat
  rw [show 4 * (i + 2) = (s ++ t).length + 4 * i by simp [hs, ht]; omega, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem pubBytes_before {s t x : List Word} (hs : s.length = 4) :
    pubBytes (s ++ t ++ x) 0 = root s := by
  simp only [root, pubBytes, Nat.mul_zero, List.drop_zero, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem pubBytes_after {s t x : List Word} (hs : s.length = 4) (ht : t.length = 4) :
    pubBytes (s ++ t ++ x) 1 = root t := by
  simp only [root, pubBytes, Nat.mul_one, Nat.mul_zero, List.drop_zero, List.append_assoc]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-! ## Every shape is a transaction of Jaune -/

/-- What a plain-transfer step's statement hashes (`TxPlainCircuit.plainSeen`): the openings its
witness spells, the trie before, the sender's, the recipient's and the coinbase's addresses as the
step's words publish them, and the state's addresses and codes. -/
abbrev PlainSeen : Seen := fun s x t block p _ T Q =>
  ∃ (new : Bool) (z : PlainWit) (snd rcp : Address), PlainOk (s ++ t ++ x) new z ∧
    Sym.pubNat (s ++ t ++ x) 2 = snd.toNat ∧ Sym.pubNat (s ++ t ++ x) 3 = rcp.toNat ∧
    Q = plainSeen z T p.state snd rcp block.coinbase

/-- **A plain-transfer step is a transaction of Jaune.** For every shape the circuit takes,
the registered step relation has `Meaning (TxNames PlainNames) plainGas PlainSeen`: from every prefix whose state a
trie with the root before holds, Jaune's `Body.step` on every transfer the words name, signed by
the named sender and within the block's gas, succeeds, adds the published gas used to both gas
counters, and leaves a state held by a trie with the root after; or two of the byte strings the
step's statement hashes collide (`PlainSeen`).
Who discharges `hS`: `decide` on the shape (the emitter checks `PlainShape.ok`). -/
theorem plain_meaning (S : PlainShape) (hS : S.ok = true) (inputWords : Nat) :
    Meaning (TxNames PlainNames) plainGas PlainSeen (Relation (plainStep S inputWords) plainPorts) := by
  intro s x t h block p op hop T hT hroot
  obtain ⟨tx, index, snd, rfl, hN, hrec, hfit⟩ := hop
  obtain ⟨hs, ht, w, hsat⟩ := relation_plain S hS inputWords h
  have e := fun i => pubNat_words (x := x) hs ht i
  have hroot' : rootOf T = pubBytes (s ++ t ++ x) 0 := by rw [pubBytes_before hs]; exact hroot
  have conclude : ∀ (r : Transaction.Result) (out : BlockOutput),
      Transaction.run block p.state p.toBlockOutput tx index = .ok (r, out) →
      out.blockGasUsed = p.toBlockOutput.blockGasUsed + Sym.pubNat (s ++ t ++ x) 11 →
      out.cumulativeGasUsed = p.toBlockOutput.cumulativeGasUsed + Sym.pubNat (s ++ t ++ x) 11 →
      (∃ U, Holds U r.state ∧ rootOf U = pubBytes (s ++ t ++ x) 1) →
      ∃ q, Body.step block p (.transaction tx index) = .ok q ∧
        q.executionGasUsed = p.executionGasUsed + plainGas x ∧
        q.cumulativeGasUsed = p.cumulativeGasUsed + plainGas x ∧
        ∃ U, Holds U q.state ∧ rootOf U = root t := by
    intro r out hrun hblk hcum ⟨U, hU, hUr⟩
    refine ⟨_, step_transaction hrun, ?_, ?_, U, hU, by rw [hUr, pubBytes_after hs ht]⟩
    · show out.blockGasUsed = _
      rw [hblk, e 9]; rfl
    · show out.cumulativeGasUsed = _
      rw [hcum, e 9]; rfl
  rcases hN.kind with ⟨t', htype, hto⟩ | ⟨t', htype, hpf, hcid, hto⟩
  · rcases plain_root S hS hsat (state := p.state) (bout := p.toBlockOutput) (index := index)
      hN.fork htype hN.data hrec hfit ((e 0).trans hN.sender) ((e 1).trans hto)
      ((e 2).trans hN.coinbase) ((e 3).trans hN.value) (e 4) (e 5) ((e 6).trans hN.baseFee)
      ((e 7).trans hN.nonce) ((e 8).trans hN.gasLimit) T hT hroot' with
      ⟨z, ok, hc | ⟨r, out, hrun, _, _, hblk, hcum, held⟩⟩
    · exact .inl ⟨_, ⟨_, z, snd, t', ok, (e 0).trans hN.sender, (e 1).trans hto, rfl⟩, hc⟩
    · exact .inr (conclude r out hrun hblk hcum held)
  · rcases plain_root_legacy S hS hsat (state := p.state) (bout := p.toBlockOutput) (index := index)
      hN.fork htype hcid hN.data hrec hfit ((e 0).trans hN.sender) ((e 1).trans hto)
      ((e 2).trans hN.coinbase) ((e 3).trans hN.value) (e 4) ((e 5).trans hpf)
      ((e 6).trans hN.baseFee) ((e 7).trans hN.nonce) ((e 8).trans hN.gasLimit) T hT hroot' with
      ⟨z, ok, hc | ⟨r, out, hrun, _, _, hblk, hcum, held⟩⟩
    · exact .inl ⟨_, ⟨_, z, snd, t', ok, (e 0).trans hN.sender, (e 1).trans hto, rfl⟩, hc⟩
    · exact .inr (conclude r out hrun hblk hcum held)

/-- **Any list of plain-transfer shapes.** The step relation of a registration whose Step
programs are the shapes `shapes` (with their declared input counts) has the meaning. Who
discharges `hS`: `decide` on each shape. -/
theorem plain_listed (shapes : List (PlainShape × Nat)) (hS : ∀ q ∈ shapes, q.1.ok = true) :
    Meaning (TxNames PlainNames) plainGas PlainSeen (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) :=
  meaning_listed fun c hc => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    exact plain_meaning q.1 (hS q hq) q.2

#assert_std_axioms plain_meaning plain_listed

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {play : Play ι} {e : Experiment A ι} {a : A} {f : PanZk.Zkvm.CycleSound.Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **A decided receipt of plain-transfer steps is Jaune's run of the transfers it binds.**
`TxCycle.receipt` for a registration whose Step programs are the plain-transfer shapes
`shapes`: a first root `s` the registration admits, `value count` entries under the receipt's
rolling digest, and for every block, every body prefix held at `s` and every list of transfers
those words name in order (signed by the named senders, within the block's gas), Jaune's fold
succeeds, adds 21,000 gas per transfer to both counters, and ends at a state held at the
receipt's root and at no other; or at one step, two of the byte strings its statement hashes
collide (`ChainClash PlainSeen`).

Who discharges the hypotheses: `hS` is `decide` on each shape; `res` is `CycleSound.Residual`,
the cycle's one undischarged premise, for the Step relation `Listed` of the shapes (a
registration of several Step programs is not built in Rust: `Cycle::register` takes one, and
`listed_one` is that case); `ok` is the receiver's decision; `clean` excludes the failure
event. -/
theorem plain_transfers (shapes : List (PlainShape × Nat)) (hS : ∀ q ∈ shapes, q.1.ok = true)
    (res : Residual (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) (fun _ _ _ _ => False)
      L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) (fun _ _ _ _ => False)
      L H G k play κ count coins) :
    ∃ s es, e.start a s ∧ es.length = value count ∧ rolling H (L s) es = f.digest ∧
      ∀ (block : BlockContext) (p : Body.Prefix) (ops : List BodyOperation),
        Named (TxNames PlainNames) plainGas block p.executionGasUsed es.reverse ops →
        ∀ T, Holds T p.state → rootOf T = root s →
        ChainClash PlainSeen block s es.reverse ops p T ∨ ∃ q, ops.foldlM (Body.step block) p = .ok q ∧
          q.executionGasUsed = p.executionGasUsed + gasOf plainGas es ∧
          q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf plainGas es ∧
          (∃ U, Holds U q.state ∧ rootOf U = root f.state) ∧
          ∀ U, Holds U q.state → rootOf U = root f.state :=
  receipt (plain_listed shapes hS) res ok clean

#assert_std_axioms plain_transfers

end Dreggference.Evm.TxPlainCycle
