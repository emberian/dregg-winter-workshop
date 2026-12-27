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

/-- The body of the registered relation, retaining the assignment and all three ports. -/
def Assignment (S : PlainShape) (inputWords : Nat) (w : Nat → Word) (s x t : List Word) : Prop :=
  (plainStep S inputWords).Sat w ∧ (∀ q ∈ plainPorts.fixed, w q.1 = q.2) ∧
    plainPorts.stateIn.map w = s ∧ plainPorts.pub.map w = x ∧ plainPorts.stateOut.map w = t

/-- The very same assignment satisfies the slab circuit. -/
theorem assignment_sat (S : PlainShape) (hS : S.ok = true) (inputWords : Nat)
    {w : Nat → Word} {s x t : List Word} (h : Assignment S inputWords w s x t) :
    s.length = 4 ∧ t.length = 4 ∧ (plainTxCircuit S).Sat (s ++ t ++ x) w := by
  obtain ⟨sat, _, rfl, rfl, rfl⟩ := h
  refine ⟨by simp [plainPorts], by simp [plainPorts], ?_⟩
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

/-- The registered relation supplies one trace for the word and slab circuits. -/
theorem relation_plain (S : PlainShape) (hS : S.ok = true) (inputWords : Nat) {s x t : List Word}
    (h : Relation (plainStep S inputWords) plainPorts s x t) :
    s.length = 4 ∧ t.length = 4 ∧
      ∃ w, Assignment S inputWords w s x t ∧ (plainTxCircuit S).Sat (s ++ t ++ x) w := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hs, ht, sat⟩ := assignment_sat S hS inputWords (w := w) (s := s) (x := x) (t := t) hw
  exact ⟨hs, ht, w, hw, sat⟩

#assert_std_axioms assignment_sat relation_plain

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

/-- One step of the recorded transaction check, shared with the emitter.
The sender is the one recovered on this chain. -/
def checkTransfer (x : List Word) (block : BlockContext) (tx : Jaune.Transaction)
    (snd : Address) (gasBefore : Nat) : Bool :=
  plainNamesB x block tx snd &&
    (match recoverSender block.chainId tx with
     | .ok s => s == snd
     | .error _ => false) &&
    decide (tx.gasLimit ≤ block.gasLimit - gasBefore) && plainGas x == 21000

/-- Walk the entries in execution order. Reject unmatched suffixes on
either side. The next budget uses the previous entry's published gas. -/
def checkTransfers (block : BlockContext) : Nat → List Entry → List (Jaune.Transaction × Nat × Address) → Bool
  | _, [], [] => true
  | g, e :: es, (tx, _, snd) :: ts =>
    checkTransfer e.pub block tx snd g && checkTransfers block (g + plainGas e.pub) es ts
  | _, _, _ => false

def transferOps (ts : List (Jaune.Transaction × Nat × Address)) : List BodyOperation :=
  ts.map fun (tx, i, _) => .transaction tx i

theorem named_of_transfers (block : BlockContext) : ∀ g es ts, checkTransfers block g es ts = true →
    Named (TxNames PlainNames) plainGas block g es (transferOps ts)
  | _, [], [], _ => trivial
  | _, [], _ :: _, h | _, _ :: _, [], h => by cases h
  | g, e :: es, (tx, i, snd) :: ts, h => by
    simp only [checkTransfers, checkTransfer, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, hr⟩, hg⟩, _⟩, ht⟩ := h
    refine ⟨⟨tx, i, snd, rfl, plainNamesB_sound hp, ?_, hg⟩, named_of_transfers block _ es ts ht⟩
    cases he : recoverSender block.chainId tx with
    | error _ => rw [he] at hr; cases hr
    | ok a => rw [he] at hr; rw [show a = snd from by simpa using hr]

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

/-- Every opening is decoded from the very assignment that supplies the ports, including the
shape's choice of recipient path. -/
structure Decoded (S : PlainShape) (inputWords : Nat) (w : Nat → Word)
    (s x t : List Word) (z : PlainWit) : Prop where
  shape : S.ok = true
  assignment : Assignment S inputWords w s x t
  sat : (plainTxCircuit S).Sat (s ++ t ++ x) w
  decoded : z = plainWit S w (s ++ t ++ x)
  valid : PlainOk (s ++ t ++ x) S.rcp.isNew z

/-- Every registered step yields the openings, even before a block supplies its transaction. -/
theorem decoded_of_relation (S : PlainShape) (hS : S.ok = true) (n : Nat) {s x t : List Word}
    (h : Relation (plainStep S n) plainPorts s x t) :
    ∃ w z, Decoded S n w s x t z := by
  obtain ⟨_, _, w, hw, sat⟩ := relation_plain S hS n h
  obtain ⟨z, eq, valid⟩ := plain_proved S hS sat
  exact ⟨w, z, hS, hw, sat, eq, valid⟩

/-- Even changing the published words along with the openings cannot substitute another
decoding for this assignment. -/
#tooth tooth_plain_opening_substitution :
    ∀ {S : PlainShape} {n : Nat} {w : Nat → Word} {s x t s' x' t' : List Word} {z z' : PlainWit},
      Decoded S n w s x t z → z ≠ z' → ¬ Decoded S n w s' x' t' z' := by
  intro S n w s x t s' x' t' z z' h ne h'
  obtain ⟨_, _, rfl, rfl, rfl⟩ := h.assignment
  obtain ⟨_, _, rfl, rfl, rfl⟩ := h'.assignment
  exact ne (h.decoded.trans h'.decoded.symm)

/-- The query list of a particular shape and assignment on the reached state. -/
abbrev PlainSeenAt (S : PlainShape) (n : Nat) (w : Nat → Word) : Seen := fun s x t block p _ T Q =>
  ∃ (z : PlainWit) (snd rcp : Address), Decoded S n w s x t z ∧
    Sym.pubNat (s ++ t ++ x) 2 = snd.toNat ∧ Sym.pubNat (s ++ t ++ x) 3 = rcp.toNat ∧
    Q = plainSeen z T p.state snd rcp block.coinbase

/-- A query list must come from a registered program and its satisfying trace at this step. -/
abbrev PlainSeen (shapes : List (PlainShape × Nat)) : Seen := fun s x t block p op T Q =>
  ∃ q ∈ shapes, ∃ w, PlainSeenAt q.1 q.2 w s x t block p op T Q

/-- **A plain transfer with a fixed assignment is a transaction of Jaune.** Each signed,
named transaction within the block's remaining gas executes and leaves the declared root,
or the queries computed from this very assignment collide. -/
theorem plain_meaning_at (S : PlainShape) (hS : S.ok = true) (inputWords : Nat) (w : Nat → Word) :
    Meaning (TxNames PlainNames) plainGas (PlainSeenAt S inputWords w) (Assignment S inputWords w) := by
  intro s x t h block p op hop T hT hroot
  obtain ⟨tx, index, snd, rfl, hN, hrec, hfit⟩ := hop
  obtain ⟨hs, ht, hsat⟩ := assignment_sat S hS inputWords h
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
      ⟨z, hz, ok, hc | ⟨r, out, hrun, _, _, hblk, hcum, held⟩⟩
    · exact .inl ⟨_, ⟨z, snd, t', ⟨hS, h, hsat, hz, ok⟩,
        (e 0).trans hN.sender, (e 1).trans hto, rfl⟩, hc⟩
    · exact .inr (conclude r out hrun hblk hcum held)
  · rcases plain_root_legacy S hS hsat (state := p.state) (bout := p.toBlockOutput) (index := index)
      hN.fork htype hcid hN.data hrec hfit ((e 0).trans hN.sender) ((e 1).trans hto)
      ((e 2).trans hN.coinbase) ((e 3).trans hN.value) (e 4) ((e 5).trans hpf)
      ((e 6).trans hN.baseFee) ((e 7).trans hN.nonce) ((e 8).trans hN.gasLimit) T hT hroot' with
      ⟨z, hz, ok, hc | ⟨r, out, hrun, _, _, hblk, hcum, held⟩⟩
    · exact .inl ⟨_, ⟨z, snd, t', ⟨hS, h, hsat, hz, ok⟩,
        (e 0).trans hN.sender, (e 1).trans hto, rfl⟩, hc⟩
    · exact .inr (conclude r out hrun hblk hcum held)

/-- Package the assignment with its registration membership only after applying its semantics. -/
theorem plain_meaning_of_mem {shapes : List (PlainShape × Nat)}
    (S : PlainShape) (hS : S.ok = true) (inputWords : Nat) (mem : (S, inputWords) ∈ shapes) :
    Meaning (TxNames PlainNames) plainGas (PlainSeen shapes) (Relation (plainStep S inputWords) plainPorts) := by
  intro s x t h block p op hop T hT hroot
  obtain ⟨w, hw⟩ := h
  rcases plain_meaning_at S hS inputWords w s x t hw block p op hop T hT hroot with ⟨Q, seen, clash⟩ | ok
  · exact .inl ⟨Q, ⟨(S, inputWords), mem, w, seen⟩, clash⟩
  · exact .inr ok

/-- A registration with one shape can report openings only from that shape. -/
theorem plain_meaning (S : PlainShape) (hS : S.ok = true) (inputWords : Nat) :
    Meaning (TxNames PlainNames) plainGas (PlainSeen [(S, inputWords)])
      (Relation (plainStep S inputWords) plainPorts) :=
  plain_meaning_of_mem S hS inputWords List.mem_cons_self

/-- **Any list of plain-transfer shapes.** The step relation of a registration whose Step
programs are the shapes `shapes` (with their declared input counts) has the meaning. Who
discharges `hS`: `decide` on each shape. -/
theorem plain_listed (shapes : List (PlainShape × Nat)) (hS : ∀ q ∈ shapes, q.1.ok = true) :
    Meaning (TxNames PlainNames) plainGas (PlainSeen shapes) (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) :=
  meaning_listed fun c hc => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    exact plain_meaning_of_mem q.1 (hS q hq) q.2 hq

#assert_std_axioms decoded_of_relation tooth_plain_opening_substitution plain_meaning_at plain_meaning_of_mem
#assert_std_axioms plain_meaning plain_listed

/-- A choice of one registered program and assignment for each triple of port values.
A cycle receipt need not identify a unique choice. -/
structure Trace where
  shape : PlainShape
  inputs : Nat
  words : Nat → Word

/-- The registered step relation of the supplied shape list. -/
abbrev Registered (shapes : List (PlainShape × Nat)) :=
  Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts

/-- A selection must give a satisfying trace for every transition of the registration.
Proof irrelevance makes the selected trace depend only on the three port values. -/
abbrev Pick (shapes : List (PlainShape × Nat)) :=
  ∀ s x t, Registered shapes s x t →
    { z : Trace // (z.shape, z.inputs) ∈ shapes ∧ Assignment z.shape z.inputs z.words s x t }

/-- Such a choice exists for every registration, including an empty program list. -/
theorem pick_exists (shapes : List (PlainShape × Nat)) : Nonempty (Pick shapes) := by
  refine ⟨fun s x t h => Classical.choice ?_⟩
  obtain ⟨c, hc, w, hw⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
  exact ⟨⟨⟨q.1, q.2, w⟩, hq, hw⟩⟩

/-- At a step, only the chosen assignment can supply the query list. -/
abbrev ChosenSeen (shapes : List (PlainShape × Nat)) (pick : Pick shapes) : Seen :=
  fun s x t block p op T Q =>
    ∃ h : Registered shapes s x t,
      let z : Trace := Subtype.val (pick s x t h)
      PlainSeenAt z.shape z.inputs z.words s x t block p op T Q

/-- All executed histories fold for every fixed selection of satisfying traces. A reported
clash cannot select a different trace for the same port values. -/
theorem chosen_folds (shapes : List (PlainShape × Nat)) (hS : ∀ q ∈ shapes, q.1.ok = true)
    (fin : List Word) (pick : Pick shapes) :
    Folds (TxNames PlainNames) plainGas (ChosenSeen shapes pick)
      (Registered shapes) fin (root fin) := by
  apply folds
  intro s x t h block p op hop T hT hroot
  let z := pick s x t h
  have valid := hS (z.val.shape, z.val.inputs) z.property.1
  rcases plain_meaning_at z.val.shape valid z.val.inputs z.val.words s x t z.property.2
      block p op hop T hT hroot with ⟨Q, seen, clash⟩ | ok
  · exact .inl ⟨Q, ⟨h, seen⟩, clash⟩
  · exact .inr ok

/-- Apply the receipt's fold guarantee to the very operations checked,
reversing the newest-first history once at the boundary. -/
theorem run_checked_transfers (shapes : List (PlainShape × Nat))
    (hS : ∀ q ∈ shapes, q.1.ok = true) {fin s : List Word} {es : List Entry}
    (exec : Executed (Registered shapes) s es fin)
    (block : BlockContext) (p : Body.Prefix) (ts : List (Jaune.Transaction × Nat × Address))
    (ok : checkTransfers block p.executionGasUsed es.reverse ts = true)
    (T : StateTrie.Node) (hT : Holds T p.state) (hr : rootOf T = root s) :
    ChainClash (PlainSeen shapes) block s es.reverse (transferOps ts) p T ∨
    ∃ q, (transferOps ts).foldlM (Body.step block) p = .ok q ∧
      q.executionGasUsed = p.executionGasUsed + gasOf plainGas es ∧
      q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf plainGas es ∧
      (∃ U, Holds U q.state ∧ rootOf U = root fin) ∧ ∀ U, Holds U q.state → rootOf U = root fin :=
  folds (plain_listed shapes hS) fin s es exec block p _ (named_of_transfers block _ _ ts ok) T hT hr

#assert_std_axioms named_of_transfers run_checked_transfers

#assert_std_axioms pick_exists chosen_folds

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
collide. The exception carries a listed shape and assignment with this step's ports, and
the decoded openings that generated the queries (`ChainClash (PlainSeen shapes)`). For each
choice of satisfying traces the final conjunct restricts clashes to that selection.

Who discharges the hypotheses: `hS` is `decide` on each shape; `res` is `CycleSound.Residual`,
the cycle's one undischarged premise, for the Step relation `Listed` of the shapes (a
registration of several Step programs is not built in Rust: `Cycle::register` takes one, and
`listed_one` is that case); `ok` is the receiver's decision; `clean` excludes the failure
event. -/
theorem plain_transfers (shapes : List (PlainShape × Nat)) (hS : ∀ q ∈ shapes, q.1.ok = true)
    (res : Residual (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) (fun _ _ _ _ => False)
      L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) (fun _ _ _ _ => False)
      L H G k play κ count coins) :
    (∃ s es, e.start a s ∧ es.length = value count ∧
        Executed (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) s es f.state ∧
        rolling H (L s) es = f.digest) ∧
      Folds (TxNames PlainNames) plainGas (PlainSeen shapes) (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts)
        f.state (root f.state) ∧
      Nonempty (Pick shapes) ∧
      ∀ pick, Folds (TxNames PlainNames) plainGas (ChosenSeen shapes pick)
        (Listed (shapes.map fun q => plainStep q.1 q.2) plainPorts) f.state (root f.state) := by
  obtain ⟨history, run⟩ := receipt (plain_listed shapes hS) res ok clean
  exact ⟨history, run, pick_exists shapes, chosen_folds shapes hS f.state⟩

#assert_std_axioms plain_transfers

#assert_std_axioms pubNat_words pubBytes_before pubBytes_after

end Dreggference.Evm.TxPlainCycle
