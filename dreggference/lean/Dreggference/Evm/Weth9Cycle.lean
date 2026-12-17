-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Tx
import PanZk.Zkvm.CycleSound

/-!
# A sequence of WETH9 transfers as one receipt of the recursive cycle

The recursive cycle (`dsig-sheetpan`, `PanZk.Zkvm.CycleSound`) registers a word circuit with
ports: the words holding the state a step starts from, the state it ends in, and the words it
publishes. `txStep` is `Weth9Tx.txCircuit` registered that way: the state is the Ethereum
state root (four words), a step starts at the root before (words 0-3) and ends at the root
after (words 4-7), and it publishes the transfer's call value, caller, amount and recipient
words (8-23) and the gas its call starts with (24-27). Because the transaction circuit names no slot, one registered program runs every
transfer of its storage shape.

`relation_tx`: the relation the cycle's Step key registers for `txStep` implies
`Weth9Tx.TxRoot` of the three port vectors. `transfers`: a receipt the cycle's receiver decides
for `count` steps states a chain of that many states from the registered first state root to
the receipt's state root, each link a transfer in the sense of `Weth9Tx.tx_root`, with the
call words of every link bound by the receipt's rolling digest.
-/

namespace Dreggference.Evm.Weth9Cycle
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit Dreggference.Evm.Weth9Tx
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleCounter (Word value)
open PanZk.Zkvm.CycleSound
set_option autoImplicit false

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

/-- The ports of a transaction step: state root before, state root after, the sixteen call
words and the four words of the gas the call starts with. This is `work::Ports` as the test
registers it. -/
def txPorts : Ports := ⟨[0, 1, 2, 3], [4, 5, 6, 7], (List.range 20).map (8 + ·), []⟩

/-- The transaction circuit as a step program with `inputWords` declared inputs. -/
def txStep (UA UB : TrieKey.UpdateK) (AU : AcctUpdate) (inputWords : Nat) : WordCircuit :=
  stepCircuit (txCircuit UA UB AU) inputWords

/-- **A registered transaction step is a transfer between its two state roots.** Who
discharges the hypotheses: as in `Weth9Tx.tx_root`, `decide` on the shape. -/
theorem relation_tx (UA UB : TrieKey.UpdateK) (AU : AcctUpdate)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true)
    (hAk : AU.key.length = 64) (hAn : Nibs AU.key) (inputWords : Nat) {s x t : List Word}
    (h : Relation (txStep UA UB AU inputWords) txPorts s x t) : TxRoot AU (s ++ t ++ x) := by
  obtain ⟨w, sat, _, rfl, rfl, rfl⟩ := h
  have hrows : ∀ r ∈ (txCircuit UA UB AU).andRows, r.Sat w := fun r hr =>
    (slabRowToWord_sat_iff r w).1 (sat.1 _ (List.mem_map_of_mem hr))
  have hmuls : ∀ r ∈ (txCircuit UA UB AU).mulRows, r.Sat w := fun r hr =>
    (slabMulToWord_sat_iff r w).1 (sat.2 _ (List.mem_map_of_mem hr))
  have hsat : (txCircuit UA UB AU).Sat ((txCircuit UA UB AU).pubIoWords.map w) w :=
    (sat_iff_pubIo _ _ w).2 ⟨rfl, fun r hr => hrows r hr, hmuls,
      fun rd (hr : rd ∈ ([] : List ShoutReadRow)) => absurd hr List.not_mem_nil⟩
  have hpub := (txM_sound w UA UB AU hUA hUB hAU).pub_map SlabSt.empty
  rw [show (SlabSt.empty.pubIoRev.reverse).map w = [] from rfl, List.nil_append] at hpub
  have hpv : ((txM UA UB AU).run SlabSt.empty).1 = ((allocPubVec 28).run SlabSt.empty).1 := by
    simp only [txM, SlabM.run_bind, SlabM.run_pure]
  have hio : (txCircuit UA UB AU).pubIoWords.map w =
      txPorts.stateIn.map w ++ txPorts.stateOut.map w ++ txPorts.pub.map w := by
    show (((txM UA UB AU).run SlabSt.empty).2.pubIoRev.reverse).map w = _
    rw [hpub, hpv]
    rfl
  rw [← hio]
  exact tx_root UA UB AU hUA hUB hAU hAk hAn hsat

#assert_std_axioms relation_tx

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : KeyList ι} {p : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **A decided receipt is a chain of transfers.** The instance of `CycleSound.reaches_chain`
at the relation of the registered transaction step, for a registration without a Join key: the
receipt's state root is reached from a first state root the registration admits by exactly
`value count` steps, each of which is a transfer between its two roots (`Weth9Tx.TxRoot`), and the
published call words of the steps have the receipt's rolling digest from the leaf digest of that
first state. Undischarged premise: `Residual`
(the cycle's own soundness residue, as in `CyclePayment.payments`); `ok` is the receiver's
decision and `clean` excludes the failure event. -/
theorem transfers (UA UB : TrieKey.UpdateK) (AU : AcctUpdate)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true)
    (hAk : AU.key.length = 64) (hAn : Nibs AU.key) (inputWords : Nat)
    (res : Residual (Relation (txStep UA UB AU inputWords) txPorts) (fun _ _ _ _ => False) L H G k p e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A (Relation (txStep UA UB AU inputWords) txPorts) (fun _ _ _ _ => False) L H G k p κ
      count coins) :
    ∃ s es, e.start a s ∧ es.length = value count ∧
      Executed (fun s x t => TxRoot AU (s ++ t ++ x)) s es f.state ∧
      rolling H (L s) es = f.digest := by
  obtain ⟨s, es, st, len, exec, roll⟩ := reaches_chain res ok clean
  exact ⟨s, es, st, len,
    exec.mono (fun _ _ _ h => relation_tx UA UB AU hUA hUB hAU hAk hAn inputWords h), roll⟩

#assert_std_axioms transfers

end Dreggference.Evm.Weth9Cycle
