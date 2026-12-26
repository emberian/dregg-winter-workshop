-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OracleView
import SolanaLift.LastProof.FrontPlans
import SolanaLift.LastProof.Contracts
import SolanaLift.LastProof.MultiCall
import SolanaLift.LastProof.Cap
import SolanaLift.Whole.Proof

/-!
# From the state account of a completed last proof to a batch check

The actual slices supply the five sum-checks. The statement comes from the
39 words written by the last call. Commitments use the room's fixed cells
and the same cap as the emitter.

The remaining opening boundary is explicit. The oracle interpretation of
the verifier's opening must accept the transcript decoded in `LastProof.OracleView`. Its mapping
from authenticated tree rows to oracle words, the WHIR hypothesis of
`LastProof.Opening`, binding to the specified table, and exclusion of the
selected bad coins and collisions are separate from the execution result.
-/

namespace SolanaLift.LastProof

open SolanaLift.Asm

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

theorem Receipt.statement {p : Plan} {cap : ByteArray} {I state : Bytes} {base : UInt64}
    (h : Receipt p cap I state base) : copiedStatement state base = stmtOf I := by
  unfold copiedStatement stmtOf
  apply List.map_congr_left
  intro j hj
  rw [h.checked.2 j (List.mem_range.mp hj)]

end SolanaLift.LastProof

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (AcceptsH cellAt bitE truthsH_lin)
open SolanaLift.LastProof
open PanZk.Zkvm.LastProofSteps (colsOf pubOf)
open PanZk.Zkvm.SolanaSquared (Backend Config)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Permutation Discharge NextDeposits chain ChainIn inBlocks outBlocks Vault amt)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

variable {P : Type}

/-- All reads of the value-level simulation have defined entries. -/
def KnownInputs (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  ∀ final : VSt, runV (envOf p cap false) I (mainSteps p cap false) (initV I) = final → final.ok

/-- A completed execution with its statement and transcript. No identification
of the table or its fixed cells is needed to obtain `AcceptsH`. -/
structure MultiExecution (R : Room Ext) (c : Check Ext P) (p : Plan) (I state : Bytes) (base : UInt64) where
  size : p.k = R.circuit.k
  cols : p.cols = colsOf R.circuit
  bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k
  receipt : Receipt p (Cap.capBytes p R.circuit R.hashing) I state base
  queries : QueryContracts (envOf p (Cap.capBytes p R.circuit R.hashing) false)
      (verifier p (Cap.capBytes p R.circuit R.hashing)).functions
  known : KnownInputs p (Cap.capBytes p R.circuit R.hashing) I
  statement : c.stmt = (copiedStatement state base).take 32
  padding : ∀ j, 32 ≤ j → j < statementWords → SolanaLift.Asm.get64 state (base + adr (saidAt + 8 * j)) = 0
  challenges : c.coins = Front.coins p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I
  messages : c.sent = Front.sent p (circuitName p (Cap.capBytes p R.circuit R.hashing)) I
  view : OracleView.View p (Cap.capBytes p R.circuit R.hashing) I

/-- To identify the check in the history, link its table on the finite domain
and give the fixed cells of the circuit used to generate the commitment. -/
structure MultiEvidence (R : Room Ext) (c : Check Ext P) (p : Plan) (I state : Bytes) (base : UInt64)
    extends MultiExecution R c p I state base where
  binding : ∀ T, Opening.Close p OracleView.roots (view.ms 0) (view.words 0) T →
    ∀ i, i < 2 ^ p.n → T i = c.table i
  cells : ∀ r b u, r < 2 ^ R.circuit.k → b < 5 → u < 64 →
    c.table (cellAt r (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing r b u)

variable {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}

/-- A completed receipt supplies every sum-check and the combined opening on
some close table, or identifies a coin in a bounded exceptional set. -/
theorem MultiExecution.accepted (e : MultiExecution R c p I state base) :
    (∃ T, Opening.Close p OracleView.roots (e.view.ms 0) (e.view.words 0) T ∧
      AcceptsH p.k p.nch (pubOf c.stmt) p.cols T c.coins c.sent) ∨ e.view.Hit := by
  let cap := Cap.capBytes p R.circuit R.hashing
  have done : Completed p cap I := ⟨state, base, e.receipt⟩
  have hp : MultiPlan p := e.receipt.plan
  have lay := Front.dimensions p hp
  have fv := @Completed.facts p cap I done
  have contracts := @verifier_contracts p cap e.queries
  have ok := e.known
  unfold KnownInputs at ok
  have opened := e.view.opened lay e.bounds
  have accepted := fun T => Front.accepts p lay cap I T (Front.prefix_eq p hp cap)
  generalize mainSteps p cap false = steps at opened accepted ok fv
  generalize (verifier p cap).functions = fs at contracts fv
  have hf := fv contracts (ok _ rfl)
  rcases opened hf with ⟨T, hT, ho⟩ | bad
  · refine .inl ⟨T, hT, ?_⟩
    rw [e.challenges, e.messages, e.statement, pubOf_batch state base e.padding, e.receipt.statement]
    exact accepted T ho hf
  · exact .inr bad

/-- Identify the checked table and its fixed cells. -/
theorem MultiEvidence.result (e : MultiEvidence R c p I state base) :
    c.Taken R ∨ e.view.Hit := by
  rcases e.toMultiExecution.accepted with ⟨T, hT, a⟩ | bad
  · left
    have lay := Front.dimensions p e.receipt.plan
    have hnch : p.nch = R.circuit.nch := by unfold Plan.nch; rw [e.size]; rfl
    have nh := lay.2.2.1
    have fits : Dsig.LastProof.Fits p.k p.nch p.cols c.coins := by
      rw [e.challenges]
      exact Front.fits p lay _ I e.bounds
    have same := (truthsH_lin fits).hsupp T c.table (e.binding T hT)
    refine ⟨Cap.fixed_of_cells R.circuit R.hashing c.table (R.hashing.placed_base R.circuit R.placed)
      (hnch ▸ nh) e.cells, ?_⟩
    rw [← e.size, ← hnch, ← e.cols]
    exact ⟨a.cells, a.rows, a.reads, a.wires, a.hash, a.opened.trans same⟩
  · exact .inr bad

/-- A completed receipt whose opening avoided the bounded exceptional sets. -/
def MultiReceipt (R : Room Ext) (c : Check Ext P) : Prop :=
  ∃ p I state base, ∃ e : MultiEvidence R c p I state base, ¬ e.view.Hit

theorem MultiReceipt.taken (h : MultiReceipt R c) : c.Taken R := by
  obtain ⟨_, _, _, _, e, good⟩ := h
  exact e.result.resolve_right good

/-- What the vault and ledger still have to establish alongside a receipt.
No verifier acceptance or table property is a field here. -/
structure Presented (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst : Dg) (R : Room Ext) (c : Check Ext P) (v v' : Vault) : Prop where
  pre : dgIn c.stmt atPre = v.root
  post : dgIn c.stmt atPost = v'.root
  instance_ : dgIn c.stmt atInstance = inst
  claims : dgIn c.stmt atClaims = chain H (c.shows_.map (Discharge.claim H inst))
  ins : dgIn c.stmt atIns = chain H (inBlocks c.ins)
  outs : dgIn c.stmt atOuts = chain H (outBlocks c.outs)
  /-- A proof of the closed book leaves nothing to show. -/
  none_ : R.closed = true → c.shows_ = []
  good : c.shows_.all (Discharge.ok (H := H) be) = true
  hashed : ∀ d ∈ c.shows_, d.Hashed H Q inst
  chained : ChainIn H Q Dg.zero (c.shows_.map (Discharge.claim H inst))
  insIn : ChainIn H Q Dg.zero (inBlocks c.ins)
  outsIn : ChainIn H Q Dg.zero (outBlocks c.outs)
  next : NextDeposits H Q cfg v.inbox c.ins
  inbox : v'.inbox = v.inbox + c.ins.length
  taken_ : v'.taken = v.taken + amt (flows_ c.ins)
  exits : v'.exits = v.exits ++ flows_ c.outs

variable {H : Comp} {Q : Asked} {cfg : Config} {be : Backend P} {inst : Dg} {v v' : Vault} {π : Permutation}

theorem MultiReceipt.shown (h : MultiReceipt R c) (s : Presented H Q cfg be inst R c v v') :
    Shown H Q cfg be inst R c v v' :=
  ⟨h.taken, s.pre, s.post, s.instance_, s.claims, s.ins, s.outs, s.none_, s.good, s.hashed, s.chained,
    s.insIn, s.outsIn, s.next, s.inbox, s.taken_, s.exits⟩

theorem MultiReceipt.proved (h : MultiReceipt R c) (s : Presented H Q cfg be inst R c v v') :
    c.Unlucky R ∨ c.Baseless H Q π R ∨ Proved H Q π cfg be inst v v' :=
  shown_proved (h.shown s)

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.LastProof.Receipt.statement SolanaLift.SolanaSquared.Whole.MultiExecution.accepted
  SolanaLift.SolanaSquared.Whole.MultiEvidence.result
  SolanaLift.SolanaSquared.Whole.MultiReceipt.taken SolanaLift.SolanaSquared.Whole.MultiReceipt.shown
  SolanaLift.SolanaSquared.Whole.MultiReceipt.proved
