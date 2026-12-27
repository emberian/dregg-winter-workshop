-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OracleView
import SolanaLift.LastProof.FrontPlans
import SolanaLift.LastProof.Contracts
import SolanaLift.Whole.KnownRead
import SolanaLift.LastProof.Cap
import SolanaLift.LastProof.Machine
import SolanaLift.Whole.Proof

/-!
# From the state account of a completed last proof to a batch check

The actual slices supply the five sum-checks. The statement comes from the
39 words written by the last call. Commitments use the room's fixed cells
and the same cap as the emitter.

The remaining opening boundary is explicit. The oracle interpretation of
the verifier's opening must accept the transcript decoded in `LastProof.OracleView`. Its mapping
from authenticated tree rows to oracle words, the WHIR hypothesis of
`LastProof.Opening` and binding to the specified table are separate from the
execution result. That every opening of a receipt failed, by a collision in its
trees or a coin in one of its bad sets, is an outcome (`OpeningBroke`): no receipt
is asked to have avoided it.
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

/-- A completed execution with its statement and transcript. No identification
of the table or its fixed cells is needed to obtain `AcceptsH`. -/
structure MultiExecution (R : Room Ext) (c : Check Ext P) (p : Plan) (I state : Bytes) (base : UInt64) where
  size : p.k = R.circuit.k
  cols : p.cols = colsOf R.circuit
  bounds : ∀ D U, p.cols = some (D, U) → D + 64 ≤ 2 ^ p.k ∧ U + 64 ≤ 2 ^ p.k
  image : MachineCalls.Image p (Cap.capBytes p R.circuit R.hashing)
  calls : List (MachineCalls.Call image.out)
  runs : MachineCalls.Recorded image calls I state base
  load : ∀ x ∈ calls, x.vm.mem.rodata.data = image.out.image.rodata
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

/-- The recorded machine executions supply the selected bodies and the final copy. -/
theorem MultiExecution.receipt (e : MultiExecution R c p I state base) :
    Receipt p (Cap.capBytes p R.circuit R.hashing) I state base :=
  e.runs.receipt

/-- For this very execution the first body has the assembled root words.
The static read audit covers the entire generated body, across cuts. -/
theorem MultiExecution.known (e : MultiExecution R c p I state base) :
    KnownInputs p (Cap.capBytes p R.circuit R.hashing) I :=
  KnownInputs.of_recorded e.runs e.load

/-- A partial store that destroys a copy source cannot occur anywhere in
these emitted steps, including a separately generated function. -/
#tooth no_clobbered_source : ∀ (e : MultiExecution R c p I state base)
    (before rest : List Step) (d src : Nat),
    let cap := Cap.capBytes p R.circuit R.hashing
    primitiveSteps (mainSteps p cap false) = before ++ .copy d src :: rest →
    ¬ (afterSteps (envOf p cap false) I (initV I) before).has src → False := by
  intro e before rest d src cap split lost
  exact missing_copy_source split lost e.known

/-- A completed receipt supplies every sum-check and the combined opening on
some close table, or its opening failed: a collision, or a coin in a bounded
exceptional set. -/
theorem MultiExecution.accepted (e : MultiExecution R c p I state base) :
    (∃ T, Opening.Close p OracleView.roots (e.view.ms 0) (e.view.words 0) T ∧
      AcceptsH p.k p.nch (pubOf c.stmt) p.cols T c.coins c.sent) ∨ e.view.Broke := by
  let cap := Cap.capBytes p R.circuit R.hashing
  have done : Completed p cap I := ⟨state, base, e.receipt⟩
  have hp : MultiPlan p := e.receipt.plan
  have lay := Front.dimensions p hp
  have fv := @Completed.facts p cap I done
  have contracts := verifier_contracts p cap (verifier_queries p cap)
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
    c.Taken R ∨ e.view.Broke := by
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

/-- A completed receipt for `c`, with its evidence. Whether its opening failed is
`OpeningBroke`, and no part of this. -/
def MultiReceipt (R : Room Ext) (c : Check Ext P) : Prop :=
  ∃ p I state base, Nonempty (MultiEvidence R c p I state base)

/-- **Every opening of a completed receipt for `c` failed**: there is evidence for `c`, and
in each such evidence the trees had a collision or a coin was drawn in a bad set. It is
asked of every view, because a view is free to choose its alphabet and its distances:
one chosen so that all coins are bad would otherwise make this hold of every receipt. -/
def OpeningBroke (R : Room Ext) (c : Check Ext P) : Prop :=
  MultiReceipt R c ∧ ∀ p I state base (e : MultiEvidence R c p I state base), e.view.Broke

theorem MultiReceipt.taken (h : MultiReceipt R c) : c.Taken R ∨ OpeningBroke R c := by
  by_cases all : ∀ p I state base (e : MultiEvidence R c p I state base), e.view.Broke
  · exact .inr ⟨h, all⟩
  · have ⟨p, rest⟩ := Classical.not_forall.mp all
    have ⟨I, rest⟩ := Classical.not_forall.mp rest
    have ⟨state, rest⟩ := Classical.not_forall.mp rest
    have ⟨base, rest⟩ := Classical.not_forall.mp rest
    have ⟨e, clean⟩ := Classical.not_forall.mp rest
    exact .inl (e.result.resolve_right clean)

/-- One evidence whose opening did not fail refutes it. -/
theorem OpeningBroke.not_of_clean {p : Plan} {I state : Bytes} {base : UInt64}
    (e : MultiEvidence R c p I state base) (clean : ¬ e.view.Broke) : ¬ OpeningBroke R c :=
  fun h => clean (h.2 p I state base e)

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

/-- A check that was taken, and presented for a step, was shown for it. -/
theorem Presented.shown (s : Presented H Q cfg be inst R c v v') (taken : c.Taken R) :
    Shown H Q cfg be inst R c v v' :=
  ⟨taken, s.pre, s.post, s.instance_, s.claims, s.ins, s.outs, s.none_, s.good,
    s.hashed, s.chained, s.insIn, s.outsIn, s.next, s.inbox, s.taken_, s.exits⟩

theorem MultiReceipt.shown (h : MultiReceipt R c) (s : Presented H Q cfg be inst R c v v') :
    Shown H Q cfg be inst R c v v' ∨ OpeningBroke R c :=
  h.taken.imp s.shown id

/-- A step for which a receipt was presented was proved, or one of three things is found
in that receipt: its opening failed, its coins fell in one of the fifteen counted cases,
or its binary proof is of no run. -/
theorem MultiReceipt.proved (h : MultiReceipt R c) (s : Presented H Q cfg be inst R c v v') :
    OpeningBroke R c ∨ c.Unlucky R ∨ c.Baseless H Q π R ∨ Proved H Q π cfg be inst v v' :=
  (h.shown s).elim (fun shown => .inr (shown_proved shown)) .inl

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.LastProof.Receipt.statement SolanaLift.SolanaSquared.Whole.MultiExecution.receipt
  SolanaLift.SolanaSquared.Whole.MultiExecution.known SolanaLift.SolanaSquared.Whole.no_clobbered_source
  SolanaLift.SolanaSquared.Whole.MultiExecution.accepted
  SolanaLift.SolanaSquared.Whole.MultiEvidence.result
  SolanaLift.SolanaSquared.Whole.MultiReceipt.taken SolanaLift.SolanaSquared.Whole.OpeningBroke.not_of_clean
  SolanaLift.SolanaSquared.Whole.Presented.shown SolanaLift.SolanaSquared.Whole.MultiReceipt.shown
  SolanaLift.SolanaSquared.Whole.MultiReceipt.proved
