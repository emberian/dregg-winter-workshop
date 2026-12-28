-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRun
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccount
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWallet
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLookup
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceProgram
import PanZk.Zkvm.SolanaSquaredSbpfStuckDischarge
import PanZk.Zkvm.SolanaSquaredClosingTree

/-! Read an individual nonzero exit and specialize the closing's failed
message reader to a loader. The loader supplies a concrete invocation and
statement, with their input and code. Its contract contains no conclusion
about termination, exit status, refund, or backend acceptance. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Stmt)
open PanZk.Zkvm.SbpfSparseSound (sparseProgDigest touchedDigest tapeDigest numTouched sparseBlocks)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {cfg : Config} {load : Loader} {mem : Heap}
  {sponge : SpongeRel} {p next : Word} {claim : Dg}

private theorem payer_bound {Program Curve : RegionPost} {cs : List Word} {v : AccountView}
    (rd : AccountRead mem Program 0#64 p cs v) (access : AccountAccess Curve v) :
    (mem ((mem (mem (p + 3#64)).1).1 + 9#64)).1.toNat < 2^57 := by
  have addr : v.cells = (mem (mem (p + 3#64)).1).1 := by simpa using rd.record.1
  have bal := access.balance
  rw [AccountView.lam, rd.b, addr] at bal
  exact bal

/-- The balance constrained by the failure opening is the one checked
by the first iteration of the account walk at the actual arg0. -/
theorem RefusedRun.balance (r : RefusedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) :
    (mem ((mem (r.advice.getD 6 0#64)).1 + 9#64)).1.toNat < 2^57 := by
  have accounts := account_provides (mem := mem) hs hp program_provides curve_provides
  have checked := r.effects.accounts.use (Provides.restrict accounts (fun _ hc => hc.1)) rfl
  have ptr : r.advice.getD 6 0#64 = (mem (p + 3#64)).1 := by
    rw [r.read]
    exact (heapWords_getD mem p 9 3 (by decide)).1
  rw [ptr]
  cases checked with
  | finish rd access _ _ _ _ => exact payer_bound rd access
  | more rd access _ _ _ _ => exact payer_bound rd access

/-- Match each component of the sparse execution root. In particular the
exit in the candidate statement must equal the value the book hashed. -/
structure RefusedRun.Loaded (r : RefusedRun H Q mem sponge p claim next)
    (load : Loader) (i : Invocation) (st : Stmt) : Prop where
  matchesStmt : i.Matches st
  sized : st.Sized
  regs : st.regs 1 = 0x400000000#64 ∧ (∀ j, 2 ≤ j → j ≤ 9 → st.regs j = 0#64) ∧ st.regs 10 = 0x200001000#64
  heap : st.heapLen = 32768#64
  height : st.height = 1#64
  program : r.machine.program = digToDg (sparseProgDigest st (compToH H))
  words : r.machine.rows = digToDg (touchedDigest st (compToH H))
  tape : r.machine.calls = digToDg (tapeDigest st (compToH H))
  stack : r.machine.hdr.getD 39 0#64 = st.stackLen
  len : r.inputLen = st.inputLen
  cu : r.advice.getD 3 0#64 = st.cuUsed
  count : r.machine.hdr.getD 18 0#64 = numTouched st
  exit : r.advice.getD 17 0#64 = st.exitCode
  image : ∀ v : L2State, w64 v.slot = r.advice.getD 2 0#64 →
    get (wide (keyAtSpec mem (r.advice.getD 4 0#64) 0#64)) v.accounts =
      some (.svm ((mem ((mem (r.advice.getD 6 0#64)).1 + 9#64)).1.toNat + 5000) none (wide emptyData)) →
    load v (wide r.effects.salt) = some i

/-- The failure guard checked by the account walk applies to the exit
in the loaded statement, with exactly its advice pointers and salt. -/
theorem RefusedRun.Loaded.failedAt {r : RefusedRun H Q mem sponge p claim next}
    {i : Invocation} {st : Stmt} (m : r.Loaded load i st) :
    FailedAt H Q mem (keyAtSpec mem (r.advice.getD 4 0#64) 0#64)
      r.effects.salt (headDgOf (r.advice.drop 12)) (r.advice.getD 2 0#64)
      (r.advice.getD 6 0#64) st.exitCode claim := by
  rw [← m.exit]
  exact r.effects.refusal.failed

/-- A concrete sparse call sufficient for this exact singleton discharge.
The statement match equates fields of the statement checked by the sparse machine. -/
theorem RefusedRun.discharge {E : Type} (be : Backend E) (proof : E) (nb : ¬ Book.Broken H Q)
    (bc : BookCfg H Q cfg) (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (r : RefusedRun H Q mem sponge p claim 0#64)
    (ran : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret)
    {i : Invocation} {st : Stmt} (m : r.Loaded load i st)
    (inst acc : Dg) (asked : Q acc claim) :
    SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero)) ∨
    ∃ root : Dg, Closing.StuckBatch H Q (withRefusals H Q cfg load be)
      inst acc (H acc claim) 1#64
        [.stuck root (keyAtSpec mem (r.advice.getD 4 0#64) 0#64)
          r.effects.salt (headDgOf (r.advice.drop 12)).d kCall proof] := by
  refine m.failedAt.of_sparse be proof nb bc hs (even_of_and1 r.machine.checked.even) ran
    m.matchesStmt m.sized m.regs m.heap m.height ?_ (r.balance hs hp) m.image inst acc asked
  rw [← m.program, ← m.words, ← m.tape, ← m.stack, ← m.len, ← m.cu, ← m.count, ← m.exit]
  exact r.machine.root

/-- Use the count read by region 25 and the endpoint of the public
message walk. A sparse clash cannot be used to select a refund. -/
theorem RefusedRun.execution {E : Type} (be : Backend E) (proof : E) (nb : ¬ Book.Broken H Q)
    (bc : BookCfg H Q cfg) (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (r : RefusedRun H Q mem sponge p claim 0#64)
    (ran : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret)
    {i : Invocation} {st : Stmt} (m : r.Loaded load i st)
    (clean : ¬ SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero)))
    (inst acc post : Dg) (asked : Q acc claim) (endAt : H acc claim = post) :
    ∃ root : Dg, Closing.ExecutionBatch H Q (withRefusals H Q cfg load be)
      inst acc post (mem 0#64).1
        [.stuck root (keyAtSpec mem (r.advice.getD 4 0#64) 0#64)
          r.effects.salt (headDgOf (r.advice.drop 12)).d kCall proof] := by
  obtain ⟨root, batch⟩ := (r.discharge be proof nb bc hs hp ran m inst acc asked).resolve_left clean
  rw [r.effects.refusal.count, ← endAt]
  exact ⟨root, .inr batch⟩

theorem readsRefusal_of_loaded {E : Type} (be : Dg → Dg → Backend E) (proof : E)
    (nb : ¬ Book.Broken H Q) (bc : BookCfg H Q cfg)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (supply : ∀ (mem : Heap) (inst root : Dg) (p : Word) (claim : Dg)
      (r : RefusedRun H Q mem sponge p claim 0#64),
      p = (mem 0#64).2 → Deployment H Q mem root → Manifest mem sponge inst →
      Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr →
      ∃ i st, r.Loaded load i st ∧
        ¬ SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero))) :
    ReadsRefusal H Q sponge (fun inst root => withRefusals H Q cfg load (be inst root)) := by
  intro mem inst root acc p claim r first d manifest selected ran asked
  obtain ⟨i, st, m, clean⟩ := supply mem inst root p claim r first d manifest selected
  obtain ⟨_, batch⟩ := (r.discharge (be inst root) proof nb bc hs hp ran m inst acc asked).resolve_left clean
  exact ⟨_, batch⟩

/-- The same loader and message law justify the custody span's replay
premise after the tree has added its verifiers for nested ledgers. -/
theorem inside_refusals_honest {E : Type} (be : Dg → Backend E)
    (Says : Dg → (Nat → Word) → Prop) (inst : Dg)
    {law : Mempool.Law} (zero : Successes load law) :
    Book.Honest H Q cfg (Closing.insideBackend H Q
      (fun k => withRefusals H Q cfg load (be k)) Says inst) law :=
  withRefusals_honest (be inst) zero

#assert_std_axioms RefusedRun.balance RefusedRun.Loaded.failedAt RefusedRun.discharge
  RefusedRun.execution readsRefusal_of_loaded inside_refusals_honest

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
