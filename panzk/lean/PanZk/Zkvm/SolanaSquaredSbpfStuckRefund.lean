-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfStuckReader

/-! The same discharge pays the BACK crossing and justifies the one
refund action in replay. The refund address comes from the crossing
committed by the caller, paired with the proved message digest. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Closing

set_option autoImplicit false

/-- Use the singleton at the step where its root matches. Credit never
persists and the exit is for this inbox index and this full amount. -/
theorem refund_step {H : Comp} {Q : Asked} {E : Type} {cfg : Config} {be : Backend E}
    {load : Loader} {law : Mempool.Law} {s : L2State} {c : Cx}
    {inst pre post payer salt back : Dg} {amount : Word} {p : E}
    (zero : Successes load law)
    (batch : StuckBatch H Q (withRefusals H Q cfg load be) inst pre post 1#64
      [.stuck (rootOf H s) payer salt amount kCall p])
    (rel : Rel H Q c s) (low : ChainIn H Q Dg.zero (accBlocks c))
    (high : ChainIn H Q Dg.zero (topBlocks H c))
    (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (small : amount.toNat < lim)
    (pair : Q back salt) (next : cfg.deposits[s.inbox]? = some (entryOf payer salt amount kCall)) :
    let claim := chain H (stuckOf (rootOf H s) payer salt amount kCall)
    let verifier := withRefusals H Q cfg load be
    post = H pre claim ∧ Held H Q verifier inst claim ∧
    Step H Q 17 c
      { claims := [claim], deposits := [⟨payer, amount, kCall, carried H back salt⟩],
        exits := [givenBack back amount c.inbox], acts := 1 }
      { c with inbox := c.inbox + 1#64 } ∧
    Mempool.Took cfg verifier law s [.refund (entryOf payer salt amount kCall)] (Mempool.back s) := by
  classical
  obtain ⟨r, k, m, n, e, _, eq, ok, hashed, _, after⟩ := batch
  simp only [List.cons.injEq, Discharge.stuck.injEq] at eq
  obtain ⟨⟨rfl, rfl, rfl, rfl, _, rfl⟩, _⟩ := eq
  refine ⟨after.symm, Discharge.held ok hashed, ?_, ?_⟩
  · have asked : ChainIn H Q Dg.zero (stuckOf (rootOf H s) payer salt amount kCall) := hashed.claim
    rw [rel.root] at asked ⊢
    exact .bounce _ _ _ _ _ _ (.inl rfl) idle room small pair low high asked
  · have refused : Refused H Q cfg load (wide (rootOf H s)) (entryOf payer salt amount kCall) :=
      of_decide_eq_true ok
    obtain ⟨v, msg, credit, call, failed⟩ := refused.refund zero rel.good rel.within (rel.rootIn low high)
    refine .returned _ msg next call ?_ ?_ (.done _)
    · intro u other
      rw [credit] at other
      cases other
      exact failed
    · simp [apply, next, call, Mempool.back]

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChipletSound (Stmt)
open PanZk.Zkvm.SbpfSparseSound (sparseRoot sparseBlocks sparseProgDigest touchedDigest tapeDigest numTouched)

/-- The successful side of replay on the loader's fragment. The
statement opens the zero-exit root in region 25. Its code and initial
memory must match the invocation loaded for the credited state and the
digest checked by this run. No final machine state is supplied. -/
structure SuccessOpening (H : Comp) (Q : Asked) (sponge : SpongeRel)
    (load : Loader) (v : L2State) (msg : Digest) where
  mem : Heap
  inst : Dg
  manifest : Manifest mem sponge inst
  p : Word
  claim : Dg
  next : Word
  run : JoinedRun H Q mem sponge p claim next
  salt : wide run.effects.salt = msg
  invocation : Invocation
  loaded : load v (wide run.effects.salt) = some invocation
  st : Stmt
  fits : invocation.Matches st
  sized : st.Sized
  zero : st.exitCode = 0#64
  root : dgToDig (executionRootSpec H run.machine.program run.machine.rows run.machine.calls
    (run.machine.hdr.getD 39 0#64) run.inputLen (run.advice.getD 3 0#64) (run.machine.hdr.getD 18 0#64)) =
    sparseRoot st (compToH H) (dgToDig Dg.zero)
  clean : ¬ SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero))

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {load : Loader} {law : Mempool.Law}

/-- Assemble the successful opening from the fields of the existing
message and its sparse statement. The successful machine fixes the
exit word at zero. The digest comparison includes the actual tape. -/
def JoinedRun.successOpening {mem : Heap} {p next : Word} {claim inst : Dg}
    (r : JoinedRun H Q mem sponge p claim next) (manifest : Manifest mem sponge inst)
    {v : L2State} {i : Invocation} (loaded : load v (wide r.effects.salt) = some i)
    {st : Stmt} (fits : i.Matches st) (size : st.Sized) (zero : st.exitCode = 0#64)
    (regs : st.regs 1 = 0x400000000#64 ∧ (∀ j, 2 ≤ j → j ≤ 9 → st.regs j = 0#64) ∧ st.regs 10 = 0x200001000#64)
    (heap : st.heapLen = 32768#64) (height : st.height = 1#64)
    (program : r.machine.program = digToDg (sparseProgDigest st (compToH H)))
    (rows : r.machine.rows = digToDg (touchedDigest st (compToH H)))
    (calls : r.machine.calls = digToDg (tapeDigest st (compToH H)))
    (stack : r.machine.hdr.getD 39 0#64 = st.stackLen) (len : r.inputLen = st.inputLen)
    (cu : r.advice.getD 3 0#64 = st.cuUsed) (count : r.machine.hdr.getD 18 0#64 = numTouched st)
    (clean : ¬ SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero))) :
    SuccessOpening H Q sponge load v (wide r.effects.salt) := by
  refine ⟨mem, inst, manifest, p, claim, next, r, rfl, i, loaded, st, fits, size, zero, ?_, clean⟩
  have root := executionRootWithExitSpec_eq_sparseRoot H st regs heap height
  rw [zero] at root
  rw [program, rows, calls, stack, count, len, cu]
  exact root

theorem SuccessOpening.returns_zero {v : L2State} {msg : Digest} {i : Invocation}
    (o : SuccessOpening H Q sponge load v msg) (hs : IsComp H Q sponge)
    (loaded : load v msg = some i) : i.returns 0#64 := by
  rw [← o.salt] at loaded
  rw [Option.some.inj (loaded.symm.trans o.loaded), ← o.zero]
  exact (Invocation.checked hs (even_of_and1 o.run.machine.checked.even)
    (o.run.sparse o.manifest.tabs) o.fits o.sized
    ((congrArg dgToDig o.run.machine.root).trans o.root)).resolve_right o.clean

/-- Only successful messages on which the loader is defined need
openings. The effect of success remains the original law's. -/
theorem Successes.of_joined (hs : IsComp H Q sponge)
    (receipts : ∀ v m u, (load v m).isSome = true → law v m = some u →
      Nonempty (SuccessOpening H Q sponge load v m)) : Successes load law := by
  intro v m i u loaded success
  obtain ⟨o⟩ := receipts v m u (by rw [loaded]; rfl) success
  exact o.returns_zero hs loaded

/-- Consume the public execution batch at the matching step, without
assuming which branch it took. The step and replay use the same deposit. -/
theorem refund_of_execution {E : Type} {cfg : Config} {be : Backend E}
    {s : L2State} {c : Cx} {inst pre payer salt back : Dg} {amount : Word} {ds : List (Discharge E)}
    (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q)
    (receipts : ∀ v m u, (load v m).isSome = true → law v m = some u →
      Nonempty (SuccessOpening H Q sponge load v m))
    (opened : ChainIn H Q Dg.zero (stuckOf (rootOf H s) payer salt amount kCall))
    (asked : Q pre (chain H (stuckOf (rootOf H s) payer salt amount kCall)))
    (batch : ExecutionBatch H Q (withRefusals H Q cfg load be) inst pre
      (H pre (chain H (stuckOf (rootOf H s) payer salt amount kCall))) 1#64 ds)
    (rel : Rel H Q c s) (low : ChainIn H Q Dg.zero (accBlocks c))
    (high : ChainIn H Q Dg.zero (topBlocks H c))
    (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (small : amount.toNat < lim)
    (pair : Q back salt) (next : cfg.deposits[s.inbox]? = some (entryOf payer salt amount kCall)) :
    let claim := chain H (stuckOf (rootOf H s) payer salt amount kCall)
    let verifier := withRefusals H Q cfg load be
    (∃ p, ds = [.stuck (rootOf H s) payer salt amount kCall p]) ∧ Held H Q verifier inst claim ∧
    Step H Q 17 c
      { claims := [claim], deposits := [⟨payer, amount, kCall, carried H back salt⟩],
        exits := [givenBack back amount c.inbox], acts := 1 }
      { c with inbox := c.inbox + 1#64 } ∧
    Mempool.Took cfg verifier law s [.refund (entryOf payer salt amount kCall)] (Mempool.back s) := by
  obtain ⟨p, same, stuck⟩ := batch.at_refund nb opened asked
  exact ⟨⟨p, same⟩, (refund_step (Successes.of_joined hs receipts) stuck rel low high idle room small pair next).2⟩

#assert_std_axioms refund_step JoinedRun.successOpening SuccessOpening.returns_zero Successes.of_joined refund_of_execution

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
