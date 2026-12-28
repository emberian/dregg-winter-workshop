-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRoots
import PanZk.Zkvm.SbpfSparseSound.WholeBook
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook

/-! A checked sparse execution can justify a refund only on the invocation
that replay loads for this very message after credit. Fuel is existential
on both sides. An error or a prefix that exhausted its fuel proves nothing. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Stmt HasWord servedSys isRecorded)
open PanZk.Zkvm.SbpfWordSem (Cfg St SysCfg Bytes runRec)
open PanZk.Zkvm.SbpfSparseSound (sparseRoot sparseBlocks sparseCallBook_run_sound)

set_option autoImplicit false

/-- All inputs of a run with an empty call tape. -/
structure Invocation where
  machine : Cfg
  code : Word → Word
  ro : Bytes
  sys : SysCfg
  start : St

def Invocation.returns (i : Invocation) (exit : Word) : Prop :=
  ∃ (fuel : Nat) (last : St),
    runRec i.machine i.code i.ro isRecorded (servedSys i.machine i.sys i.ro) fuel i.start [] = some last ∧
    last.regs 0 = exit

private theorem run_unique (i : Invocation) {a b : St} :
    ∀ (f g : Nat) (s : St),
      runRec i.machine i.code i.ro isRecorded (servedSys i.machine i.sys i.ro) f s [] = some a →
      runRec i.machine i.code i.ro isRecorded (servedSys i.machine i.sys i.ro) g s [] = some b → a = b
  | 0, _, _, h, _ => by simp [runRec] at h
  | _ + 1, 0, _, _, h => by simp [runRec] at h
  | f + 1, g + 1, s, ha, hb => by
    rw [runRec] at ha hb
    split at ha <;> rename_i h <;> rw [h] at hb
    · simp only [List.tail_nil, ite_self] at ha hb
      exact run_unique i f g _ ha hb
    · exact Option.some.inj (ha.symm.trans hb)
    · contradiction

theorem Invocation.unique {i : Invocation} {a b : Word} (ha : i.returns a) (hb : i.returns b) : a = b := by
  obtain ⟨f, x, hx, rfl⟩ := ha
  obtain ⟨g, y, hy, rfl⟩ := hb
  rw [run_unique i f g i.start hx hy]

/-- Match a statement with the loaded program, budget and concrete input memory. -/
structure Invocation.Matches (i : Invocation) (st : Stmt) : Prop where
  machine : i.machine = st.cfg 200000#64
  code : i.code = st.codeWord
  budget : st.cuUsed.toNat ≤ (200000#64).toNat
  height : i.sys.stackHeight = st.height
  aligned : i.sys.inputHostBase % 4 = 0
  ro : st.RoIs i.ro
  words : ∀ t ∈ st.dict, HasWord st.inputLen i.start.mem t.addr t.before
  start : st.Starts i.start.mem i.start
  tape : st.tape = []

theorem Invocation.checked {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {base ret : Word} (hs : IsComp H Q sponge) (even : base.getLsbD 0 = false)
    (ran : SparseLifted mem sponge base ret) {i : Invocation} {st : Stmt} (fits : i.Matches st)
    (size : st.Sized) (root : dgToDig (recAt mem (base + ret)) = sparseRoot st (compToH H) (dgToDig Dg.zero)) :
    i.returns st.exitCode ∨ SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (dgToDig Dg.zero)) := by
  obtain ⟨fi, fo, bound, run⟩ := ran
  rcases sparseCallBook_run_sound (isHash_of_isComp hs) st size bound run
    ((rec4_shifted_eq even).trans root) with done | clash
  · obtain ⟨fuel, last, e, out, _⟩ := done.2 _ i.sys i.ro _ i.start fits.budget fits.height fits.aligned fits.ro fits.words fits.start
    rw [fits.tape] at e
    refine .inl ⟨fuel, last, ?_, out⟩
    rw [fits.machine, fits.code]
    exact e
  · exact .inr clash

/-- The loader reads the credited state and the digest of the posted bytes.
An accepted execution on this fragment must return zero. This leaves the
effect of a successful execution to the ordinary execution backend. -/
abbrev Loader := L2State → Digest → Option Invocation

def Successes (load : Loader) (law : Mempool.Law) : Prop :=
  ∀ v m i u, load v m = some i → law v m = some u → i.returns 0#64

/-- There is an actual terminating invocation. For each opening of the
claimed root the credit must succeed and the loader must select exactly it. -/
def Refused (H : Comp) (Q : Asked) (cfg : Config) (load : Loader) (r : Digest) (d : Deposit) : Prop :=
  ∃ (m : Digest) (i : Invocation) (exit : Word), d.call = some m ∧ i.returns exit ∧ 0 < exit.toNat ∧
    ∀ s, Good s → StateIn H Q s → RootIn H Q s → wide (rootOf H s) = r →
      ∃ v, Mempool.credit cfg s d = some v ∧ load v m = some i

open Classical in
noncomputable def withRefusals {E : Type} (H : Comp) (Q : Asked) (cfg : Config) (load : Loader)
    (be : Backend E) : Backend E :=
  { be with stuck := fun r d _ => decide (Refused H Q cfg load r d) }

variable {H : Comp} {Q : Asked} {cfg : Config} {load : Loader}
  {law : Mempool.Law} {s : L2State} {d : Deposit}

theorem Refused.refund (r : Refused H Q cfg load (wide (rootOf H s)) d) (zero : Successes load law)
    (good : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) :
    ∃ v m, Mempool.credit cfg s d = some v ∧ d.call = some m ∧ law v m = none := by
  obtain ⟨m, i, exit, call, ran, pos, same⟩ := r
  obtain ⟨v, c, loaded⟩ := same s good w ri rfl
  refine ⟨v, m, c, call, ?_⟩
  cases e : law v m with
  | none => rfl
  | some u =>
    have eq := Invocation.unique (i := i) ran (zero _ _ _ _ loaded e)
    rw [eq] at pos
    exact absurd pos (by decide)

/-- Crediting the posted funds and running the program have no persistent
effect on a failed call. The inbox moves by exactly one. -/
theorem Refused.replay (r : Refused H Q cfg load (wide (rootOf H s)) d) (zero : Successes load law)
    (good : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) :
    Mempool.replay cfg law s [d] = { s with inbox := s.inbox + 1 } := by
  obtain ⟨v, m, credit, call, fail⟩ := r.refund zero good w ri
  simp [Mempool.replay, Mempool.take, credit, call, fail, Mempool.back]

theorem withRefusals_honest {E : Type} (be : Backend E) (zero : Successes load law) :
    Book.Honest H Q cfg (withRefusals H Q cfg load be) law := by
  classical
  intro s d p good w ri _ accepted
  have r : Refused H Q cfg load (wide (rootOf H s)) d := of_decide_eq_true accepted
  exact .inr (.inl (r.refund zero good w ri))

#assert_std_axioms Invocation.unique Invocation.checked Refused.refund Refused.replay withRefusals_honest

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
