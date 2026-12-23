-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.CallBookJoin

/-!
# A proved run is the same run on every layer

An account that leaves Solana for an instance settled on it is changed there by the program that owns it on Solana
(`PanZk.Zkvm.AccountHomes`). For that to mean what it means on Solana, the program must do to the same accounts the same thing in both
places. The runtimes differ in what they know beside the accounts: the clock and the other sysvars, stakes, the slot, the newest blockhash,
the programs a transaction loaded. `elsewhere env …` is `env` with all of those others.

`same_on_every_layer`: if one run is a proved statement of the book, and the program invoked nothing, then the runtime's outcome on the
other layer is equal: the accounts, the units, the result. The program cannot have asked for the clock, because the book serves no syscall
that gives it (`servedSys`) and no record answers for one (`PanZk.Zkvm.SbpfSysvarRecord.AnswersRent`), so a program that needs it has no proved run, and cannot be run on an
instance at all. The rent it may ask for, and an address of a program: then its run is the same where the rent is the same, by `PanZk.Zkvm.SbpfAddressRecord.runRec_answers`, which is about the word machine. Where a program
invokes another, the outcome is that of the callees, each of which is again such a run.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm PanZk.Zkvm.SbpfChipletSound Trjitt Svm SolanaLift.Cpi
open SolanaLift.Refine (RuntimeCertificate)

set_option autoImplicit false

/-- `env` on a layer that knows other things: only the features and the heap are the same. -/
def elsewhere (env : ExecEnv) (sysvars : SysvarCache) (stakes : EpochStakes) (slot : Nat) (programs : Array (Pubkey × Account))
    (blockhash : ByteArray × Nat) (migration : Option Nat) : ExecEnv where
  features := env.features
  heapSize := env.heapSize
  sysvars := sysvars
  epochStakes := stakes
  slot := slot
  executables := programs
  lastBlockhash := blockhash
  alpenglowMigrationSlot := migration

/-- Every byte of the input is a mapped byte of its word. -/
theorem wordLen_covers {n : Word} {j : Nat} (hj : j < n.toNat) (hn : n.toNat < 2 ^ 32) :
    ∃ k, k < wordLen n (SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 j)) ∧
      SbpfWordSem.inputBase + BitVec.ofNat 64 j = SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 j) + BitVec.ofNat 64 k := by
  have base : (SbpfWordSem.inputBase + BitVec.ofNat 64 j).toNat = 0x400000000 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; show (0x400000000 + _) % _ = _; omega
  have al := SbpfWordSem.alignW_toNat (SbpfWordSem.inputBase + BitVec.ofNat 64 j)
  refine ⟨j % 8, ?_, BitVec.eq_of_toNat_eq ?_⟩
  · unfold wordLen
    rw [al, base, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]
    split <;> omega
  · rw [base, BitVec.toNat_add, al, base, BitVec.toNat_ofNat]; omega

/-- What a statement says of the state its run ends in is all that the runtime reads of it. -/
theorem Ends.returned_eq {st : Stmt} {m : SbpfWordSem.Bytes} {s s' : SbpfWordSem.St} (h : Ends st m s) (h' : Ends st m s') (small : st.inputLen.toNat < 2 ^ 32)
    (f : FeatureSet) (lens : Array Nat) (instr : InstrInfo) (budget : Word) (t : TxnCtx) :
    returned f lens instr (st.cfg budget) t s = returned f lens instr (st.cfg budget) t s' := by
  have input : inputOf (st.cfg budget) s = inputOf (st.cfg budget) s' := by
    have same : ∀ j, j < st.inputLen.toNat → s.mem (SbpfWordSem.inputBase + BitVec.ofNat 64 j) = s'.mem (SbpfWordSem.inputBase + BitVec.ofNat 64 j) := by
      intro j hj
      by_cases d : ∀ w ∈ st.dict, w.addr ≠ SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 j)
      · rw [h.rest _ d, h'.rest _ d]
      · obtain ⟨w, mw, e⟩ : ∃ w ∈ st.dict, w.addr = SbpfWordSem.alignW (SbpfWordSem.inputBase + BitVec.ofNat 64 j) := by
          simpa using d
        obtain ⟨k, hk, eq⟩ := wordLen_covers hj small
        rw [eq, ← e]
        rw [← e] at hk
        rw [h.after w mw k hk, h'.after w mw k hk]
    unfold inputOf SbpfWordSem.readBytes
    congr 1
    exact List.map_congr_left fun j hj => same j (List.mem_range.1 hj)
  unfold returned
  rw [input, h.exitCode, h'.exitCode, h.cu, h'.cu]

/-- **The same run on every layer.** -/
theorem same_on_every_layer {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {t : TxnCtx}
    {instr : InstrInfo} {cu : Nat} {sr : Serialized} {st : Stmt} {budget : Word} {last : InvokeCtx}
    (r : StatesRun env free rc t instr cu sr st budget [] last) (pf : st.Proves) (small : st.inputLen.toNat < 2 ^ 32)
    (sysvars : SysvarCache) (stakes : EpochStakes) (slot : Nat) (programs : Array (Pubkey × Account)) (blockhash : ByteArray × Nat)
    (migration : Option Nat) :
    let env' := elsewhere env sysvars stakes slot programs blockhash migration
    bpfExecute (executeInstrN (free + 1) env') env' t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
  intro env'
  obtain ⟨sc, c, j, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := r.entry
  have rc' : StatesRun env' free (rc : RuntimeCertificate env'.features elf) t instr cu sr st budget [] (entryCtx env' t instr sr) :=
    { serialized := r.serialized, input := r.input, regions := r.regions, small := r.small, noVas := r.noVas, cu_lt := r.cu_lt
      heap := r.heap, heapMax := r.heapMax, units := r.units, covers := r.covers, between := r.between, cfgRel := r.cfgRel
      prog := r.prog, height := r.height, records := r.records, invokes := r.invokes
      entry := ⟨sc, c, j, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩
      callees := fun _ h => (nomatch h) }
  have here : last = entryCtx env t instr sr := (Option.some.inj h13).symm
  obtain ⟨s, e, ends⟩ := proved_invoking_refines r pf
  obtain ⟨s', e', ends'⟩ := proved_invoking_refines rc' pf
  refine e'.trans (Eq.trans ?_ e.symm)
  rw [here]
  exact (Ends.returned_eq ends ends' small _ _ _ _ _).symm

end SolanaLift.SbpfZkExec

#assert_std_axioms SolanaLift.SbpfZkExec.same_on_every_layer
