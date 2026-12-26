-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Solana
import SolanaLift.Whole.Witness

/-!
# The day of deployment meets what is taken for granted

`a_first_day`: a chain on which the program was just deployed, and nothing has run yet, meets every premise of `solana_squared_holds`, with a runtime from then on that has the specification's hash and the specification's addresses. So no
two of the premises contradict each other. It has no vault yet, and the statement says nothing of it; a vault that opened, took an entry and ended is in the world of `Whole/Witness`, whose runs are the model's (`a_world`).
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit
open SolanaLift.Ran (accOf accOf_shows accOf_sound worldOf dgK keyOfDg anyDay chainOf ShowsA)
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)
open PanZk.Zkvm.Samasika.Finality (toyTable toyOff)
open Dsig.Piop

set_option autoImplicit false

/-- An account in a memory of its own is there, whole. -/
theorem accOf_full {a : Svm.Account} (h1 : a.lamports < 2 ^ 64) (h2 : a.data.size ≤ Svm.maxPermittedDataLength) : Full (accOf a) := by
  have m : Svm.maxPermittedDataLength = 10485760 := rfl
  have sh := accOf_shows h1 h2
  have so := accOf_sound a
  have e : accOf a = ⟨memWith (Ran.headed a), input⟩ := by unfold accOf; rw [ite_eq_left h2]
  have ln := sh.len_eq
  refine ⟨so.flat, ⟨so.low, so.high⟩, by rw [ln]; have : maxLen = 16777216 := rfl; omega, ?_⟩
  rw [ln, e]
  have short : (Ran.headed a).length < 2 ^ 31 := by rw [Ran.headed_length]; omega
  intro i hi
  have := (mem_byte short (i := 40 + i) (by rw [Ran.headed_length]; omega)).2
  rwa [ofNat_add, show input + aOwner + i = input + (40 + i) by have : aOwner = 40 := rfl; omega]

/-- The clock of the slot `t`. -/
def clockOf (t : Nat) : Svm.ClockSysvar := ⟨t, 0, 0, 0, 0⟩
/-- The rent schedule charges 3,480 lamports per byte per year.
Two years' rent makes an account exempt. -/
def firstRent : Svm.RentSysvar := ⟨3480, 0x4000000000000000, 50⟩

/-- The chain of slot `t` uses the specification's hash and addresses. -/
def solanaAt (t : Nat) : Chain := chainOf (clockOf t) firstRent (by decide +kernel) (by decide +kernel)

/-- An address is found by the chain when the specification finds it. -/
theorem derived_same (t : Nat) (I : Dg) (seeds : List (List UInt8)) (x : Dg) : Derived ((solanaAt t).run I) I seeds x ↔ Derived anyDay I seeds x := by
  have one : ∀ (p : UInt64) (l : List (UInt64 × UInt64)) (q : UInt64) (g g' : GuestMem), Tell g p l →
      ((solanaAt t).run I sysFindPda [p, .ofNat l.length, q, .ofNat pdaAt, .ofNat bumpAt] g = some (0, g') ↔ anyDay sysFindPda [p, .ofNat l.length, q, .ofNat pdaAt, .ofNat bumpAt] g = some (0, g')) := fun p l q g g' tl => by
    have sr : ∀ (I : Dg) (s : List (List UInt8)), (solanaAt t).find I s = Ran.search I s := Ran.search_is (solanaAt t) rfl
    constructor
    · intro h
      obtain ⟨-, F, h⟩ := run_some h
      rw [does_find] at h
      show Ran.runtimeOf _ _ _ sysFindPda _ g = _
      rw [Ran.runtime_goes (by decide) F, Ran.plain_find]
      unfold Ran.doFind
      obtain ⟨l', e, h⟩ := Option.bind_eq_some_iff.1 h
      rw [e]
      simp only [Option.bind_some]
      split at h
      · rename_i r
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
        rw [ite_eq_left r, ← sr, hy]
        dsimp only
        rw [h]; rfl
      · cases h
    · intro h
      obtain ⟨F, h⟩ := Ran.runtime_some (by decide) h
      rw [Ran.plain_find] at h
      unfold Ran.doFind at h
      refine run_goes F ?_
      rw [does_find]
      obtain ⟨l', e, h⟩ := Option.bind_eq_some_iff.1 h
      rw [e]
      simp only [Option.bind_some]
      split at h
      · rename_i r
        rw [ite_eq_left r, sr]
        split at h
        · rename_i y hy
          rw [hy]
          obtain ⟨m, h, e'⟩ := Option.map_eq_some_iff.1 h
          cases e'
          exact h
        · cases h
      · cases h
  unfold Derived
  constructor
  · rintro ⟨g, g', p, l, h1, h2, h3, h4, h5⟩
    exact ⟨g, g', p, l, h1, h2, h3, (one _ l p g g' h2).1 h4, h5⟩
  · rintro ⟨g, g', p, l, h1, h2, h3, h4, h5⟩
    exact ⟨g, g', p, l, h1, h2, h3, (one _ l p g g' h2).2 h4, h5⟩

section
variable {E M : Type} [LawfulIntegralDomain E] [DecidableEq E]

set_option maxRecDepth 2048 in
/-- Without a read-only segment the ELF has a 64-byte header and one
56-byte program header. -/
private theorem directElfSize (b : ByteArray) :
    (writeElf .v3 b ⟨#[]⟩ 0).size = 120 + b.size := by
  have no : (!(⟨#[]⟩ : ByteArray).isEmpty) = false := rfl
  simp only [writeElf, no, Bool.false_eq_true, ite_false, ElfWrite.pushLoadHeader,
    ElfWrite.pushU16LE, ElfWrite.pushU32LE, ElfWrite.pushU64LE,
    ByteArray.size_append, ByteArray.size_push] <;> rfl

set_option maxHeartbeats 1500000 in
private theorem directAssemblySize {fs : List Code} {out : Assembled}
    (h : assemble fs ⟨#[]⟩ = .ok out) :
    out.elf.size = 120 + (fs.map Code.size).sum * 8 := by
  have slots (at_ : Nat → Nat) (xs : List Code) :
      (xs.flatMap (Code.whole at_)).length = (xs.map Code.size).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, Code.whole_length, ih,
        List.map_cons, List.sum_cons]
  have fileSize (p : VerifiedProgram) (ins : p.insns = (text fs).toArray) :
      (writeElf .v3 (Trjitt.Lcnf.encodeProgramText p) ⟨#[]⟩ 0).size =
        120 + (fs.map Code.size).sum * 8 := by
    rw [directElfSize, Trjitt.Lcnf.encodeProgramText_size, ins, List.size_toArray, text, slots]
  let bare : VerifiedProgram :=
    { version := .v3, entryPc := 0, numSlots := (text fs).toArray.size,
      insns := (text fs).toArray, isLeader := #[], blocks := #[], pcToBlock := #[] }
  unfold assemble at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · exact (congrArg (fun x : Assembled => x.elf.size) (Except.ok.inj h)).symm.trans
      (fileSize bare rfl)
  · cases h

set_option maxHeartbeats 2000000 in
/-- The program fits in one account. The kernel computes the sum of
the function sizes, without parsing or verifying a second copy. -/
theorem build_fits_account {out : Assembled} (b : build = .ok out) :
    out.elf.size ≤ Svm.maxPermittedDataLength := by
  unfold build buildOf at b
  split at b
  · rw [directAssemblySize b]
    kernel_decide
  · cases b

/-- A direct Loader v2 deployment. The program account itself holds
the ELF and every other account is empty. -/
def firstBank (out : Assembled) (k : Svm.Pubkey) : Svm.Account :=
  if k = keyOfDg progK then
    { owner := Svm.Pubkey.bpfLoader, executable := true,
      lamports := 2 * (out.elf.size + 128) * 3480, data := out.elf }
  else Svm.emptyAccount

theorem firstBank_installed (out : Assembled) :
    Installed out (keyOfDg progK) (firstBank out) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [firstBank] <;> omega

private theorem firstBank_small {out : Assembled} (fits : out.elf.size ≤ Svm.maxPermittedDataLength) :
    2 * (out.elf.size + 128) * 3480 < 2 ^ 62 := by
  change out.elf.size ≤ 10485760 at fits
  omega

/-- The rent is computed on the actual ELF length, without wraparound. -/
theorem firstBank_exempt {out : Assembled} (fits : out.elf.size ≤ Svm.maxPermittedDataLength) :
    (firstBank out (keyOfDg progK)).lamports =
      Svm.rentExemptMinimum firstRent (firstBank out (keyOfDg progK)).data.size := by
  unfold firstBank
  rw [ite_eq_left rfl]
  show 2 * (out.elf.size + 128) * 3480 = (2 * (out.elf.size + 128) * 3480) % 2 ^ 64
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (firstBank_small fits) (by decide))).symm

/-- The runtime selects the bytes in this account, without consulting a
second address or the slot of an upgrade. -/
theorem Installed.image {out I B} (h : Installed out I B) (env : Svm.ExecEnv) (t : Svm.TxnCtx) :
    env.bpfImage? t (B I) = some (B I) := by
  have ne : (B I).owner ≠ Svm.Pubkey.bpfLoaderUpgradeable := by
    rw [h.owner]
    decide +kernel
  simp [Svm.ExecEnv.bpfImage?, ne]

/-- Loading the installed account succeeds exactly when the runtime
parses the emitted bytes and accepts the resulting instructions under
the requested features. -/
theorem Installed.loaded_iff {out I B} (h : Installed out I B)
    (f : Svm.FeatureSet) (l : Svm.Elf.Loaded) :
    Svm.loadProgram f (B I) = some l ↔
      Svm.Elf.load (Svm.Elf.configFor f false) out.elf = .ok l ∧ l.valid f false = true := by
  have ne : Svm.Pubkey.bpfLoader ≠ Svm.Pubkey.bpfLoaderUpgradeable := by decide
  have fromFile : Svm.loadProgram f (B I) =
      (Svm.Elf.load (Svm.Elf.configFor f false) out.elf).toOption.bind
        (fun x => if x.valid f false then some x else none) := by
    simp [Svm.loadProgram, h.owner, h.bytes, ne]
  rw [fromFile]
  cases Svm.Elf.load (Svm.Elf.configFor f false) out.elf with
  | error _ => simp [Except.toOption]
  | ok x =>
    by_cases eq : x = l
    · subst x
      cases hv : l.valid f false <;> simp [Except.toOption, hv]
    · cases hv : x.valid f false <;> simp [Except.toOption, hv, eq]

/-- At the first day's address, a transaction that lists the installed
account dispatches the runtime-validated program from these exact bytes
with the current ABI. -/
theorem Installed.dispatch {out B} (h : Installed out (keyOfDg progK) B)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (cu : Nat)
    (key : t.programKey? instr = some (keyOfDg progK))
    (account : t.accounts[instr.programIdx]? = some (B (keyOfDg progK)))
    (l : Svm.Elf.Loaded)
    (load : Svm.Elf.load (Svm.Elf.configFor env.features false) out.elf = .ok l)
    (valid : l.valid env.features false = true) :
    Svm.dispatch invoke env t instr cu =
      Svm.bpfExecute invoke env { t with returnData := {} } instr cu
        ⟨l, l.toProgram env.features⟩ false := by
  have ready := (h.loaded_iff env.features l).2 ⟨load, valid⟩
  have plain : Svm.precompiles.contains (keyOfDg progK) = false := by decide +kernel
  have loader : Svm.bpfLoaders.contains Svm.Pubkey.bpfLoader = true := by decide
  have current : Svm.Pubkey.bpfLoader ≠ Svm.Pubkey.bpfLoaderDeprecated := by decide
  refine Svm.dispatch_bpf ?_ invoke cu
  unfold Svm.ExecEnv.bpfTarget?
  rw [key, account]
  simp only [plain, h.owner, loader, h.image, Svm.readyProgram, ready, current,
    decide_false, Option.bind_some, Option.map_some] <;> rfl

/-- A trailing byte invalidates the deployment even with the same
loader, funding and executable bit. -/
#tooth tooth_changed_image : ∀ {out I B}, Installed out I B →
    ¬ Installed out I (fun k => if k = I then
      { B k with data := (B k).data.push 0 } else B k) := by
  intro out I B installed wrong
  have bad : (B I).data.push 0 = out.elf := by simpa using wrong.bytes
  have sz := congrArg ByteArray.size (bad.trans installed.bytes.symm)
  rw [ByteArray.size_push] at sz
  omega

theorem firstBank_fit {out : Assembled} (fits : out.elf.size ≤ Svm.maxPermittedDataLength) :
    Ran.Fit (firstBank out) ∧ ∀ k, (firstBank out k).lamports < 2 ^ 62 := by
  constructor
  · intro k
    unfold firstBank
    split
    · exact ⟨Nat.lt_trans (firstBank_small fits) (by decide), fits⟩
    · decide
  · intro k
    unfold firstBank
    split
    · exact firstBank_small fits
    · decide

theorem firstBank_none (out : Assembled) (k : Svm.Pubkey) :
    (firstBank out k).owner ≠ keyOfDg progK := by
  unfold firstBank
  split
  · show Svm.Pubkey.bpfLoader ≠ keyOfDg progK
    decide +kernel
  · show Svm.Pubkey.systemProgram ≠ keyOfDg progK
    decide +kernel

/-- The deployment of the file `out`, on its first day. -/
noncomputable def firstDeployment (out : Assembled) (room : Room E) (reading : Reading) : Deployment E Nat M where
  base := { there out Ran.keccak (fun _ _ => 0) room reading [] (worldOf (firstBank out)) with
    vaults := fun _ => False
    now := 0
    later := fun t => (solanaAt t).run progK
    machine := fun t => handlerOf ((solanaAt t).run progK) fun _ _ => 0
    rate := (solanaAt 0).rate
    years := (solanaAt 0).years }
  address := keyOfDg progK
  history := []
  bank := firstBank out

/-- The first day has a rent-exempt executable account at the program
address, with the emitted bytes, before any vault is opened. -/
theorem a_first_day {out : Assembled} (b : build = .ok out)
    (room : Room E) (reading : Reading) :
    let d := firstDeployment (M := M) out room reading
    Assumes d ∧ Installed out d.address d.bank ∧
    (d.bank d.address).lamports = Svm.rentExemptMinimum firstRent (d.bank d.address).data.size ∧
    (∀ (env : Svm.ExecEnv) (t : Svm.TxnCtx), env.bpfImage? t (d.bank d.address) = some (d.bank d.address)) ∧
    ∀ f l, Svm.loadProgram f (d.bank d.address) = some l ↔
      Svm.Elf.load (Svm.Elf.configFor f false) out.elf = .ok l ∧ l.valid f false = true := by
  have fits := build_fits_account b
  refine ⟨?_, firstBank_installed out, firstBank_exempt fits, (firstBank_installed out).image,
    (firstBank_installed out).loaded_iff⟩
  obtain ⟨small, low⟩ := firstBank_fit fits
  have pk : dgK (keyOfDg progK) = progK := Ran.dgK_keyOf _
  refine
    { emitted := b
      program_ := by show dgK (keyOfDg progK) ≠ _; rw [pk]; decide
      one := fun _ h => h.elim
      system := fun _ h => h.elim
      few := by show 0 < 2 ^ 36; decide
      soon := by show 0 < 2 ^ 62; decide
      accounts := fun k => ⟨accOf_full (small (keyOfDg k)).1 (small (keyOfDg k)).2, fun z hz => ?_⟩
      up := fun t _ lt => ?_
      genesis := fun r hr => absurd hr List.not_mem_nil
      shown := fun r hr => absurd hr List.not_mem_nil
      certified := fun r hr => absurd hr List.not_mem_nil
      indexed := fun r hr => absurd hr List.not_mem_nil
      carried := fun _ _ _ _ c => by cases c
      third := fun _ => by show toyTable.Third toyOff; decide
      votes := fun _ => ⟨fun _ _ _ _ _ h _ => absurd h Bool.false_ne_true, fun _ _ _ _ h => absurd h Bool.false_ne_true, fun _ _ _ _ _ _ _ h _ _ => absurd h Bool.false_ne_true⟩
      signs := fun _ _ _ h => h.elim
      happened := .deployed 0 small (firstBank_none out) (fun _ h => h.elim) (firstBank_installed out)
      instructions := fun _ h => h.elim }
  · obtain ⟨y, h1, h2⟩ := (accOf_shows (small (keyOfDg k)).1 (small (keyOfDg k)).2).lamports
    cases (h1.symm.trans hz)
    rw [h2]
    exact low _
  · have ts : (solanaAt t).slot.toNat = t := by show (UInt64.ofNat t).toNat = t; rw [UInt64.toNat_ofNat']; omega
    show Setup.Up _ t
    have p : (firstDeployment (E := E) (M := M) out room reading).setup.program = progK := pk
    refine ⟨?_, run_serves, by rw [p]; exact run_pays, run_rents⟩
    rw [p]
    exact ⟨run_tidy, run_system, run_hashes, answers_handlerOf _ _, fun s h => (run_tells h).trans ts, run_priced, fun seeds x => derived_same t progK seeds x⟩
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.build_fits_account SolanaLift.SolanaSquared.Whole.firstBank_installed SolanaLift.SolanaSquared.Whole.firstBank_fit
  SolanaLift.SolanaSquared.Whole.firstBank_exempt SolanaLift.SolanaSquared.Whole.Installed.image SolanaLift.SolanaSquared.Whole.tooth_changed_image
  SolanaLift.SolanaSquared.Whole.Installed.loaded_iff SolanaLift.SolanaSquared.Whole.Installed.dispatch
  SolanaLift.SolanaSquared.Whole.firstBank_none SolanaLift.SolanaSquared.Whole.a_first_day
