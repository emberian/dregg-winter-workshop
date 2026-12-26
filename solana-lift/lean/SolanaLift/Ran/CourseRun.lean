-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.History
import SolanaLift.Ran.InvokeRegs
import SolanaLift.Ran.PlainCalls
import SolanaLift.Vault.StmRun

/-!
# A run of the emitted file is a run of the machine of its proofs

`course_run`: when the specification runs the emitted file to its end with success, trjitt's machine accepts it (`Vault.Accepts`), from the same input, under the runtime that this run had (`Course.runtime`), and leaves the same memory.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm SolanaLift.Layout PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.Kit SolanaLift.Vault.Crossing SolanaLift.Vault.Life
open SolanaLift.Refine (idxOf)

set_option autoImplicit false

section
variable {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}

/-- What the check of the file says. -/
theorem alike_reads {f : Svm.FeatureSet} (h : Alike f out = true) {l : Svm.Elf.Loaded} (e : Svm.Elf.load (Svm.Elf.configFor f false) out.elf = .ok l) :
    Refine.ProgRel out.prog (l.toProgram f) ∧ Whole out.prog (l.toProgram f) ∧ out.prog.entryPc = 0 ∧ (l.image.extract 0 l.rodataSz).size + 8 ≤ 2 ^ 32 ∧
      ∀ (pc : Nat) (k : UInt32), out.prog.insns[pc]? = some (some (.callSyscall k)) → (k = sysInvoke ∨ k = returnDataKey) ∨ k ∈ plainKeys := by
  unfold Alike at h
  rw [e] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨Refine.progRelB_sound h1, wholeB_sound h2, h3, h4, fun pc k hk => ?_⟩
  obtain ⟨b, g⟩ := Array.getElem?_eq_some_iff.1 hk
  have := Array.all_eq_true.1 h5 pc b
  rw [g] at this
  simpa only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using this

theorem older {x : Event} (fc : Fair out Q I Vs x) (set : x.course.Set) (big : x.course.env.heapSize ≤ Svm.heapMax) (v3 : out.prog.version = .v3) : x.course.Older := by
  obtain ⟨P, -, -, ro, -⟩ := alike_reads fc.alike fc.file
  rw [← set.program] at P
  have v : x.course.rp.program.version = .v3 := by rw [P.version, v3]; rfl
  have va : x.course.rp.program.vasAdjust = false := by rw [set.program]; exact fc.vas
  refine ⟨fc.vas, ⟨?_, ?_, va⟩, set.program, ro, set.laid, fc.short, fc.heap, big⟩
  · show x.course.rp.program.version.lowerRodataVaddr = true; rw [v]; rfl
  · show (x.course.rp.program.version.stackFrameGaps && !x.course.rp.program.vasAdjust) = false; rw [v]; rfl

/-- What a function of the runtime was asked with. -/
theorem args_same {j : Sbpf.VmState} {s : Svm.VmState} (h : SameVm j s) {n : Nat} (hn : n ≤ 5) : ((List.range n).map fun i => j.getReg (.ofNat (1 + i))) = argsOf s n := by
  unfold argsOf
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have e : (UInt8.ofNat (1 + i)).toNat = i + 1 := by rw [UInt8.toNat_ofNat']; omega
  show j.regs[(UInt8.ofNat (1 + i)).toNat]! = _
  rw [e]
  have := h.reg ⟨i + 1, by omega⟩ (by show i + 1 < 11; omega)
  rw [show ((⟨i + 1, by omega⟩ : Svm.Reg).val) = i + 1 from rfl] at this
  rw [this]
  simp [Svm.Machine.getReg, Vector.getElem?_eq_getElem (show i + 1 < 16 by omega)]

/-- **When the runtime function has the answer, the handler of it goes on**, to the state that the specification has. -/
theorem handler_goes {S : Vault.Runtime} {key : UInt32} {n : Nat} (ar : arity key = some n) {j : Sbpf.VmState} {s s' : Svm.VmState} (h : SameVm j s) {r : UInt64} (a : S key (argsOf s n) (guest s.mem) = some (r, guest s'.mem)) (hr : s'.getReg 0 = r)
    (pc : s'.pc = s.pc) (fr : s'.frames = s.frames) (rest : ∀ q : Svm.Reg, q.val ≠ 0 → s'.getReg q = s.getReg q) :
    ∃ j', handlerOf S (fun _ _ => 0) key j = .cont j' ∧ SameVm j' { s' with cu := min s'.cu s.cu } := by
  have ha : S key ((List.range ((arity key).getD 0)).map fun i => j.getReg (.ofNat (1 + i))) j.mem = some (r, guest s'.mem) := by
    rw [ar, Option.getD_some, args_same h (arity_few ar), h.mem]; exact a
  refine ⟨{ j.setReg 0 r with mem := guest s'.mem, cu := j.cu - 0 }, ?_, ?_⟩
  · have c : ¬ j.cu < 0 := fun c => by
      have := Int64.lt_iff_toInt_lt.1 c
      have := h.cu
      rw [show (0 : Int64).toInt = 0 from rfl] at *
      omega
    unfold handlerOf
    rw [ha]
    exact ite_eq_right c
  · refine ⟨by simp [Sbpf.VmState.setReg, h.regs], fun q hq => ?_, h.pc.trans pc.symm, by rw [show ({ s' with cu := min s'.cu s.cu } : Svm.VmState).frames = s'.frames from rfl, fr]; exact h.frames, rfl, ?_⟩
    · show (j.regs.set! 0 r)[q.val]! = s'.getReg q
      by_cases z : q.val = 0
      · have : q = 0 := Fin.ext z
        subst this
        rw [show ((0 : Svm.Reg).val) = 0 from rfl, hr]
        simp [h.regs]
      · rw [rest q z, ← h.reg q hq]
        simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
        rw [ite_eq_right (by omega)]
    · have := h.cu
      show ((min s'.cu s.cu : Nat) : Int) ≤ (j.cu - 0).toInt
      rw [show j.cu - 0 = j.cu from Int64.sub_zero ..]
      omega
/-- Every name that a program may call. -/
def everyName : List String :=
  ["abort", "sol_panic_"] ++ ["sol_alloc_free_"] ++ ["sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey", "sol_create_program_address", "sol_try_find_program_address", "sol_sha256", "sol_keccak256", "sol_secp256k1_recover"] ++
    ["sol_sha512"] ++ ["sol_get_clock_sysvar", "sol_get_epoch_schedule_sysvar", "sol_get_rent_sysvar", "sol_get_last_restart_slot"] ++ ["sol_get_sysvar"] ++ ["sol_get_epoch_stake"] ++
    ["sol_memcpy_", "sol_memmove_", "sol_memcmp_", "sol_memset_", "sol_invoke_signed_c", "sol_invoke_signed_rust", "sol_set_return_data", "sol_get_return_data", "sol_log_data", "sol_get_processed_sibling_instruction", "sol_get_stack_height",
      "sol_get_epoch_rewards_sysvar", "sol_curve_validate_point", "sol_curve_group_op", "sol_curve_multiscalar_mul", "sol_curve_decompress", "sol_curve_pairing_map", "sol_alt_bn128_group_op", "sol_alt_bn128_compression"] ++ ["sol_big_mod_exp"] ++ ["sol_poseidon"]

/-- One registered name has this key. -/
theorem invoke_name {f : Svm.FeatureSet} {n : String} (h : n ∈ Svm.registeredSyscalls f false) (k : Svm.symbolKey n = UInt32.ofNat sysInvoke.toNat) : n = "sol_invoke_signed_c" := by
  have all : ∀ n ∈ everyName, Svm.symbolKey n = UInt32.ofNat sysInvoke.toNat → n = "sol_invoke_signed_c" := by decide +kernel
  refine all n ?_ k
  unfold Svm.registeredSyscalls at h
  simp only [List.mem_append, Bool.false_eq_true, ite_false] at h
  unfold everyName
  simp only [List.mem_append]
  have sub : ∀ {c : Prop} [Decidable c] {l : List String}, n ∈ (if c then l else []) → n ∈ l := fun h => by split at h; exact h; cases h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  all_goals first | replace h := sub h | skip
  all_goals simp only [h, true_or, or_true]

/-- The call that comes with `sysInvoke`. -/
theorem invoke_form {c : Course} {key : UInt32} (hk : key = sysInvoke) {s s' : Svm.VmState} {e e' : Svm.InvokeCtx} (ok : c.handler key s e = ⟨.ok (), s', e'⟩) : formOf c.env.features key = some .c := by
  subst hk
  unfold Course.handler Svm.syscallHandler at ok
  unfold formOf
  cases hn : Svm.syscallByKey c.env.features false (UInt32.ofNat sysInvoke.toNat) with
  | none => rw [hn] at ok; cases ok
  | some n =>
    unfold Svm.syscallByKey at hn
    have hs := List.find?_some hn
    have hm := List.mem_of_find?_eq_some hn
    rw [invoke_name hm (by simpa using hs)]; rfl

/-- **The run of the emitted file on trjitt's machine.** -/
theorem course_run {x : Event} (fc : Fair out Q I Vs x) (o : x.course.Older) (flat : Cpi.flatRegions x.course.sr.regions = true) {s' : Svm.VmState} {e' : Svm.InvokeCtx} (ran : x.course.out = ⟨.ok (), s', e'⟩) (zero : s'.getReg 0 = 0) :
    One x.course.start.mem ∧ inputOf_ x.course.start.mem = x.course.sr.buffer ∧ One s'.mem ∧ (inputOf_ s'.mem).size = x.course.sr.buffer.size ∧
      ∃ vm k v, Entry vm ∧ vm.mem = guest x.course.start.mem ∧ Accepts out.prog (handlerOf x.course.runtime fun _ _ => 0) k vm v ∧ v.mem = guest s'.mem := by
  obtain ⟨P, Wh, first, -, used⟩ := alike_reads fc.alike fc.file
  rw [← o.program] at P Wh
  obtain ⟨one, buf, j, same, En⟩ := start_same x.course o P first fc.clean.units
  have go := run_back P Wh o.lower (H := x.course.handler) (h := handlerOf x.course.runtime fun _ _ => 0) (J := x.course.Sees) one same ⟨_, _, rfl⟩ (fun key s e s₁ e₁ comes ⟨pc, here⟩ one sees back => ?_) ran
  · obtain ⟨one', size, -, k, v, h1, h2⟩ := go
    refine ⟨one, buf, one', by rw [size, buf], j, k, v, En, same.mem, ⟨h1, ?_⟩, h2.mem⟩
    have := h2.reg 0 (by decide)
    exact this.trans zero
  · obtain ⟨o1, s1, -, -, z1⟩ := handler_one x.course o fc.careful.hashed flat one sees back
    refine ⟨o1, z1, s1, fun j sj => ?_⟩
    rcases used pc key here with (rfl | rfl) | hu
    · obtain ⟨r0, r1, r2, r3⟩ := invoke_registers (invoke_form rfl back) back
      refine handler_goes (n := 5) rfl sj ?_ r0 r1 r2 r3
      show runtimeOf x.course.clock x.course.rent x.course.recorded sysInvoke _ _ = _
      rw [runtime_invoke]
      exact x.course.recorded_is (Course.steady_of_inputs o fc.clean fc.careful.hashed fc.preflight fc.tokenSteady) ⟨s, e, s₁, e₁, comes, rfl, rfl, back, rfl⟩
    · obtain ⟨pc', fr, regs⟩ := return_registers (c := x.course) back
      refine handler_goes (n := 3) rfl sj ?_ rfl pc' fr regs
      show x.course.returned _ _ = _
      exact x.course.returned_is fc.returns ⟨s, e, s₁, e₁, comes, rfl, rfl, back, rfl⟩
    · have ne : key ≠ returnDataKey := fun eq => absurd (eq ▸ hu : returnDataKey ∈ plainKeys) (by decide)
      obtain ⟨n, ar⟩ : ∃ n, arity key = some n := by
        simp only [plainKeys, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨h, t, rfl⟩ := sees
      obtain ⟨p1, -, -, p2, p3, p4, -⟩ := plain_answers o ar hu x.course.recorded one (clock := x.course.clock) (rent := x.course.rent) fc.clock.1 fc.rent.1 back
      rw [← x.course.runtime_other ne] at p1
      exact handler_goes ar sj p1 rfl p2 p3 p4

#assert_std_axioms course_run
end
end SolanaLift.Ran
