import SolanaLift.Compile.BushelSvm
import SolanaLift.Compile.BushelClass
import PanZk.Bushel.VoiceCell

/-!
# A cell class on Solana: what the runtime does to the cell's account

`cell_bpfExecute`: for every class of the cell kit (`PanZk.Bushel.Kit.Class`), `Svm.bpfExecute`
of the program `Svm.Elf.load` makes of the ELF compiled from the class's operation table
(`cellProgram`), on an instruction with an authority account and a cell account (`CellCall`),
does to the cell's account what the class's step function says:

* when the authority signed and the cell's header is its key, and the step of the call on the
  cell's state is `some r`, it succeeds and the cell's data becomes the header, then the words
  of the state after the step and the step's result words; nothing else changes;
* when the authority signed with the right key and the step is `none`, it fails with the
  program error `rejectCode`, and nothing changes;
* when the authority did not sign, it fails with the program error `3`; when the header is
  another key, with `8`; nothing changes.

The account data and the instruction data are read through `wordBytes`, the little-endian bytes
of a list of 64-bit words. `voice_bpfExecute` is the statement for the voice class in terms of
`Voice.step` on a `Voice.St` and a `Voice.Call`.

The proof joins: `cell_input` (the runtime's serialization of the instruction), `cell_checks`
(what the ten input checks say of the accounts), `Kit.Class.cellFun_step` (the translated
function computes the step) at the frame `cellFrame`, trjitt's `compileToElf_start_stepBound`
(the deployed program runs as the function evaluates, within `stepBound` steps),
`bpfExecute_of_runWith` and `deserialize_frame` (the runtime's read-back).

The bound. `stepBound` is `none` for a program whose control-flow graph has a cycle, which the
compiler emits only for a `forRange` loop. No class of the kit has one. A class with a loop would
use `compileToElf_start` in place of `compileToElf_start_stepBound`, with the bound
`cellFuel … * out.prog.numSlots` in place of `B`.
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt Trjitt.Lcnf Trjitt.Sbpf Trjitt.Decompile
open SolanaLift.Refine

set_option autoImplicit false

/-! ## Words as bytes -/

/-- The little-endian bytes of a list of 64-bit words, eight per word. -/
def wordBytes : List Word → ByteArray
  | [] => ByteArray.empty
  | w :: ws => Svm.Bytes.u64le (UInt64.ofBitVec w).toNat ++ wordBytes ws

theorem wordBytes_size : ∀ ws : List Word, (wordBytes ws).size = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [wordBytes, ByteArray.size_append, u64le_size, wordBytes_size ws, List.length_cons]
    omega

theorem wordBytes_read : ∀ (ws : List Word) (i : Nat), i < ws.length →
    readU64LE (wordBytes ws) (8 * i) = UInt64.ofBitVec (ws.getD i 0)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, _ => by
    have e := (Seg.refl (wordBytes (w :: ws))).inl.read64 0 (by rw [u64le_size]; omega)
    simp only [wordBytes] at e
    rw [Nat.add_zero, read64_u64le, UInt64.ofNat_toNat] at e
    exact e
  | w :: ws, i + 1, h => by
    have e := (Seg.refl (wordBytes (w :: ws))).inr.read64 (8 * i)
      (by rw [wordBytes_size]; simp only [List.length_cons] at h; omega)
    simp only [wordBytes, u64le_size] at e
    rw [show 0 + 8 + 8 * i = 8 * (i + 1) by omega,
      wordBytes_read ws i (by simp only [List.length_cons] at h; omega)] at e
    exact e

/-- The words a successful run of `BushelProg.run` commits are `ncells` words. -/
theorem run_length (sg : ProgSig) : ∀ (p : BushelProg) (env out : List Word),
    (p.run sg env).1 = some out → out.length = sg.ncells
  | .letE _ k, _, out, h => run_length sg k _ out h
  | .block _ k, _, out, h => run_length sg k _ out h
  | .ite c t e, env, out, h => by
    simp only [BushelProg.run] at h
    split at h
    · exact run_length sg e env out h
    · exact run_length sg t env out h
  | .reject, _, _, h => by cases h
  | .accept, env, out, h => by
    simp only [BushelProg.run, Option.some.injEq] at h
    rw [← h, cellsOf, List.length_map, List.length_range]

/-- The cells a class's step leaves are `ncells` words. -/
theorem step_cells_length {C S R Y : Type} (cl : Kit.Class C S R Y) {c : C} {s : S} {r : R}
    (hr : cl.stepOf c s = some r) :
    (cl.cells (cl.after r) ++ cl.results r).length = cl.K.sg.ncells := by
  have e := cl.run c s
  rw [show Kit.step cl.K.tag cl.K.refuse cl.arms c s = cl.stepOf c s from rfl, hr] at e
  rw [← cl.cells_eq r]
  exact run_length cl.K.sg _ _ _ e

/-- The address of an argument word or a cell of a cell operation. -/
theorem slotAddr_inOff (sg : ProgSig) {i : Nat} (hi : i < sg.nargs + sg.ncells) :
    slotAddr sg (cellLayout sg) 0x400000000 i = some (0x400000000 + UInt64.ofNat (inOff sg i)) := by
  unfold slotAddr loc inOff
  by_cases h₁ : i < sg.nargs
  · rw [ite_eq_left h₁, ite_eq_left h₁]; rfl
  · rw [ite_eq_right h₁, ite_eq_left hi, ite_eq_right h₁]; rfl

/-! ## The accounts of a cell instruction -/

/-- The two accounts of a cell instruction by position: the authority, then the cell. -/
def cellAcc (aa ac : Svm.Account) : Nat → Svm.Account
  | 0 => aa
  | _ => ac

/-- What the runtime's read-back needs to accept the cell's new data: the cell is writable and
    owned by the invoked program, the transaction's growth total is within its limit, and both
    accounts' lamports fit a word.

    Discharged by the transaction (the writable flag), the deployment (the program owns its
    cells), the runtime's growth accounting and the bank's account invariants. -/
structure CellRules (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (aa ac : Svm.Account) : Prop where
  writable : (instr.accounts.getD 1 default).isWritable = true
  owner : ac.owner = pk
  growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn
  lamports₀ : aa.lamports < 2 ^ 64
  lamports₁ : ac.lamports < 2 ^ 64

/-! ## The instruction -/

set_option maxHeartbeats 2000000 in
/-- **What the runtime does to a cell's account, for every class of the kit.**
    `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the class's
    operation table, on an instruction whose account 0 is an authority with key `ka` and whose
    account 1 is the cell (`CellCall`), with the cell's data a 32-byte `header` then the words
    of the state `s` (then `tail`, the words of the cell's previous results) and the
    instruction data the words of the call `c`, charges the heap cost and `N ≤ B` units, and:

    * if the authority signed, the header is its key and the class's step of `c` on `s` is
      `some r`, it succeeds, and the transaction's accounts are as before except the cell's
      data, which is the header, then the words of the state after the step, then the step's
      result words;
    * if the authority signed, the header is its key and the step is `none`, it fails with
      the program error `rejectCode` and the accounts are as before;
    * if the authority did not sign, it fails with the program error `3`; if it signed and the
      header is another key, with `8`; the accounts are as before.

    Hypotheses, and who discharges them: `h` and `hB`, the emitter `solana-lift-cell` (it
    evaluates both equations when it writes the ELF and its bound); `rc`, `certifyRuntime` on
    the ELF's bytes; `hfit`, `hstack`, `hfuel`, arithmetic on the class (the slot offsets are
    16-bit offsets, the scratch slots fit the 4 KiB stack, the source fuel times the largest
    program is below `2 ^ 63`): each class discharges them by evaluation; `hargs`, the class:
    its `words` are `nargs` words, by `rfl` at every class of the kit; `prog`, `call`,
    `hheader`, `hdata`, `hix`, the transaction (program id, accounts, keys, data) and
    transaction loading; `rules`, the transaction's writable flag, the deployment (the program
    owns the cell), the runtime's growth accounting and the bank's account invariants, used
    only when the program succeeds; `hcu`, `heap`, `heapMax`, `budget`, the invocation's
    compute budget and heap. The certificate also fixes the serializer's layout: its program
    relation holds only with `virtual_address_space_adjustments` off, the aligned layout with
    copied account data that `Svm`'s serializer models. -/
theorem cell_bpfExecute {C S R Y : Type} (cl : Kit.Class C S R Y) (invoke : Svm.Invoker)
    (env : Svm.ExecEnv) {out : CompiledElf} (rc : RuntimeCertificate env.features out.elf)
    (h : compileToElf (cellProgram cl.K.sg cl.k cl.prog) = .ok out) {B : Nat}
    (hB : stepBound out.prog = some B)
    (hfit : (cellLayout cl.K.sg).fits cl.K.sg
      (cl.K.sg.nargs + cl.K.sg.ncells + 1 + cl.prog.need))
    (hstack : 8 * cl.prog.need ≤ 4096)
    (hfuel : cellFuel cl.K.sg (cellPre cl.K.sg) cl.k cl.prog * 32767 < 2 ^ 63)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kc : Svm.Pubkey} {aa ac : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall cl.K.sg t instr ka kc aa ac)
    (rules : CellRules t instr pk aa ac) (c : C) (s : S) (header : ByteArray)
    (tail : List Word) (hargs : (cl.words c).length = cl.K.sg.nargs)
    (hheader : header.size = 32) (hdata : ac.data = header ++ wordBytes (cl.cells s ++ tail))
    (hix : instr.data = wordBytes (cl.words c))
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      (∀ r, (instr.accounts.getD 0 default).isSigner = true → header = ka.bytes →
        cl.stepOf c s = some r →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t.setAccount (instr.accounts.getD 1 default).indexInTxn
              { ac with data := header ++ wordBytes (cl.cells (cl.after r) ++ cl.results r) },
            cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = true → header = ka.bytes →
        cl.stepOf c s = none →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = false →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 3)⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = true → header ≠ ka.bytes →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 8)⟩) := by
  have hfit₁ := hfit.1
  have hfit₂ := hfit.2.1
  simp only [cellLayout, ixLenOff, cellDataOff, cellDataLen] at hfit₁ hfit₂
  have hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false := rc.progRel.vas
  obtain ⟨sr, ok, input, regions, big, small, pre, R₀, R₁, cnt, ixLen, ix⟩ :=
    cell_input cl.K.sg hfit.1 _ hvas prog call
  have hp := (Weth.certified rc h).2
  -- The account data and the instruction data as words.
  have cs := call.cellSize
  unfold cellDataLen at cs
  have hlen := cl.cells_len s
  have hk := cl.k_le
  have htail : tail.length = cl.K.sg.ncells - cl.k := by
    rw [hdata, ByteArray.size_append, hheader, wordBytes_size, List.length_append, hlen] at cs
    omega
  have dataSeg := R₁.dataSeg
  rw [hdata] at dataSeg
  have hw : Seg sr.buffer 10432 header := dataSeg.inl
  have cw : Seg sr.buffer 10464 (wordBytes (cl.cells s ++ tail)) := dataSeg.inr.at (by rw [hheader])
  have iw := ix
  rw [hix] at iw
  have hhold : Weth.holderOf ac.data = header := by
    have e := (Seg.refl (header ++ wordBytes (cl.cells s ++ tail))).inl.extract
    rw [Nat.zero_add, hheader] at e
    rw [hdata]
    exact e
  -- The start state.
  obtain ⟨st0, hst0⟩ : ∃ st0, st0 = MainnetBench.scenarioVm rc.image rc.prog sr.buffer
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))
      (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
        sr.instrDataAddr else 0)) := ⟨_, rfl⟩
  have hm : CellMem cl.K.sg sr.buffer st0.mem.stack.data.size st0.mem := by
    rw [hst0]; exact scenario_cellMem ..
  have hstk : st0.mem.stack.data.size ≤ 131072 := by
    rw [hst0]; exact (scenario_stack ..).2
  have hf : CellFits cl.K.sg sr.buffer st0.mem.stack.data.size
      (cl.K.sg.nargs + cl.K.sg.ncells + 1 + cl.prog.need) := by
    rw [hst0]; exact scenario_cellFits _ _ _ _ _ _ _ big small (by omega)
  obtain ⟨hpre, hfail⟩ := cell_checks hm (by rw [hst0]; rfl) (by omega) call big small R₀ R₁ cnt ixLen
  rw [hhold] at hfail
  have hslots : ∀ i a, i < cl.K.sg.nargs + cl.K.sg.ncells →
      slotAddr cl.K.sg (cellLayout cl.K.sg) 0x400000000 i = some a →
      st0.mem.load .b8 a = some (UInt64.ofBitVec ((cl.words c ++ (cl.cells s ++ tail)).getD i 0)) := by
    intro i a hi ha
    rw [load_slot hf hm (by omega) ha, slotRead, ite_eq_left hi]
    have hd : st0.mem.input.data = sr.buffer := by rw [hst0]; rfl
    rw [hd]
    congr 1
    unfold inOff
    by_cases ha' : i < cl.K.sg.nargs
    · rw [ite_eq_left ha', gd_append_lt _ _ _ (by rw [hargs]; exact ha'),
        ← wordBytes_read _ _ (by rw [hargs]; exact ha')]
      exact iw.read64 (8 * i) (by rw [wordBytes_size, hargs]; omega)
    · rw [ite_eq_right ha', gd_append_ge _ _ _ (by rw [hargs]; omega), hargs,
        ← wordBytes_read _ _ (by rw [List.length_append, hlen, htail]; omega)]
      exact cw.read64 (8 * (i - cl.K.sg.nargs))
        (by rw [wordBytes_size, List.length_append, hlen, htail]; omega)
  -- The translated function computes the class's step.
  have hstep := cl.cellFun_step (cellLayout cl.K.sg) (cellPre cl.K.sg)
    (cl.K.sg.nargs + cl.K.sg.ncells + 1 + cl.prog.need) (Nat.le_refl _) hfit
    (cellPre_fits cl.K.sg hfit.1) 0x400000000 _ (cellFrame hf) st0.mem hm hpre c s tail hargs
    htail hslots (cellFuel cl.K.sg (cellPre cl.K.sg) cl.k cl.prog) (Nat.le_refl _)
  generalize hres : evalLcnfFun (cellFuel cl.K.sg (cellPre cl.K.sg) cl.k cl.prog)
    (cellFun cl.K.sg (cellLayout cl.K.sg) (cellPre cl.K.sg) cl.k cl.prog) [0x400000000]
    st0.mem = res at hstep
  have hshape : ∃ v m, res = .ok v m ∨ res = .abort v m := by
    split at hstep
    · exact ⟨_, _, .inr hstep⟩
    · split at hstep
      · obtain ⟨m, -, e, -⟩ := hstep; exact ⟨_, _, .inl e⟩
      · obtain ⟨m, -, e⟩ := hstep; exact ⟨_, _, .inr e⟩
  obtain ⟨v₀, m₀, hvm⟩ := hshape
  have hno : res ≠ .outOfFuel := by rcases hvm with e | e <;> rw [e] <;> nofun
  have hnt : res ≠ .typeError := by rcases hvm with e | e <;> rw [e] <;> nofun
  have hexit : outcomeExitCode res = .ok := by rcases hvm with e | e <;> rw [e] <;> rfl
  -- The deployed program runs as the function evaluates.
  have hc' : cu - Svm.heapCost env.heapSize < 2 ^ 63 := by omega
  have hc : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt =
      ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  have hcu0 : st0.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by rw [hst0]; rfl
  have hcap : cellFuel cl.K.sg (cellPre cl.K.sg) cl.k cl.prog * out.prog.numSlots < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (compileToElf_numSlots h)) hfuel
  obtain ⟨o, hrun, hmatch, hlo⟩ := compileToElf_start_stepBound _ out h B hB _ hcap st0.mem
    (fun _ => some .erased) res hres hno hnt st0 (by rw [hp, hst0]; rfl) (by rw [hst0]; rfl)
    (by rw [hst0]; simp [MainnetBench.scenarioVm]) (by rw [hst0]; rfl) rfl
    (by rw [hcu0, hc]; omega) B (Nat.le_refl _)
  rw [hexit, hp] at hrun
  rw [hexit] at hmatch
  have hle := Weth.runFuel_cu_le rc.prog B st0
  rw [hrun] at hle
  simp only [StepOutcome.cu] at hle
  rw [hcu0, hc] at hle hlo
  have left : o.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) -
      OfNat.ofNat ((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o.cu.toInt).toNat) :=
    Weth.cu_sub_of_toInt hc' (by omega) (by omega)
  have hNB : (((cu - Svm.heapCost env.heapSize : Nat) : Int) - o.cu.toInt).toNat ≤ B := by omega
  refine ⟨((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o.cu.toInt).toNat), hNB, ?_⟩
  generalize ((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o.cu.toInt).toNat) = N at left hNB ⊢
  rw [hst0] at hrun
  have budget' : Svm.heapCost env.heapSize + N ≤ cu := by omega
  have exec : ∀ (code : UInt64) (t' : Svm.TxnCtx), o.getReg 0 = code →
      o.mem.input.data.size = sr.buffer.size →
      (code = 0 → Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr
        false sr.preLens o.mem.input.data = (.ok (), t')) →
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        if code = 0 then ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩
        else ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩ :=
    fun code t' r0 size back => bpfExecute_of_runWith invoke env rc (keyRel_default _ _ · _) ok
      input regions small cu N hcu heap heapMax budget' code size ⟨o, B, hrun, r0, left, rfl⟩ back
  have hin : st0.mem.input.data = sr.buffer := by rw [hst0]; rfl
  refine ⟨fun r hs hk hr => ?_, fun hs hk hr => ?_, fun hs => ?_, fun hs hk => ?_⟩
  · -- The step succeeds: the cell's new words, read back.
    rw [ite_eq_left hs, ite_eq_left hk] at hfail
    rw [hfail] at hstep
    simp only [hr] at hstep
    obtain ⟨m', hm', e, hcl⟩ := hstep
    rw [e] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [← hmo] at hm' hcl
    have newlen := step_cells_length cl hr
    have hcellw : ∀ j, j < cl.K.sg.ncells → readU64LE o.mem.input.data (10464 + 8 * j) =
        UInt64.ofBitVec ((cl.cells (cl.after r) ++ cl.results r).getD j 0) := by
      intro j hj
      have ha := slotAddr_inOff cl.K.sg (i := cl.K.sg.nargs + j) (by omega)
      have e := hcl j _ hj ha
      rw [load_slot hf hm' (by omega) ha, slotRead, ite_eq_left (by omega)] at e
      have io : inOff cl.K.sg (cl.K.sg.nargs + j) = 10464 + 8 * j := by
        unfold inOff
        rw [ite_eq_right (by omega)]
        simp only [cellLayout, cellDataOff]
        omega
      rw [io] at e
      exact Option.some.inj e
    have sz : o.mem.input.data.size = sr.buffer.size := hm'.inSize
    have fitsB := R₁.fits
    have win : recordData o.mem.input.data 10344 ac.data.size =
        header ++ wordBytes (cl.cells (cl.after r) ++ cl.results r) := by
      unfold recordData
      show o.mem.input.data.extract 10432 (10432 + ac.data.size) = _
      have cut := seg_extract o.mem.input.data 10432 ac.data.size (by omega)
      refine Weth.bytes_eq_of_words (4 + cl.K.sg.ncells)
        (by rw [ByteArray.size_extract]; omega)
        (by rw [ByteArray.size_append, hheader, wordBytes_size, newlen]; omega) fun m hm4 => ?_
      rw [← cut.read64 (8 * m) (by rw [ByteArray.size_extract]; omega)]
      by_cases m4 : m < 4
      · have keep : readU64LE o.mem.input.data (10432 + 8 * m) =
            readU64LE sr.buffer (10432 + 8 * m) := read64_congr fun x hx => by
          rw [hm'.inKeep _ (by simp only [cellLayout, cellDataOff]; omega)]
        rw [keep, hw.read64 (8 * m) (by rw [hheader]; omega)]
        have e := (Seg.refl (header ++ wordBytes (cl.cells (cl.after r) ++ cl.results r))).inl.read64
          (8 * m) (by rw [hheader]; omega)
        rw [Nat.zero_add] at e
        exact e.symm
      · obtain ⟨j, rfl⟩ : ∃ j, m = 4 + j := ⟨m - 4, by omega⟩
        rw [show 10432 + 8 * (4 + j) = 10464 + 8 * j by omega, hcellw j (by omega)]
        have e := (Seg.refl (header ++ wordBytes (cl.cells (cl.after r) ++ cl.results r))).inr.read64
          (8 * j) (by rw [wordBytes_size, newlen]; omega)
        rw [hheader, Nat.zero_add, show 32 + 8 * j = 8 * (4 + j) by omega,
          wordBytes_read _ _ (by rw [newlen]; omega)] at e
        exact e.symm
    let acct : Nat → Svm.Account := cellAcc aa ac
    have count := call.count
    have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 := fun i hi => by omega
    have off₁ : recOff acct 1 = 10344 := by
      show 8 + (Decompile.Layout.aligned aa.data.size + 10336) = 10344
      rw [call.authSize]; rfl
    have data₀ : recordData o.mem.input.data 8 0 = aa.data :=
      Weth.bytes_eq_of_words 0 (by unfold recordData; rw [ByteArray.size_extract]; omega)
        (by rw [call.authSize]) (fun _ h => absurd h (Nat.not_lt_zero _))
    have des := deserialize_frame (Svm.SerializeCfg.ofFeatures env.features) hvas t instr
      #[0, cellDataLen cl.K.sg] sr.buffer o.mem.input.data acct prog rules.growth
      (fun i hi => call.fresh i (by omega))
      (fun i hi => by
        rcases below i hi with rfl | rfl
        · exact call.acc₀
        · exact call.acc₁)
      (fun i hi => by
        rcases below i hi with rfl | rfl
        · show (0 : Nat) = aa.data.size; rw [call.authSize]
        · show cellDataLen cl.K.sg = ac.data.size; rw [call.cellSize])
      (fun i hi => by
        rcases below i hi with rfl | rfl
        · exact ⟨_, _, R₀⟩
        · exact ⟨_, _, by rw [off₁]; exact R₁⟩)
      (fun i hi => by
        rcases below i hi with rfl | rfl
        · exact rules.lamports₀
        · exact rules.lamports₁)
      (fun i hi => by
        unfold Svm.maxPermittedDataLength
        rcases below i hi with rfl | rfl
        · show aa.data.size ≤ _; rw [call.authSize]; decide
        · show ac.data.size ≤ _; omega)
      sz
      (fun j hj => by
        have h₁ := hj 1 (by omega)
        rw [off₁] at h₁
        have s₁ : (acct 1).data.size = ac.data.size := rfl
        rw [s₁] at h₁
        exact hm'.inKeep j (by simp only [cellLayout, cellDataOff]; omega))
      (fun i hi => by
        rcases below i hi with rfl | rfl
        · right
          show recordData o.mem.input.data 8 aa.data.size = aa.data
          rw [call.authSize]; exact data₀
        · exact .inl ⟨rules.writable, rules.owner⟩)
    rw [← pre] at des
    rw [exec 0 _ r0 sz (fun _ => des), ite_eq_left rfl, count]
    have wb : writeBack t instr o.mem.input.data acct 2 =
        (t.setAccount (instr.accounts.getD 0 default).indexInTxn aa).setAccount
          (instr.accounts.getD 1 default).indexInTxn
          { ac with data := header ++ wordBytes (cl.cells (cl.after r) ++ cl.results r) } := by
      show (t.setAccount (idxOf instr 0)
          { aa with data := recordData o.mem.input.data (recOff acct 0) aa.data.size }).setAccount
          (idxOf instr 1)
          { ac with data := recordData o.mem.input.data (recOff acct 1) ac.data.size } = _
      rw [off₁, win, show recOff acct 0 = 8 from rfl, call.authSize, data₀]
      rfl
    rw [wb, setAccount_self call.acc₀]
  · -- The step is `none`: the program rejects.
    rw [ite_eq_left hs, ite_eq_left hk] at hfail
    rw [hfail] at hstep
    simp only [hr] at hstep
    obtain ⟨m', hm', e⟩ := hstep
    rw [e] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [← hmo] at hm'
    rw [exec rejectCode t r0 hm'.inSize (fun e => absurd e (by decide)), ite_eq_right (by decide)]
  · -- The authority did not sign.
    rw [ite_eq_right (by rw [hs]; decide)] at hfail
    rw [hfail] at hstep
    simp only at hstep
    rw [hstep] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [exec 3 t r0 (by rw [hmo, hin]) (fun e => absurd e (by decide)), ite_eq_right (by decide)]
    rfl
  · -- The header is another key.
    rw [ite_eq_left hs, ite_eq_right hk] at hfail
    rw [hfail] at hstep
    simp only at hstep
    rw [hstep] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [exec 8 t r0 (by rw [hmo, hin]) (fun e => absurd e (by decide)), ite_eq_right (by decide)]
    rfl

/-! ## The voice -/

/-- **The voice cell on Solana: the runtime does to the cell's account what `Voice.step`
    says.** `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the
    voice's operation table (`Voice.cls`), on an instruction whose account 0 is an authority
    with key `ka` and whose account 1 is the voice's cell (`CellCall`), with the cell's data a
    32-byte `header`, then the nine words of the voice's state `st`, then one word `w` (the
    refusal code the previous call left), and the instruction data the fifteen words of the
    call `c`, all little-endian (`wordBytes`), charges the heap cost and `N ≤ B` units, and:

    * if the authority signed, the header is its key and `Voice.step c st = some r`, it
      succeeds, and the transaction's accounts are as before except the cell's data, which is
      the header, then the nine words of the state `r.st`, then `r.why` (`0` when the call was
      accepted, the code of the reason when it was refused);
    * if the authority signed, the header is its key and `Voice.step c st = none` (the call's
      tag names no operation), it fails with the program error `rejectCode` and the accounts
      are as before;
    * if the authority did not sign, it fails with the program error `3`; if it signed and the
      header is another key, with `8`; the accounts are as before.

    Hypotheses, and who discharges them: `h` and `hB`, the emitter `solana-lift-cell voice`
    (it evaluates both equations when it writes the ELF and its bound); `rc`, `certifyRuntime`
    on the ELF's bytes; `prog`, `call`, `hheader`, `hdata`, `hix`, the transaction (program
    id, accounts, keys, data) and transaction loading; `rules`, the transaction's writable
    flag, the deployment (the program owns the cell), the runtime's growth accounting and the
    bank's account invariants, used only when the program succeeds; `hcu`, `heap`, `heapMax`,
    `budget`, the invocation's compute budget and heap. The arithmetic side conditions of
    `cell_bpfExecute` are discharged here by evaluation on the voice's program, and its
    `hargs` by `rfl`. -/
theorem voice_bpfExecute (invoke : Svm.Invoker) (env : Svm.ExecEnv) {out : CompiledElf}
    (rc : RuntimeCertificate env.features out.elf)
    (h : compileToElf (cellProgram Voice.cls.K.sg Voice.cls.k Voice.cls.prog) = .ok out)
    {B : Nat} (hB : stepBound out.prog = some B)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kc : Svm.Pubkey} {aa ac : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall Voice.sg t instr ka kc aa ac)
    (rules : CellRules t instr pk aa ac) (c : Voice.Call) (st : Voice.St) (header : ByteArray)
    (w : Word) (hheader : header.size = 32)
    (hdata : ac.data = header ++ wordBytes (st.cells ++ [w]))
    (hix : instr.data = wordBytes c.words)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      (∀ r, (instr.accounts.getD 0 default).isSigner = true → header = ka.bytes →
        Voice.step c st = some r →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t.setAccount (instr.accounts.getD 1 default).indexInTxn
              { ac with data := header ++ wordBytes (r.st.cells ++ [r.why]) },
            cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = true → header = ka.bytes →
        Voice.step c st = none →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = false →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 3)⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = true → header ≠ ka.bytes →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 8)⟩) :=
  cell_bpfExecute Voice.cls invoke env rc h hB (by unfold Layout.fits; decide +kernel)
    (by decide +kernel) (by decide +kernel) prog call rules c st header [w] rfl hheader hdata hix
    cu hcu heap heapMax budget

#assert_std_axioms cell_checks cell_bpfExecute voice_bpfExecute

end SolanaLift.Compile.Bushel
