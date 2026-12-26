import SolanaLift.Compile.BushelSvm
import SolanaLift.Compile.BushelClass
import SolanaLift.Compile.Cells
import PanZk.Bushel.VoiceCell

/-!
# A cell class on Solana: what the runtime does to the cell's account

`cell_bpfExecute`: for every class of the cell kit (`PanZk.Bushel.Kit.Class`), `Svm.bpfExecute`
of the program `Svm.Elf.load` makes of the ELF compiled from the class's operation table
(`cellProgram`), on a call that names a signer, the signer's principal account, the cell and the
Clock (`CellCall`), does to the cell's account what the class's step function says:

* when the program's checks of the call pass (`callFail … = none`: the signer signed, the
  registry owns the principal account and its key is the signer's, account `3` is the Clock,
  and the call's context words are the principal's word, its own authority and the Clock's
  slot) and the class's step is `some r`: if the cell after the step is vacant or named by its
  account's address (`NamedBy`), it succeeds and the cell's data becomes the words of the state
  after the step and the step's result words, nothing else changing; otherwise it fails with
  code `18` and nothing changes;
* when the checks pass and the step is `none`, it fails with `rejectCode`;
* when a check fails, it fails with that check's code (`callFail`), and nothing changes.

`voice_bpfExecute` is the statement for the voice class in terms of `Voice.step` on a `Voice.St`
and a `Voice.Call`.

The proof joins `cell_input`, `cell_checks`, `Kit.Class.cellFun_step` at the frame `slotFrame`,
trjitt's `compileToElf_start_stepBound`, `bpfExecute_of_runWith` and `deserialize_frame`.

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

/-! ## The cells a step commits -/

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

/-! ## The check after an accepted call -/

/-- An address as four words. -/
def addrWords (x : Addr) : List Word := [x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec]

/-- **The cell is vacant or named by its account's address**: in the cell's words, the sequence
    word at `sh.seqAt` is zero, or the seven name words at `sh.nameAt` are the four words of the
    cell account's key `kc` then three zeros. -/
def NamedBy (sh : CellShape) (kc : Svm.Pubkey) (cells : List Word) : Prop :=
  cells.getD sh.seqAt 0 = 0 ∨ (cells.drop sh.nameAt).take 7 = addrWords (keyAddr kc) ++ [0, 0, 0]

instance (sh : CellShape) (kc : Svm.Pubkey) (cells : List Word) :
    Decidable (NamedBy sh kc cells) := by
  unfold NamedBy; infer_instance

theorem drop_take7 (l : List Word) (n : Nat) (h : n + 7 ≤ l.length) :
    (l.drop n).take 7 = [l.getD (n + 0) 0, l.getD (n + 1) 0, l.getD (n + 2) 0, l.getD (n + 3) 0,
      l.getD (n + 4) 0, l.getD (n + 5) 0, l.getD (n + 6) 0] := by
  have hl : 7 ≤ (l.drop n).length := by rw [List.length_drop]; omega
  have hg : ∀ i, (l.drop n).getD i 0 = l.getD (n + i) 0 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  generalize l.drop n = m at hl hg
  match m, hl with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest, _ =>
    rw [← hg 0, ← hg 1, ← hg 2, ← hg 3, ← hg 4, ← hg 5, ← hg 6]
    rfl

theorem ofBitVec_eq_iff (x : Word) (u : UInt64) : UInt64.ofBitVec x = u ↔ x = u.toBitVec :=
  ⟨fun h => by rw [← h], fun h => by rw [h]⟩

theorem chkFail_one {mem : GuestMem} {inp : UInt64} {c : Chk} {x : Bool} {P : Prop} [Decidable P]
    (h : c.holds? mem inp = some x) (hx : x = true ↔ P) :
    chkFail mem inp [c] = if P then none else some c.code := by
  simp only [chkFail, h, Option.some.injEq, hx]

theorem chkFail_cons_and {mem : GuestMem} {inp : UInt64} {c : Chk} {cs : List Chk} {x : Bool}
    {P Q : Prop} [Decidable P] [Decidable Q] (h : c.holds? mem inp = some x) (hx : x = true ↔ P)
    (hcs : chkFail mem inp cs = if Q then none else some c.code) :
    chkFail mem inp (c :: cs) = if P ∧ Q then none else some c.code := by
  simp only [chkFail, h, Option.some.injEq, hx, hcs]
  by_cases a : P <;> by_cases b : Q <;> simp [a, b]

theorem holds_same {sg : ProgSig} {L : Layout} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32) (small : b.size < 2 ^ 32) {o₁ o₂ : Nat}
    (h₁ : o₁ + 8 ≤ b.size) (h₂ : o₂ + 8 ≤ b.size) (code : UInt64) :
    Chk.holds? mem 0x400000000 (.same o₁ o₂ code) =
      some (readU64LE mem.input.data o₁ == readU64LE mem.input.data o₂) := by
  simp only [Chk.holds?, hm.load8 hS small h₁, hm.load8 hS small h₂]

theorem holds_is8 {sg : ProgSig} {L : Layout} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32) (small : b.size < 2 ^ 32) {off : Nat}
    (h : off + 8 ≤ b.size) (v code : UInt64) :
    Chk.holds? mem 0x400000000 (.is .b8 off v code) = some (readU64LE mem.input.data off == v) := by
  rw [Chk.holds?, hm.load8 hS small h]
  rfl

theorem cellPost_inBuf (sg : ProgSig) (sh : CellShape) {b : ByteArray}
    (big : argsOff sg + 8 * sg.nargs ≤ b.size) (hsh : sh.seqAt < sg.ncells)
    (hnm : sh.nameAt + 7 ≤ sg.ncells) : ∀ q ∈ cellPost sh, q.inBuf b.size := by
  have o := cell_offs sg
  intro q hq
  simp only [cellPost, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  refine ⟨by omega, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Chk.inBuf]
  all_goals (repeat' apply And.intro) <;> omega

theorem cellPost_fits (sg : ProgSig) (sh : CellShape) (hfit : argsOff sg + 8 * sg.nargs ≤ 65536)
    (hsh : sh.seqAt < sg.ncells) (hnm : sh.nameAt + 7 ≤ sg.ncells) :
    ∀ q ∈ cellPost sh, q.fits (cellLayout sg) := by
  have o := cell_offs sg
  intro q hq
  simp only [cellPost, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  refine ⟨?_, fun c hc => ?_⟩
  · simp only [Layout.reach, cellLayout]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Chk.fits, Layout.reach, cellLayout]
  all_goals (repeat' apply And.intro) <;> omega

/-! ## The accounts of a call on a cell -/

/-- The four accounts of a call on a cell by position. -/
def cellAcc (aa pa ac ck : Svm.Account) : Nat → Svm.Account
  | 0 => aa
  | 1 => pa
  | 2 => ac
  | _ => ck

/-- What the runtime's read-back needs to accept the cell's new data: the cell is writable and
    owned by the invoked program, the transaction's growth total is within its limit, and the
    four accounts' lamports fit a word.

    Discharged by the transaction (the writable flag), the deployment (the program owns its
    cells), the runtime's growth accounting and the bank's account invariants. -/
structure CellRules (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (aa pa ac ck : Svm.Account) : Prop where
  writable : (instr.accounts.getD 2 default).isWritable = true
  owner : ac.owner = pk
  growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn
  lamports₀ : aa.lamports < 2 ^ 64
  lamports₁ : pa.lamports < 2 ^ 64
  lamports₂ : ac.lamports < 2 ^ 64
  lamports₃ : ck.lamports < 2 ^ 64

/-- Two positions of an instruction, the later not a repeated reference, name different
    accounts. -/
theorem idx_ne {accounts : Array Svm.InstrAccount} {i j : Nat} (hj : j < i)
    (hi : i < accounts.size)
    (h : Svm.Serialize.duplicateOf accounts i (accounts.getD i default) = none) :
    (accounts.getD j default).indexInTxn ≠ (accounts.getD i default).indexInTxn := by
  intro e
  unfold Svm.Serialize.duplicateOf at h
  rw [List.findIdx?_eq_none_iff] at h
  have hx : accounts.getD j default ∈ accounts.toList.take i := by
    rw [List.mem_iff_getElem]
    refine ⟨j, by rw [List.length_take, Array.length_toList]; omega, ?_⟩
    rw [List.getElem_take, Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega)]
    rfl
  have := h _ hx
  rw [Svm.Serialize.indexByte, Svm.Serialize.indexByte, e] at this
  simp at this

theorem callFail_ne_zero {reg : Addr} {signed : Bool} {ka owner kk : Svm.Pubkey}
    {pkey : ByteArray} {p slot : Word} {ws : List Word} {code : UInt64}
    (h : callFail reg signed ka owner kk pkey p slot ws = some code) : code ≠ 0 := by
  unfold callFail at h
  repeat' (split at h)
  all_goals (cases h <;> decide)

/-! ## The instruction -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **What the runtime does to a cell's account, for every class of the kit.**
    `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the class's
    operation table for the registry `reg` (`cellProgram reg sh`), on a call whose account `0`
    is a signer with key `ka`, account `1` its principal account (its data the key `pkey`, then
    the principal's word `p`), account `2` the cell with key `kc` (its data the words of the
    state `s`, then `tail`, the words of the cell's previous results) and account `3` an account
    with key `kk` whose data begins with the word `slot`, with the instruction data the words of
    the call `c`, charges the heap cost and `N ≤ B` units, and:

    * if the program's checks of the call pass (`callFail … = none`) and the class's step of `c`
      on `s` is `some r`: if the cell after the step is vacant or named by its account's address
      (`NamedBy sh kc`), it succeeds, and the transaction's accounts are as before except the
      cell's data, which is the words of the state after the step, then the step's result
      words; otherwise it fails with the program error `18` and the accounts are as before;
    * if the checks pass and the step is `none`, it fails with the program error `rejectCode`
      and the accounts are as before;
    * if a check fails, it fails with the program error `code` that `callFail` gives, and the
      accounts are as before.

    Hypotheses, and who discharges them: `h`, `hB` and `hframe`, the emitter
    `solana-lift-cell` (it evaluates the equations when it writes the ELF and its bound; `hframe` says
    that the compiler keeps no variable in the stack frame, where the program's scratch slots are); `rc`, `certifyRuntime` on
    the ELF's bytes; `hfit`, `h8`, `hstack`, `hsh`,
    `hfuel`, arithmetic on the class (the
    argument words end within 64 KiB of the input, a call has the eight context words, the
    scratch slots fit the 4 KiB stack, the sequence word and the seven name words are cells,
    the source fuel times the largest program is below `2 ^ 63`): each class discharges them by
    evaluation; `hargs`, the class: its `words` are `nargs` words, by `rfl` at every class of
    the kit; `prog`, `call`, `hdata`, `hix`, `hpk`, `hpd`, `hck`, the transaction (program id,
    accounts, keys, data) and transaction loading; `rules`, the transaction's writable flag,
    the deployment (the program owns the cell), the runtime's growth accounting and the bank's
    account invariants, used only when the program succeeds; `hcu`, `heap`, `heapMax`,
    `budget`, the invocation's compute budget and heap. `hvas`, the feature set: without `virtual_address_space_adjustments`, the input is the aligned
    layout with copied account data that this proof reads. -/
theorem cell_bpfExecute {C S R Y : Type} (cl : Kit.Class C S R Y) (reg : Addr) (sh : CellShape)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {out : CompiledElf}
    (rc : RuntimeCertificate env.features out.elf)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false)
    (h : compileToElf (cellProgram reg sh cl.K.sg cl.k cl.prog) = .ok out) {B : Nat}
    (hB : stepBound out.prog = some B)
    (hframe : frameWords (cellProgram reg sh cl.K.sg cl.k cl.prog) = 0)
    (hfit : argsOff cl.K.sg + 8 * cl.K.sg.nargs ≤ 65536) (h8 : 8 ≤ cl.K.sg.nargs)
    (hstack : 8 * cl.prog.need ≤ 4096)
    (hsh : sh.seqAt < cl.K.sg.ncells ∧ sh.nameAt + 7 ≤ cl.K.sg.ncells)
    (hfuel : (cellFuel cl.K.sg (cellPre reg cl.K.sg) (cellPost sh) cl.k cl.prog + 1) * 32767 < 2 ^ 63)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kp kc kk : Svm.Pubkey}
    {aa pa ac ck : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall cl.K.sg t instr ka kp kc kk aa pa ac ck)
    (rules : CellRules t instr pk aa pa ac ck) (c : C) (s : S) (tail : List Word)
    (hargs : (cl.words c).length = cl.K.sg.nargs)
    (hdata : ac.data = wordBytes (cl.cells s ++ tail)) (hix : instr.data = wordBytes (cl.words c))
    (pkey : ByteArray) (p : Word) (hpk : pkey.size = 32) (hpd : pa.data = pkey ++ wordBytes [p])
    (slot : Word) (rest : ByteArray) (hck : ck.data = wordBytes [slot] ++ rest)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      (callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
          (cl.words c) = none → ∀ r, cl.stepOf c s = some r →
        (NamedBy sh kc (cl.cells (cl.after r) ++ cl.results r) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t.setAccount (instr.accounts.getD 2 default).indexInTxn
                { ac with data := wordBytes (cl.cells (cl.after r) ++ cl.results r) },
              cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
        (¬ NamedBy sh kc (cl.cells (cl.after r) ++ cl.results r) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 18)⟩)) ∧
      (callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
          (cl.words c) = none → cl.stepOf c s = none →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩) ∧
      (∀ code, callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
          (cl.words c) = some code →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩) := by
  have o := cell_offs cl.K.sg
  obtain ⟨sr, ok, input, regions, pre, cb⟩ := cell_input cl.K.sg hfit _ hvas prog call
  have big := cb.big
  have small := cb.small
  have hp := (Weth.certified rc hvas h).2
  -- The account data and the instruction data as words.
  have cs := call.cellSize
  have hlen := cl.cells_len s
  have hk := cl.k_le
  have htail : tail.length = cl.K.sg.ncells - cl.k := by
    rw [hdata, wordBytes_size, List.length_append, hlen] at cs
    omega
  have cw : Seg sr.buffer cellDataOff (wordBytes (cl.cells s ++ tail)) := by
    have e := cb.r₂.dataSeg
    rw [hdata] at e
    exact e
  have iw := cb.ix
  rw [hix] at iw
  -- The start state.
  obtain ⟨st0, hst0⟩ : ∃ st0, st0 = MainnetBench.scenarioVm rc.image rc.prog sr.buffer
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))
      (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
        sr.instrDataAddr else 0)) := ⟨_, rfl⟩
  have hm : SlotMem cl.K.sg (cellLayout cl.K.sg) sr.buffer st0.mem.stack.data.size st0.mem := by
    rw [hst0]; exact scenario_slotMem ..
  have hstk : 4096 ≤ st0.mem.stack.data.size ∧ st0.mem.stack.data.size ≤ 131072 := by
    rw [hst0]; exact scenario_stack ..
  have hS : st0.mem.stack.data.size ≤ 2 ^ 32 := by omega
  have hf : SlotFits cl.K.sg (cellLayout cl.K.sg) sr.buffer st0.mem.stack.data.size
      (cl.K.sg.nargs + cl.K.sg.ncells + 1 + cl.prog.need) :=
    cellLayout_slotFits cl.K.sg big small hS (by omega)
  have hin : st0.mem.input.data = sr.buffer := by rw [hst0]; rfl
  obtain ⟨hpre, hfail⟩ := cell_checks reg hm hin hS call cb h8 (cl.words c) hargs hix pkey p hpk
    hpd slot rest hck
  have hslots : ∀ i a, i < cl.K.sg.nargs + cl.K.sg.ncells →
      slotAddr cl.K.sg (cellLayout cl.K.sg) 0x400000000 i = some a →
      st0.mem.load .b8 a = some (UInt64.ofBitVec ((cl.words c ++ (cl.cells s ++ tail)).getD i 0)) := by
    intro i a hi ha
    rw [load_slot hf hm (by omega) ha, slotRead, ite_eq_left hi, hin]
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
  have hpost : ∀ mem', SlotMem cl.K.sg (cellLayout cl.K.sg) sr.buffer st0.mem.stack.data.size mem' →
      ∀ q ∈ cellPost sh, q.mapped mem' 0x400000000 := fun mem' hm' q hq =>
    pre_mapped hm' hS small q (cellPost_inBuf cl.K.sg sh big hsh.1 hsh.2 q hq)
  -- The translated function computes the class's step.
  have hstep := cl.cellFun_step (cellLayout cl.K.sg) (cellPre reg cl.K.sg) (cellPost sh)
    (cl.K.sg.nargs + cl.K.sg.ncells + 1 + cl.prog.need) (Nat.le_refl _)
    (cellLayout_fits cl.K.sg _ hfit (by omega)) (cellPre_fits reg cl.K.sg hfit h8)
    (cellPost_fits cl.K.sg sh hfit hsh.1 hsh.2) 0x400000000 _ (slotFrame hf) st0.mem hm hpre
    hpost c s tail hargs htail hslots
    (cellFuel cl.K.sg (cellPre reg cl.K.sg) (cellPost sh) cl.k cl.prog) (Nat.le_refl _)
  generalize hres : evalLcnfFun (cellFuel cl.K.sg (cellPre reg cl.K.sg) (cellPost sh) cl.k cl.prog)
    (cellFun cl.K.sg (cellLayout cl.K.sg) (cellPre reg cl.K.sg) (cellPost sh) cl.k cl.prog)
    [0x400000000] st0.mem = res at hstep
  have hshape : ∃ v m, res = .ok v m ∨ res = .abort v m := by
    split at hstep
    · exact ⟨_, _, .inr hstep⟩
    · split at hstep
      · obtain ⟨m, -, -, e⟩ := hstep
        split at e
        · exact ⟨_, _, .inr e⟩
        · exact ⟨_, _, .inl e⟩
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
  have hcu0 : st0.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [hst0]; rfl
  have hcap : (cellFuel cl.K.sg (cellPre reg cl.K.sg) (cellPost sh) cl.k cl.prog + 1) *
      out.prog.numSlots < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (compileToElf_numSlots h)) hfuel
  have hav : ∀ k, AccessOk k res := fun k e => by
    rcases hvm with e' | e' <;> rw [e'] at e <;> cases e
  obtain ⟨o', hrun, hmatch, hlo⟩ := compileToElf_start_stepBound _ out h B hB _ hcap st0.mem
    (fun _ => some .erased) res hres hno hnt (hav _) st0 (by rw [hp, hst0]; rfl) (by rw [hst0]; rfl)
    (by rw [hst0]; simp [MainnetBench.scenarioVm]) (by rw [hst0]; rfl)
    (by rw [hframe]; exact frameReady_zero st0) (by rw [hframe]; rfl)
    (by rw [hcu0, hc]; omega) B (Nat.le_refl _)
  rw [hexit, hp] at hrun
  rw [hexit, hframe] at hmatch
  have hle := Weth.runFuel_cu_le rc.prog B st0
  rw [hrun] at hle
  simp only [StepOutcome.cu] at hle
  rw [hcu0, hc] at hle hlo
  have left : o'.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) -
      OfNat.ofNat ((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat) :=
    Weth.cu_sub_of_toInt hc' (by omega) (by omega)
  have hNB : (((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat ≤ B := by omega
  refine ⟨((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat), hNB, ?_⟩
  generalize ((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat) = N
    at left hNB ⊢
  rw [hst0] at hrun
  have budget' : Svm.heapCost env.heapSize + N ≤ cu := by omega
  have exec : ∀ (code : UInt64) (t' : Svm.TxnCtx), o'.getReg 0 = code →
      o'.mem.input.data.size = sr.buffer.size →
      (code = 0 → Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr
        false sr.preLens o'.mem.input.data = (.ok (), t')) →
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        if code = 0 then ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩
        else ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩ :=
    fun code t' r0 size back => bpfExecute_of_runWith invoke env rc (keyRel_default _ _ · _) ok
      input regions small cu N hcu heap heapMax budget' code size ⟨o', B, hrun, r0, left, rfl⟩ back
  have cellOff_eq : ∀ j, (cellLayout cl.K.sg).cellOff j = cellDataOff + 8 * j := fun _ => rfl
  refine ⟨fun hpass r hr => ?_, fun hpass hr => ?_, fun code hcode => ?_⟩
  · -- The checks pass and the step is `some r`.
    rw [hfail, hpass] at hstep
    simp only [hr] at hstep
    obtain ⟨m', hm', hcl, e⟩ := hstep
    have newlen := step_cells_length cl hr
    have hcellw : ∀ j, j < cl.K.sg.ncells → readU64LE m'.input.data (cellDataOff + 8 * j) =
        UInt64.ofBitVec ((cl.cells (cl.after r) ++ cl.results r).getD j 0) := by
      intro j hj
      have ha := slotAddr_inOff cl.K.sg (cellLayout cl.K.sg) (i := cl.K.sg.nargs + j) (by omega)
      have e := hcl j _ hj ha
      rw [load_slot hf hm' (by omega) ha, slotRead, ite_eq_left (by omega)] at e
      have io : inOff cl.K.sg (cellLayout cl.K.sg) (cl.K.sg.nargs + j) = cellDataOff + 8 * j := by
        unfold inOff
        rw [ite_eq_right (by omega), cellOff_eq]
        congr 2
        omega
      rw [io] at e
      exact Option.some.inj e
    have notIn : ∀ j, (j < cellDataOff ∨ cellDataOff + 8 * cl.K.sg.ncells ≤ j) →
        ¬ InCells cl.K.sg (cellLayout cl.K.sg) j := by
      rintro j hj ⟨c', hc', h₁, h₂⟩
      rw [cellOff_eq] at h₁ h₂
      omega
    have sz : m'.input.data.size = sr.buffer.size := hm'.inSize
    have keyw : ∀ i, i < 4 → readU64LE m'.input.data (cellRecOff + 8 + 8 * i) =
        readU64LE kc.bytes (8 * i) := fun i hi => by
      rw [← cb.r₂.key (8 * i) (by omega)]
      exact read64_congr fun x hx => by
        rw [Nat.add_assoc, hm'.inKeep _ (notIn _ (.inl (by omega)))]
    -- The check after the call.
    have hpf : preFail m' 0x400000000 (cellPost sh) =
        if NamedBy sh kc (cl.cells (cl.after r) ++ cl.results r) then none else some 18 := by
      generalize hnew : cl.cells (cl.after r) ++ cl.results r = new at hcellw newlen
      have hb := fun i (hi : i < 7) => hcellw (sh.nameAt + i) (by omega)
      have nm0 := hcellw sh.nameAt (by omega)
      have c6 := chkFail_one (P := new.getD (sh.nameAt + 6) 0 = 0)
        (holds_is8 hm' hS small (off := cellDataOff + 8 * (sh.nameAt + 6)) (by omega) 0 18)
        (by rw [beq_iff_eq, hb 6 (by decide)]; exact ofBitVec_eq_iff _ _)
      have c5 := chkFail_cons_and (P := new.getD (sh.nameAt + 5) 0 = 0)
        (holds_is8 hm' hS small (off := cellDataOff + 8 * (sh.nameAt + 5)) (by omega) 0 18)
        (by rw [beq_iff_eq, hb 5 (by decide)]; exact ofBitVec_eq_iff _ _) c6
      have c4 := chkFail_cons_and (P := new.getD (sh.nameAt + 4) 0 = 0)
        (holds_is8 hm' hS small (off := cellDataOff + 8 * (sh.nameAt + 4)) (by omega) 0 18)
        (by rw [beq_iff_eq, hb 4 (by decide)]; exact ofBitVec_eq_iff _ _) c5
      have c3 := chkFail_cons_and
        (P := new.getD (sh.nameAt + 3) 0 = (readU64LE kc.bytes (8 * 3)).toBitVec)
        (holds_same hm' hS small (o₁ := cellDataOff + 8 * (sh.nameAt + 3)) (o₂ := cellRecOff + 32)
          (by omega) (by omega) 18)
        (by rw [beq_iff_eq, hb 3 (by decide), show cellRecOff + 32 = cellRecOff + 8 + 8 * 3 by omega,
          keyw 3 (by decide)]; exact ofBitVec_eq_iff _ _) c4
      have c2 := chkFail_cons_and
        (P := new.getD (sh.nameAt + 2) 0 = (readU64LE kc.bytes (8 * 2)).toBitVec)
        (holds_same hm' hS small (o₁ := cellDataOff + 8 * (sh.nameAt + 2)) (o₂ := cellRecOff + 24)
          (by omega) (by omega) 18)
        (by rw [beq_iff_eq, hb 2 (by decide), show cellRecOff + 24 = cellRecOff + 8 + 8 * 2 by omega,
          keyw 2 (by decide)]; exact ofBitVec_eq_iff _ _) c3
      have c1 := chkFail_cons_and
        (P := new.getD (sh.nameAt + 1) 0 = (readU64LE kc.bytes (8 * 1)).toBitVec)
        (holds_same hm' hS small (o₁ := cellDataOff + 8 * (sh.nameAt + 1)) (o₂ := cellRecOff + 16)
          (by omega) (by omega) 18)
        (by rw [beq_iff_eq, hb 1 (by decide), show cellRecOff + 16 = cellRecOff + 8 + 8 * 1 by omega,
          keyw 1 (by decide)]; exact ofBitVec_eq_iff _ _) c2
      have c0 := chkFail_cons_and
        (P := new.getD (sh.nameAt + 0) 0 = (readU64LE kc.bytes (8 * 0)).toBitVec)
        (holds_same hm' hS small (o₁ := cellDataOff + 8 * sh.nameAt) (o₂ := cellRecOff + 8)
          (by omega) (by omega) 18)
        (by rw [beq_iff_eq, nm0, show cellRecOff + 8 = cellRecOff + 8 + 8 * 0 by omega,
          keyw 0 (by decide)]; exact ofBitVec_eq_iff _ _) c1
      have hseq : m'.load .b8 (0x400000000 + UInt64.ofNat (cellDataOff + 8 * sh.seqAt)) = some 0 ↔
          new.getD sh.seqAt 0 = 0 := by
        rw [hm'.load8 hS small (by omega), Option.some.injEq, hcellw sh.seqAt hsh.1]
        exact ofBitVec_eq_iff _ _
      have named : NamedBy sh kc new ↔ new.getD sh.seqAt 0 = 0 ∨
          (new.getD (sh.nameAt + 0) 0 = (readU64LE kc.bytes (8 * 0)).toBitVec ∧
            new.getD (sh.nameAt + 1) 0 = (readU64LE kc.bytes (8 * 1)).toBitVec ∧
            new.getD (sh.nameAt + 2) 0 = (readU64LE kc.bytes (8 * 2)).toBitVec ∧
            new.getD (sh.nameAt + 3) 0 = (readU64LE kc.bytes (8 * 3)).toBitVec ∧
            new.getD (sh.nameAt + 4) 0 = 0 ∧ new.getD (sh.nameAt + 5) 0 = 0 ∧
            new.getD (sh.nameAt + 6) 0 = 0) := by
        unfold NamedBy
        rw [drop_take7 new sh.nameAt (by omega)]
        simp only [addrWords, keyAddr, bytesAddr, List.cons_append, List.nil_append,
          List.cons.injEq, and_true]
      show (match Pre.fail m' 0x400000000 (.unlessZero (cellDataOff + 8 * sh.seqAt) _) with
        | some code => some code
        | none => preFail m' 0x400000000 []) = _
      show (match (if m'.load .b8 (0x400000000 + UInt64.ofNat (cellDataOff + 8 * sh.seqAt)) =
          some 0 then none else chkFail m' 0x400000000 _) with
        | some code => some code
        | none => none) = _
      simp only [Chk.code] at c0
      rw [c0]
      by_cases a : m'.load .b8 (0x400000000 + UInt64.ofNat (cellDataOff + 8 * sh.seqAt)) = some 0
      · rw [ite_eq_left a, ite_eq_left (named.mpr (.inl (hseq.mp a)))]
      · have a' := fun h => a (hseq.mpr h)
        rw [ite_eq_right a]
        by_cases q : new.getD (sh.nameAt + 0) 0 = (readU64LE kc.bytes (8 * 0)).toBitVec ∧
            new.getD (sh.nameAt + 1) 0 = (readU64LE kc.bytes (8 * 1)).toBitVec ∧
            new.getD (sh.nameAt + 2) 0 = (readU64LE kc.bytes (8 * 2)).toBitVec ∧
            new.getD (sh.nameAt + 3) 0 = (readU64LE kc.bytes (8 * 3)).toBitVec ∧
            new.getD (sh.nameAt + 4) 0 = 0 ∧ new.getD (sh.nameAt + 5) 0 = 0 ∧
            new.getD (sh.nameAt + 6) 0 = 0
        · rw [ite_eq_left q, ite_eq_left (named.mpr (.inr q))]
        · rw [ite_eq_right q, ite_eq_right (fun hn => (named.mp hn).elim a' q)]
    rw [hpf] at e
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · -- Accepted: the cell's new words, read back.
      rw [ite_eq_left hn] at e
      rw [e] at hmatch
      obtain ⟨-, r0, hmo⟩ := hmatch
      rw [frameMask_zero] at hmo
      rw [← hmo] at hm' hcellw sz keyw
      have fitsB := cb.r₂.fits
      have win : recordData o'.mem.input.data cellRecOff ac.data.size =
          wordBytes (cl.cells (cl.after r) ++ cl.results r) := by
        unfold recordData
        show o'.mem.input.data.extract cellDataOff (cellDataOff + ac.data.size) = _
        have cut := seg_extract o'.mem.input.data cellDataOff ac.data.size (by omega)
        refine Weth.bytes_eq_of_words cl.K.sg.ncells
          (by rw [ByteArray.size_extract]; omega) (by rw [wordBytes_size, newlen]) fun m hm8 => ?_
        rw [← cut.read64 (8 * m) (by rw [ByteArray.size_extract]; omega), hcellw m hm8,
          wordBytes_read _ _ (by rw [newlen]; exact hm8)]
      let acct : Nat → Svm.Account := cellAcc aa pa ac ck
      have count := call.count
      have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
        fun i hi => by omega
      have off₁ : recOff acct 1 = prRecOff := by
        show 8 + (Layout.aligned aa.data.size + 10336) = _
        rw [call.signerSize]; unfold Layout.aligned; omega
      have off₂ : recOff acct 2 = cellRecOff := by
        show 8 + (Layout.aligned aa.data.size + 10336) + (Layout.aligned pa.data.size + 10336) = _
        rw [call.signerSize, call.principalSize]; unfold Layout.aligned; omega
      have off₃ : recOff acct 3 = clockRecOff cl.K.sg := by
        show 8 + (Layout.aligned aa.data.size + 10336) + (Layout.aligned pa.data.size + 10336) +
          (Layout.aligned ac.data.size + 10336) = _
        rw [call.signerSize, call.principalSize, call.cellSize]; unfold Layout.aligned; omega
      have keep : ∀ (x : ByteArray) (base : Nat), Seg sr.buffer (base + 88) x →
          (base + 88 + x.size ≤ cellDataOff ∨ cellDataOff + 8 * cl.K.sg.ncells ≤ base + 88) →
          recordData o'.mem.input.data base x.size = x := fun x base hx hb => by
        unfold recordData
        show o'.mem.input.data.extract (base + 88) (base + 88 + x.size) = x
        exact (hx.frame sz fun i hi => hm'.inKeep _ (notIn _ (by omega))).extract
      have data₀ : recordData o'.mem.input.data 8 aa.data.size = aa.data :=
        keep aa.data 8 cb.r₀.dataSeg (.inl (by rw [call.signerSize]; omega))
      have data₁ : recordData o'.mem.input.data prRecOff pa.data.size = pa.data :=
        keep pa.data prRecOff cb.r₁.dataSeg (.inl (by rw [call.principalSize]; omega))
      have data₃ : recordData o'.mem.input.data (clockRecOff cl.K.sg) ck.data.size = ck.data :=
        keep ck.data (clockRecOff cl.K.sg) cb.r₃.dataSeg (.inr (by omega))
      have des := deserialize_frame (Svm.SerializeCfg.ofFeatures env.features) hvas t instr
        #[0, 40, cellDataLen cl.K.sg, 40] sr.buffer o'.mem.input.data acct prog rules.growth
        (fun i hi => call.fresh i (by omega))
        (fun i hi => by
          rcases below i hi with rfl | rfl | rfl | rfl
          · exact call.acc₀
          · exact call.acc₁
          · exact call.acc₂
          · exact call.acc₃)
        (fun i hi => by
          rcases below i hi with rfl | rfl | rfl | rfl
          · show (0 : Nat) = aa.data.size; rw [call.signerSize]
          · show (40 : Nat) = pa.data.size; rw [call.principalSize]
          · show cellDataLen cl.K.sg = ac.data.size; rw [call.cellSize]
          · show (40 : Nat) = ck.data.size; rw [call.clockSize])
        (fun i hi => by
          rcases below i hi with rfl | rfl | rfl | rfl
          · exact ⟨_, _, cb.r₀⟩
          · exact ⟨_, _, by rw [off₁]; exact cb.r₁⟩
          · exact ⟨_, _, by rw [off₂]; exact cb.r₂⟩
          · exact ⟨_, _, by rw [off₃]; exact cb.r₃⟩)
        (fun i hi => by
          rcases below i hi with rfl | rfl | rfl | rfl
          · exact rules.lamports₀
          · exact rules.lamports₁
          · exact rules.lamports₂
          · exact rules.lamports₃)
        (fun i hi => by
          unfold Svm.maxPermittedDataLength
          rcases below i hi with rfl | rfl | rfl | rfl
          · show aa.data.size ≤ _; rw [call.signerSize]; decide
          · show pa.data.size ≤ _; rw [call.principalSize]; decide
          · show ac.data.size ≤ _; omega
          · show ck.data.size ≤ _; rw [call.clockSize]; decide)
        sz
        (fun j hj => by
          have h₂ := hj 2 (by omega)
          rw [off₂] at h₂
          have s₂ : (acct 2).data.size = ac.data.size := rfl
          rw [s₂] at h₂
          exact hm'.inKeep j fun ⟨c', hc', l₁, l₂⟩ => h₂ ⟨by rw [cellOff_eq] at l₁; omega,
            by rw [cellOff_eq] at l₂; omega⟩)
        (fun i hi => by
          rcases below i hi with rfl | rfl | rfl | rfl
          · exact .inr data₀
          · exact .inr (by rw [off₁]; exact data₁)
          · exact .inl ⟨rules.writable, rules.owner⟩
          · exact .inr (by rw [off₃]; exact data₃))
      rw [← pre] at des
      rw [exec 0 _ r0 sz (fun _ => des), ite_eq_left rfl, count]
      have ne₂₃ := idx_ne (j := 2) (by decide) (by rw [count]; decide) (call.fresh 3 (by decide))
      have wb : writeBack t instr o'.mem.input.data acct 4 =
          (((t.setAccount (instr.accounts.getD 0 default).indexInTxn aa).setAccount
            (instr.accounts.getD 1 default).indexInTxn pa).setAccount
            (instr.accounts.getD 2 default).indexInTxn
              { ac with data := wordBytes (cl.cells (cl.after r) ++ cl.results r) }).setAccount
            (instr.accounts.getD 3 default).indexInTxn ck := by
        show ((((t.setAccount (idxOf instr 0)
            { aa with data := recordData o'.mem.input.data (recOff acct 0) aa.data.size }).setAccount
            (idxOf instr 1)
            { pa with data := recordData o'.mem.input.data (recOff acct 1) pa.data.size }).setAccount
            (idxOf instr 2)
            { ac with data := recordData o'.mem.input.data (recOff acct 2) ac.data.size }).setAccount
            (idxOf instr 3)
            { ck with data := recordData o'.mem.input.data (recOff acct 3) ck.data.size }) = _
        rw [off₁, off₂, off₃, show recOff acct 0 = 8 from rfl, data₀, data₁, win, data₃]
        rfl
      rw [wb, setAccount_self call.acc₀, setAccount_self call.acc₁,
        setAccount_self (by rw [setAccount_get _ call.acc₂, ite_eq_right ne₂₃]; exact call.acc₃)]
    · -- Accepted, but the cell is named by another address: code 18.
      rw [ite_eq_right hn] at e
      rw [e] at hmatch
      obtain ⟨-, r0, hmo⟩ := hmatch
      rw [frameMask_zero] at hmo
      rw [exec 18 t r0 (by rw [hmo]; exact sz) (fun e => absurd e (by decide)),
        ite_eq_right (by decide)]
      rfl
  · -- The checks pass and the step is `none`: the program rejects.
    rw [hfail, hpass] at hstep
    simp only [hr] at hstep
    obtain ⟨m', hm', e⟩ := hstep
    rw [e] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [frameMask_zero] at hmo
    rw [← hmo] at hm'
    rw [exec rejectCode t r0 hm'.inSize (fun e => absurd e (by decide)), ite_eq_right (by decide)]
  · -- A check fails.
    rw [hfail, hcode] at hstep
    simp only at hstep
    rw [hstep] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [frameMask_zero] at hmo
    rw [exec code t r0 (by rw [hmo, hin]) (fun e => absurd e (callFail_ne_zero hcode)),
      ite_eq_right (callFail_ne_zero hcode)]

/-! ## The voice -/

/-- A name whose first four words are an address and whose other three are zero. -/
def addrName (x : Addr) : Kit.Name :=
  ⟨x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec, 0, 0, 0⟩

theorem name_words_inj {x y : Kit.Name} : x.words = y.words ↔ x = y := by
  cases x; cases y
  simp only [Kit.Name.words, List.cons.injEq, and_true, Kit.Name.mk.injEq]

/-- **The check after a call, in a class's own terms.** With the shape at the places the class's
    `Kit.Named` gives, a cell whose state words are those of `s` (whatever result words follow
    them) is vacant or named by its account's key `kc` exactly when the class's sequence number
    of `s` is zero or the class's name of `s` is the address's (`addrName`). -/
theorem namedBy_iff {C S R Y : Type} {cl : Kit.Class C S R Y} (n : Kit.Named cl) {sh : CellShape}
    (hseq : sh.seqAt = n.seqAt) (hname : sh.nameAt = n.nameAt)
    (hfit : n.seqAt < cl.k ∧ n.nameAt + 7 ≤ cl.k) (kc : Svm.Pubkey) (s : S) (tail : List Word) :
    NamedBy sh kc (cl.cells s ++ tail) ↔ n.seq s = 0 ∨ n.name s = addrName (keyAddr kc) := by
  have hl := cl.cells_len s
  have e₁ : (cl.cells s ++ tail).getD sh.seqAt 0 = n.seq s := by
    rw [hseq, gd_append_lt _ _ _ (by omega), n.seq_at]
  have e₂ : ((cl.cells s ++ tail).drop sh.nameAt).take 7 = (n.name s).words := by
    rw [hname, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega), n.name_at]
  have e₃ : addrWords (keyAddr kc) ++ [0, 0, 0] = (addrName (keyAddr kc)).words := rfl
  unfold NamedBy
  rw [e₁, e₂, e₃, name_words_inj]

/-- The voice's shape is where `Voice.named` keeps its sequence number and name. -/
theorem voiceShape_named :
    voiceShape.seqAt = Voice.named.seqAt ∧ voiceShape.nameAt = Voice.named.nameAt := ⟨rfl, rfl⟩

theorem voice_named (kc : Svm.Pubkey) (st : Voice.St) (why : Word) :
    NamedBy voiceShape kc (st.cells ++ [why]) ↔ st.seq = 0 ∨ st.self = addrName (keyAddr kc) :=
  namedBy_iff Voice.named voiceShape_named.1 voiceShape_named.2 (by decide) kc st [why]

/-- **The voice cell on Solana: the runtime does to the cell's account what `Voice.step`
    says, for a call made by the registered principal whose key signed it.**
    `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the voice's
    operation table for the principal registry at `reg` (`voiceCell reg`), on a call whose
    account `0` is a signer with key `ka`, account `1` a principal account (its data a 32-byte
    key `pkey`, then the principal's word `p`), account `2` the voice's cell with key `kc` (its
    data the nine words of the voice's state `st`, then one word `w`, the refusal code the
    previous call left) and account `3` an account with key `kk` whose data begins with the word
    `slot`, with the instruction data the fifteen words of the call `c`, all little-endian
    (`wordBytes`), charges the heap cost and `N ≤ B` units, and:

    * when the signer signed, the registry `reg` owns account `1`, `pkey` is the signer's key,
      account `3` is the Clock, and the call's context words are those of the principal `p`
      calling on its own authority at the Clock's slot (`c.caller = p`, `c.actor = p`,
      `c.floor = 0`, `c.ceil = 2^64 - 1`, `c.co = 0`, `c.era = slot`):
      - if `Voice.step c st = some r` and the voice after the step is vacant (`r.st.seq = 0`)
        or named by the cell account's address (`r.st.self` is its four words, then three
        zeros), it succeeds, and the transaction's accounts are as before except the cell's
        data, which is the nine words of `r.st`, then `r.why` (`0` when the call was accepted,
        the code of the reason when it was refused);
      - if `Voice.step c st = some r` and the voice after the step is named otherwise, it fails
        with the program error `18` and the accounts are as before;
      - if `Voice.step c st = none` (the call's tag names no operation), it fails with the
        program error `rejectCode` and the accounts are as before;
    * otherwise it fails with the program error of the first of those conditions that does not
      hold (`callFail`: `3`, `7`, `8`, `13`, `15`, `16`, `17` in that order), and the accounts are
      as before.

    Hypotheses, and who discharges them: `h`, `hB` and `hframe`, the emitter
    `solana-lift-cell voice` (it evaluates the equations when it writes the ELF and its bound); `rc`, `certifyRuntime`
    on the ELF's bytes; `prog`, `call`, `hpk`, `hpd`, `hdata`, `hix`, `hck`, the transaction
    (program id, accounts, keys, data) and transaction loading; `rules`, the transaction's
    writable flag, the deployment (the program owns the cell), the runtime's growth accounting
    and the bank's account invariants, used only when the program succeeds; `hcu`, `heap`,
    `heapMax`, `budget`, the invocation's compute budget and heap. The arithmetic side
    conditions of `cell_bpfExecute` are discharged here by evaluation on the voice's program,
    and its `hargs` by `rfl`.

    Not stated here: that the principal account's word `p` was issued to the key `pkey` by the
    registry, which is the registry's own theorem (`Principal.World.register_ok`) together with
    the runtime's rule that only the registry's program writes the accounts it owns; and that
    the Clock account holds the bank's current slot, which is the runtime's. -/
theorem voice_bpfExecute (reg : Addr) (invoke : Svm.Invoker) (env : Svm.ExecEnv)
    {out : CompiledElf} (rc : RuntimeCertificate env.features out.elf)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false)
    (h : compileToElf (voiceCell reg) = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    (hframe : frameWords (voiceCell reg) = 0)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kp kc kk : Svm.Pubkey}
    {aa pa ac ck : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall Voice.sg t instr ka kp kc kk aa pa ac ck)
    (rules : CellRules t instr pk aa pa ac ck) (c : Voice.Call) (st : Voice.St) (w : Word)
    (hdata : ac.data = wordBytes (st.cells ++ [w])) (hix : instr.data = wordBytes c.words)
    (pkey : ByteArray) (p : Word) (hpk : pkey.size = 32) (hpd : pa.data = pkey ++ wordBytes [p])
    (slot : Word) (rest : ByteArray) (hck : ck.data = wordBytes [slot] ++ rest)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      ((instr.accounts.getD 0 default).isSigner = true → keyAddr pa.owner = reg →
        pkey = ka.bytes → keyAddr kk = clockAddr → c.caller = p → c.actor = p → c.floor = 0 →
        c.ceil = Kit.maxW → c.co = 0 → c.era = slot →
        (∀ r, Voice.step c st = some r → (r.st.seq = 0 ∨ r.st.self = addrName (keyAddr kc)) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t.setAccount (instr.accounts.getD 2 default).indexInTxn
                { ac with data := wordBytes (r.st.cells ++ [r.why]) },
              cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
        (∀ r, Voice.step c st = some r → ¬ (r.st.seq = 0 ∨ r.st.self = addrName (keyAddr kc)) →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 18)⟩) ∧
        (Voice.step c st = none →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩)) ∧
      (∀ code, callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
          c.words = some code →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩) := by
  obtain ⟨N, hN, hacc, hrej, hfail⟩ := cell_bpfExecute Voice.cls reg voiceShape invoke env rc hvas h hB
    hframe
    (by unfold argsOff ixLenOff clockRecOff cellDataOff cellRecOff prRecOff cellDataLen; decide)
    (by decide) (by decide +kernel) (by decide)
    (by
      have e : cellFuel Voice.cls.K.sg (cellPre reg Voice.cls.K.sg) (cellPost voiceShape) Voice.cls.k
          Voice.cls.prog =
        cellFuel Voice.cls.K.sg (cellPre ⟨0, 0, 0, 0⟩ Voice.cls.K.sg) (cellPost voiceShape)
          Voice.cls.k Voice.cls.prog := rfl
      rw [e]
      decide +kernel)
    prog call rules c st [w] rfl
    hdata hix pkey p hpk hpd slot rest hck cu hcu heap heapMax budget
  refine ⟨N, hN, fun hs hown hkey hclk hcaller hactor hfloor hceil hco hera => ?_, hfail⟩
  have pass : callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot
      c.words = none := by
    have w1 : c.words.getD 1 0 = p := hcaller
    have w16 : c.words.getD 2 0 = c.words.getD 1 0 ∧ c.words.getD 3 0 = 0 ∧
        c.words.getD 4 0 = Kit.maxW ∧ c.words.getD 7 0 = 0 :=
      ⟨hactor.trans hcaller.symm, hfloor, hceil, hco⟩
    have w5 : c.words.getD 5 0 = slot := hera
    unfold callFail
    rw [ite_eq_left hs, ite_eq_left hown, ite_eq_left hkey, ite_eq_left hclk, ite_eq_left w1,
      ite_eq_left w16, ite_eq_left w5]
  refine ⟨fun r hr hn => (hacc pass r hr).1 ((voice_named kc r.st r.why).mpr hn),
    fun r hr hn => (hacc pass r hr).2 (fun h' => hn ((voice_named kc r.st r.why).mp h')),
    hrej pass⟩

#assert_std_axioms cell_checks cell_bpfExecute voice_bpfExecute

end SolanaLift.Compile.Bushel
