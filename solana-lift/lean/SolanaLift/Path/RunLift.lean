import SolanaLift.Path.CheckedLane
import SolanaLift.Path.RunDump
import SolanaLift.Path.Prune
import Svm.Spec.Runtime.Ids
import SolanaLift.SvmCrypto

/-!
# A path of a run, from the machine the runtime entered it in

Current mainnet maps a program's input as several regions (each account's data in its own
region, `GuestMem.extRegions` in trjitt's machine), at addresses that are the offsets of the
aligned layout from `inputBase`. `svm-test dump-tx` records each run's entry machine with every
region (`SolanaLift.Path.RunDump`). This file lifts such a run from the machine the runtime
entered it in, for every program and every input of the run's shape.

* `RunShape`: what of a run's entry machine is fixed for a path: the registers, the stack and
  heap sizes, and each input region's offset, size and writability.
* `spaceVm`: trjitt's machine for a shape and an input space (the bytes at each offset from
  `inputBase`; a region's bytes are the space's at its offsets). `RunDump.entryVm` is
  `spaceVm` of the recorded shape and space, so the replay of a record runs this machine.
* `runCtx`, `runSt`: the symbolic executor's context and entry state for a shape and the
  space bytes it fixes (`known`); every other byte of the space is a variable of the path.
* `run_entry_rel`: the entry machine on any space holding the known bytes is related to
  `runSt`.
* `run_path`: a path the executor accepts from `runSt` is a run of the reference machine from
  `spaceVm`, ending successfully with register 0 and the units the path computes.
* `exitSpec`, `run_lowerPath`: the circuit of the path's conditions and its register 0, and
  what a satisfying witness of it establishes: the machine halts successfully from `spaceVm`
  with register 0 the circuit's output. For a run that returns a nonzero code (a failing
  instruction) that code is all the runtime keeps: `Svm.bpfExecute` then returns the
  transaction context unchanged and `.fail (programError code)`.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- The facts of a shape the relation needs, on a space of `n` bytes: eleven registers, the
first region at offset zero and writable, every region inside the space, the space under
4 GiB. -/
def RunShape.ok (sh : RunShape) (n : Nat) : Bool :=
  sh.regs.size == 11 && sh.first.off == 0 && sh.first.writable && decide (n < 2 ^ 32) &&
    sh.regions.all fun r => r.off + r.size ≤ n

/-- The sysvars a lifted run may read (`Sym.Ctx.sysvars`), each at the size the runtime's sysvar
cache serves it (Svm `SysvarCache.byId`; the slot hashes and the stake history at their full 512
entries), laid out one after another as words of `Env.vars` from word 0. Their bytes are the
slot's: `Sym.SvRel` relates the words to the table the handler serves. -/
def slotSysvars : List SvShape :=
  let ids : List (Svm.Pubkey × Nat) :=
    [(Svm.Pubkey.sysvarClock, 40), (Svm.Pubkey.sysvarRent, 17), (Svm.Pubkey.sysvarEpochSchedule, 33),
      (Svm.Pubkey.sysvarLastRestartSlot, 8), (Svm.Pubkey.sysvarEpochRewards, 81),
      (Svm.Pubkey.sysvarSlotHashes, 20488), (Svm.Pubkey.sysvarStakeHistory, 16392)]
  (ids.foldl (fun (acc, base) (k, n) => (acc ++ [{ id := k.bytes, base, size := n }], base + (n + 7) / 8))
    (([] : List SvShape), 0)).1

/-- The words of `Env.vars` holding the sysvar bytes a run read (`RunDump.sysvarReads`), in the
layout of `slotSysvars`; a byte no read covers is zero. -/
def slotVars (reads : List (ByteArray × Nat × ByteArray)) : List UInt64 :=
  slotSysvars.flatMap fun sh =>
    let n := (sh.size + 7) / 8
    let d := reads.foldl (fun d (id, off, b) =>
        if id = sh.id ∧ off + b.size ≤ 8 * n then b.copySlice 0 d off b.size else d)
      (ByteArray.mk (Array.replicate (8 * n) 0))
    (List.range n).map fun w =>
      (List.range 8).foldl (fun x i => x ||| ((d.get! (8 * w + i)).toUInt64 <<< (8 * i).toUInt64)) 0

/-- The little-endian words of a sysvar's data `d` at the shape `sh` (`(sh.size + 7) / 8` of them;
a byte past the data's end is zero). -/
def svWords (sh : SvShape) (d : ByteArray) : List UInt64 :=
  (List.range ((sh.size + 7) / 8)).map fun w => readU64LE d (8 * w)

/-- The words of `Env.vars` holding a sysvar table's data in the layout of `slotSysvars`: what the
receiver computes from the bank's sysvar cache (`tableOf`). -/
def slotWords (sv : SvmSyscalls.SysvarTable) : List UInt64 :=
  slotSysvars.flatMap fun sh => svWords sh ((sv.find sh.id).getD ByteArray.empty)

/-- Shapes laid out one after another from word `b`. -/
def SvLaid : List SvShape → Nat → Prop
  | [], _ => True
  | sh :: L, b => sh.base = b ∧ SvLaid L (b + (sh.size + 7) / 8)

theorem slotSysvars_laid : SvLaid slotSysvars 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem laid_getD (f : SvShape → List UInt64) (hf : ∀ sh, (f sh).length = (sh.size + 7) / 8) :
    ∀ (L : List SvShape) (pre : List UInt64), SvLaid L pre.length → ∀ sh ∈ L, ∀ w, w < (sh.size + 7) / 8 →
      (pre ++ L.flatMap f).getD (sh.base + w) 0 = (f sh).getD w 0
  | [], _, _, _, h, _, _ => by cases h
  | sh' :: L, pre, ⟨hb, hl⟩, sh, hm, w, hw => by
    rw [List.flatMap_cons, ← List.append_assoc]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [List.append_assoc, hb, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hf]; exact hw),
        ← List.getD_eq_getElem?_getD]
    · exact laid_getD f hf L (pre ++ f sh') (by rw [List.length_append, hf]; exact hl) sh hm w hw

theorem svWords_getD (sh : SvShape) (d : ByteArray) {w : Nat} (hw : w < (sh.size + 7) / 8) :
    (svWords sh d).getD w 0 = readU64LE d (8 * w) := by
  simp [svWords, List.getD_eq_getElem?_getD, hw]

/-- **The sysvar words of a lift are the table's.** For a table that holds each sysvar of
`slotSysvars` at its size (the runtime's cache does: Svm `SysvarCache.byId` at full slot hashes and
stake history), the words `slotWords` of the table are what `SvRel` asks of a lifted path's
environment, for every input space. Who discharges `hsz`: the receiver, of the bank's cache
(`tableOf`, `find_tableOf`). -/
theorem svRel_slot {sv : SvmSyscalls.SysvarTable}
    (hsz : ∀ sh ∈ slotSysvars, ∃ d, sv.find sh.id = some d ∧ d.size = sh.size)
    {cx : Ctx} (hcx : cx.sysvars = slotSysvars) {ρ : Env} (hv : ρ.vars = slotWords sv) :
    SvRel cx ρ sv := by
  intro sh hm
  rw [hcx] at hm
  obtain ⟨d, hd, hs⟩ := hsz sh hm
  refine ⟨d, hd, hs, fun j hj => ?_⟩
  have hw : j / 8 < (sh.size + 7) / 8 := by omega
  have hg := laid_getD (fun sh => svWords sh ((sv.find sh.id).getD ByteArray.empty))
    (fun sh => by simp [svWords]) slotSysvars [] slotSysvars_laid sh hm (j / 8) hw
  rw [List.nil_append, hd, Option.getD_some, svWords_getD sh d hw] at hg
  simp only [SvShape.byte, E.eval, hv]
  rw [show slotWords sv = slotSysvars.flatMap _ from rfl] at *
  rw [hg]
  have := bsel_rd d .b8 (8 * (j / 8)) (j % 8) (by rw [show (MemWidth.b8.bytes).toNat = 8 from rfl]; omega)
  simp only [readInput] at this
  rw [this, show 8 * (j / 8) + j % 8 = j by omega]
  simp

/-- The executor's context for runs of shape `sh` whose space bytes at the offsets of `known`
are fixed, reading the sysvars `svs` (`slotSysvars` for a lift) as words of `Env.vars`, with
the executor's syscall rules for `keys` (all of them by default; `SolanaLift.Path.liftCtx` keeps
those the bridge to `Svm` covers), and the runtime's hash and curve decision (`svmCrypto`) for
the derivations' call records. -/
def runCtx (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape)
    (known : List (Nat × UInt8)) (svs : List SvShape := []) (keys : List UInt32 := allKeys) : Ctx :=
  let vm := scenarioVm image prog ByteArray.empty 0
  { ver := prog.version, cfg := prog.cfg, code := [(0, prog.insns)]
    stack := ⟨0x200000000, sh.stack⟩
    heap := ⟨0x300000000, sh.heap⟩
    input := ⟨inputBase + sh.first.off.toUInt64, sh.first.size⟩
    rodata := ⟨vm.mem.rodata.vaddr, vm.mem.rodata.data.size⟩
    known, ro := roOf image
    ext := sh.rest.map fun r => ⟨inputBase + r.off.toUInt64, r.size, r.writable⟩
    sysvars := svs, keys, crypto := svmCrypto }

/-- `ρ` with the words of the call records among `cs` (newest first): each call's digest as four
little-endian words from its `out` and its curve decision at `out + 4`, as `cr` computes them,
so the oracle takes the values the run takes after a derivation. -/
def withCalls (cr : Trjitt.SvmSyscalls.Crypto) (ρ : Env) (cs : List Cond) : Env :=
  cs.foldr (fun c ρ => match c with
    | .call k =>
      let d := cr.sha256 (k.msgBytes ρ)
      let word (i : Nat) : UInt64 := (List.range 8).foldl
        (fun acc j => acc ||| ((d.get! (8 * i + j)).toUInt64 <<< (8 * j).toUInt64)) 0
      let curve : UInt64 := if cr.onCurve d then 1 else 0
      let n := max ρ.vars.length (k.out + 5)
      let vs := (ρ.vars ++ List.replicate (n - ρ.vars.length) 0).toArray
      let vs := (List.range 4).foldl (fun a i => a.set! (k.out + i) (word i)) vs
      { ρ with vars := (vs.set! (k.out + 4) curve).toList }
    | _ => ρ) ρ

/-- The executor's entry state: the shape's registers as constants, and the values the path
takes for the addresses that are not constants (`Sym.addrOf`), in order. -/
def runSt (prog : VerifiedProgram) (sh : RunShape) (gs : List UInt64) : St :=
  { pc := prog.entryPc, regs := sh.regs.map .k, frames := #[], stack := [], heap := [],
    input := [], used := 0, steps := 0, guesses := gs }

/-- The environment of a path on the space `space`, the sysvar words `vars` (`slotVars`), with
the runtime's hash and curve decision (`runCtx`'s). -/
def spaceEnv (prog : VerifiedProgram) (space : ByteArray) (vars : List UInt64 := []) : Env :=
  { ver := prog.version, input := space, vars, crypto := svmCrypto }

/-! ## The entry relation -/

theorem extract_size' {b : ByteArray} {a n : Nat} (h : a + n ≤ b.size) :
    (b.extract a (a + n)).size = n := by
  rw [ByteArray.size_extract]; omega

theorem extract_get!' {b : ByteArray} {a n i : Nat} (h : a + n ≤ b.size) (hi : i < n) :
    (b.extract a (a + n)).get! i = b.get! (a + i) := by
  have bs : b.data.size = b.size := rfl
  rw [Contract.get!_eq, Contract.get!_eq, ByteArray.data_extract, Array.getElem?_extract,
    ite_eq_left (by omega)]

/-- An input-space byte nothing has written evaluates to the space's byte. -/
theorem inputByte_eval {known : List (Nat × UInt8)} {space : ByteArray}
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v) (cx : Ctx) (hk : cx.known = known)
    (ρ : Env) (hρ : ρ.input = space) (k : Nat) :
    ((inputByte cx k).eval ρ).toUInt8 = space.get! k := by
  unfold inputByte
  rw [hk]
  subst hρ
  cases h : lookup known k with
  | some v => simp only [E.eval]; rw [toUInt8_toUInt64]; exact (hknown k v h).symm
  | none => simp only [E.eval]; rw [toUInt8_toUInt64]

theorem ok_parts {sh : RunShape} {n : Nat} (h : sh.ok n = true) :
    sh.regs.size = 11 ∧ sh.first.off = 0 ∧ sh.first.writable = true ∧ n < 2 ^ 32 ∧
      ∀ r ∈ sh.regions, r.off + r.size ≤ n := by
  simp only [RunShape.ok, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem first_mem {sh : RunShape} (h : 0 < sh.regions.size) : sh.first ∈ sh.regions := by
  unfold RunShape.first
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Array.getElem_mem h

theorem rest_mem {sh : RunShape} {i : Nat} (hi : i < sh.rest.size) : sh.rest[i] ∈ sh.regions := by
  unfold RunShape.rest at hi ⊢
  rw [Array.getElem_extract]
  exact Array.getElem_mem _

/-- **The entry states are related.** On any space holding the known bytes and every region of
an `ok` shape, with any units, sysvars and sysvar words. -/
theorem run_entry_rel (image : LoadedElf) (prog : VerifiedProgram) {sh : RunShape}
    {known : List (Nat × UInt8)} {space : ByteArray} {svs : List SvShape} {ks : List UInt32} {vars : List UInt64}
    (gs : List UInt64) (cu : Int64)
    (hok : sh.ok space.size = true) (hne : 0 < sh.regions.size)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v) :
    Rel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) cu.toInt (runSt prog sh gs)
      (spaceVm image prog sh space cu) := by
  obtain ⟨hregs, hoff, hw, hsmall, hfit⟩ := ok_parts hok
  have hf := hfit _ (first_mem hne)
  refine ⟨rfl, hregs, by simp [runSt, hregs], ?_, rfl, ?_, ?_,
    zero_region _ _ sh.stack _ _ rfl rfl rfl (fun _ => rfl),
    zero_region _ _ sh.heap _ _ rfl rfl rfl (fun _ => rfl),
    ⟨rfl, extract_size' hf, hw, ?_⟩, ⟨rfl, rfl, ?_⟩, by simp [spaceVm, runCtx], ?_⟩
  · intro i hi
    show sh.regs[i]! = ((sh.regs.map E.k)[i]!).eval _
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by simp; omega), Array.getElem_map]
    rfl
  · intro i h
    exact absurd h (Nat.not_lt_zero i)
  · show cu.toInt = cu.toInt - ((0 : Nat) : Int)
    omega
  · intro j hj
    show (space.extract sh.first.off (sh.first.off + sh.first.size)).get! j = _
    rw [extract_get!' hf hj, hoff, Nat.zero_add]
    simp only [St.cell, runSt, Log.byteAt, runCtx]
    cases hk : lookup known j with
    | some v => simp only [E.eval]; rw [toUInt8_toUInt64]; exact hknown j v hk
    | none => simp only [E.eval, spaceEnv]; rw [toUInt8_toUInt64]
  · intro j v h _
    exact (lookup_map (fun i => image.rodata.get! i) _ j v h).symm
  · intro i hi
    have hi' : i < sh.rest.size := by simpa [runCtx] using hi
    have hr := hfit _ (rest_mem hi')
    have hx : (runCtx image prog sh known svs ks).ext[i]! =
        ⟨inputBase + sh.rest[i].off.toUInt64, sh.rest[i].size, sh.rest[i].writable⟩ := by
      rw [getElem!_pos (runCtx image prog sh known svs ks).ext i hi]
      simp [runCtx]
    have hs : (spaceVm image prog sh space cu).mem.extRegions[i]! = regionOf space sh.rest[i] := by
      rw [getElem!_pos (spaceVm image prog sh space cu).mem.extRegions i (by simpa [spaceVm] using hi')]
      simp [spaceVm]
    rw [hx, hs]
    refine ⟨rfl, extract_size' hr, rfl, fun j hj => ?_⟩
    show (space.extract sh.rest[i].off (sh.rest[i].off + sh.rest[i].size)).get! j = _
    rw [extract_get!' hr hj]
    have hb : (runCtx image prog sh known svs ks).extBase i = sh.rest[i].off := by
      have hlt : sh.rest[i].off < 2 ^ 64 := by omega
      unfold Ctx.extBase
      simp only [runCtx, Array.getElem?_map, Array.getElem?_eq_getElem hi', Option.map_some,
        Option.getD_some, hoff]
      rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero, UInt64.add_comm inputBase, UInt64.add_sub_cancel]
      simp [Nat.toUInt64, Nat.mod_eq_of_lt hlt]
    simp only [St.cell, runSt, extByteAt, Option.getD_none, hb]
    exact (inputByte_eval hknown (runCtx image prog sh known svs ks) rfl (spaceEnv prog space vars) rfl _).symm


/-- An `ok` shape has a first region: the default region is not writable. -/
theorem ok_nonempty {sh : RunShape} {n : Nat} (h : sh.ok n = true) : 0 < sh.regions.size := by
  obtain ⟨-, -, hw, -⟩ := ok_parts h
  rcases Nat.eq_zero_or_pos sh.regions.size with h0 | h0
  · have : sh.first = default := by
      unfold RunShape.first
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl
    rw [this] at hw
    cases hw
  · exact h0

/-- The context describes the program, when its slot table has one entry per slot. -/
theorem runCtx_agrees (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape)
    (known : List (Nat × UInt8)) (slots : prog.insns.size = prog.numSlots) (svs : List SvShape := [])
    (ks : List UInt32 := allKeys) :
    Agrees (runCtx image prog sh known svs ks) prog :=
  let h := entry_agrees image prog 0 [] slots
  ⟨h.ver, h.cfg, h.code⟩

/-! ## The run -/

/-- A run of the executor to the outermost exit from `runSt` ends related (`Sym.Rel`) to a run of
trjitt's machine from `spaceVm` that halts successfully. The hypotheses are `run_path`'s. -/
theorem run_path_rel {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} {ks : List UInt32}
    (hsys : SysOkOn ks prog.cfg sv 1 svmCrypto sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget fuel : Nat} {hints rest : List Bool}
    {final : St} {conds : List Cond}
    (ran : run (runCtx image prog sh known svs ks) none (fun _ => false) budget fuel (runSt prog sh gs)
      hints [] = .ok (.exit final, rest, conds))
    {space : ByteArray} (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v)
    {vars : List UInt64} (hsv : SvRel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) sv)
    (hbud : (budget : Int) ≤ cu.toInt)
    (hc : ∀ x ∈ conds, x.holds (spaceEnv prog space vars)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      Rel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) cu.toInt final out := by
  obtain ⟨out, rel, k, hk⟩ :=
    run_sound (p := prog) (sys := sys) (ρ := spaceEnv prog space vars) (c0 := cu.toInt)
      (runCtx_agrees image prog sh known slots svs ks) rfl hsys hsv rfl hbud fuel _ _ hints [] _ rest conds
      (run_entry_rel image prog gs cu hok (ok_nonempty hok) hknown) ran hc
  exact ⟨out, k, hk, rel⟩

/-- **A path the executor accepts from a run's entry is a run.** `ran` is a symbolic run to the
outermost exit from `runSt` for spaces of shape `sh` whose bytes at the offsets of `known` are
fixed. Then on every space of that shape (`hok`) holding the known bytes (`hknown`) on which the
path's conditions hold (`hc`), with units covering the path's budget (`hbud`), the reference
machine halts successfully from `spaceVm`, with register 0 the path's final register 0 and the
path's units spent.

Who discharges the hypotheses: `slots` and `hsys` are facts of the program certificate and of
the syscall handler (`sys_ok_builtin` for the built-in one); `ran` is the evaluation of
`Sym.run`, a computation; `hok` is a computation on the shape; `hknown`, `hbud` and `hc` are
the receiver's, of the input space and units it is given. -/
theorem run_path {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} {ks : List UInt32}
    (hsys : SysOkOn ks prog.cfg sv 1 svmCrypto sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget fuel : Nat} {hints rest : List Bool}
    {final : St}
    {conds : List Cond}
    (ran : run (runCtx image prog sh known svs ks) none (fun _ => false) budget fuel (runSt prog sh gs)
      hints [] = .ok (.exit final, rest, conds))
    {space : ByteArray} (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v)
    {vars : List UInt64} (hsv : SvRel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) sv)
    (hbud : (budget : Int) ≤ cu.toInt)
    (hc : ∀ x ∈ conds, x.holds (spaceEnv prog space vars)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      out.regs[0]! = (final.regs[0]!).eval (spaceEnv prog space vars) ∧
      out.cu.toInt = cu.toInt - final.used := by
  obtain ⟨out, k, hk, rel⟩ := run_path_rel slots hsys ran cu hok hknown hsv hbud hc
  exact ⟨out, k, hk, rel.regs 0 (by omega), rel.cu⟩

/-- The path a run's exit asks the circuit to prove: the run's conditions (those no other implies,
`pruneConds`) and its register 0.
A run that returns an error code leaves nothing else the runtime keeps: `Svm.bpfExecute`
returns the transaction context it was given and `.fail (programError code)`. -/
def exitSpec (ver : Version) (final : St) (conds : List Cond) : PathSpec :=
  { ver, conds := pruneConds conds, outs := [final.regs[0]!] }

/-- **A satisfied exit circuit is a run of the reference machine.** For a run of the executor to
the outermost exit (`ran`), the circuit of its conditions and register 0 (`hc`), and any public
words and witness satisfying it (`hsat`) whose first public words are the path's atoms on the
space (`hin`): the reference machine halts successfully from `spaceVm` with register 0 the
circuit's first output (a constant output is its constant and has no public word) and the
path's units spent.

Who discharges the hypotheses: `slots`, `hsys`, `ran`, `hok` as in `run_path`; `hc` is the
lowering, a computation; `hsat` is what the proof system's verifier establishes; `hknown`,
`hbud` and `hin` are the receiver's, of its input space, units and the public words; `hreq`, the
hash coprocessor's and curve sidecar's proofs over the published requests (`ReqsHold`). -/
theorem run_lowerPath {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} {ks : List UInt32}
    (hsys : SysOkOn ks prog.cfg sv 1 svmCrypto sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget fuel : Nat} {hints rest : List Bool}
    {final : St}
    {conds : List Cond}
    (ran : run (runCtx image prog sh known svs ks) none (fun _ => false) budget fuel (runSt prog sh gs)
      hints [] = .ok (.exit final, rest, conds))
    {c : SlabCircuit} (hc : pathCircuit? (exitSpec prog.version final conds) = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    {space : ByteArray} (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v)
    {vars : List UInt64} (hsv : SvRel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) sv)
    (hbud : (budget : Int) ≤ cu.toInt)
    (hin : AtomsHold pubIo (spaceEnv prog space vars) (exitSpec prog.version final conds).atoms)
    (hreq : ReqsHold svmCrypto pubIo (exitSpec prog.version final conds)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      out.regs[0]!.toBitVec = ((exitSpec prog.version final conds).outputs pubIo).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used := by
  obtain ⟨hconds, houts⟩ := pathCircuit_sound hc hsat (spaceEnv prog space vars) rfl hin hreq
  obtain ⟨out, k, hrun, hr0, hcu⟩ := run_path slots hsys ran cu hok hknown hsv hbud (pruneConds_holds hconds)
  refine ⟨out, k, hrun, ?_, hcu⟩
  have := houts 0 (by simp [exitSpec])
  rw [this, hr0]
  rfl

/-- **A satisfied lane of the exit circuit is a run.** For the lane form of the exit circuit
(`hL`, `laneForm`, a computation) and a lane witness satisfying it (`hs`, the proof system's
verifier) whose port forms evaluate to `pub` and `1` (`hp`): `run_lowerPath`'s conclusion on
`pub`. -/
theorem run_lane {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} {ks : List UInt32}
    (hsys : SysOkOn ks prog.cfg sv 1 svmCrypto sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget fuel : Nat} {hints rest : List Bool}
    {final : St}
    {conds : List Cond}
    (ran : run (runCtx image prog sh known svs ks) none (fun _ => false) budget fuel (runSt prog sh gs)
      hints [] = .ok (.exit final, rest, conds))
    {c : SlabCircuit} (hc : pathCircuit? (exitSpec prog.version final conds) = some c)
    {c3 : Dsig.Compiler.SlabCall.Circuit} {forms : List Dsig.Compiler.SlabLinElim.PortForm}
    {kept : Array Nat} (hL : laneForm c = some (c3, forms, kept))
    {w f : Nat → BitVec 64} (hs : c3.Sat [] w) {pub : List (BitVec 64)}
    (hp : forms.map (·.eval w f) = pub ++ [1#64])
    {space : ByteArray} (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v)
    {vars : List UInt64} (hsv : SvRel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) sv)
    (hbud : (budget : Int) ≤ cu.toInt)
    (hin : AtomsHold pub (spaceEnv prog space vars) (exitSpec prog.version final conds).atoms)
    (hreq : ReqsHold svmCrypto pub (exitSpec prog.version final conds)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      out.regs[0]!.toBitVec = ((exitSpec prog.version final conds).outputs pub).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used := by
  obtain ⟨w', hw'⟩ := laneForm_sound hL hs hp
  exact run_lowerPath slots hsys ran hc hw' cu hok hknown hsv hbud hin hreq


/-! ## Runs that succeed: their writes -/

theorem extByteAt_none : ∀ (log : List (Nat × Nat × MemWidth × E)) (i j : Nat),
    (∀ p ∈ log.map (fun e => (e.1, e.2.1, e.2.2.1)),
      ¬ (p.1 = i ∧ p.2.1 ≤ j ∧ j < p.2.1 + p.2.2.bytes.toNat)) →
    extByteAt log i j = none
  | [], _, _, _ => rfl
  | (i', o, w, v) :: l, i, j, h => by
    simp only [extByteAt]
    rw [if_neg (h (i', o, w) List.mem_cons_self)]
    exact extByteAt_none l i j fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- A first-region byte no store covers is the entry's: the known byte or the input byte. -/
theorem input_cell_unwritten (cx : Ctx) (final : St) (j : Nat)
    (hj : ∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) :
    final.cell cx .input j = inputByte cx j := by
  have hn : Log.byteAt final.input j = none :=
    byteAt_none _ j fun p hp => hj p ((mem_uniqInto p [] _).mpr (Or.inr hp))
  simp only [St.cell, hn]
  unfold inputByte
  cases lookup cx.known j <;> rfl


/-- The region, offset and width of each store into a further input region, without repeats. -/
def extWrites (final : St) : List (Nat × Nat × MemWidth) :=
  uniqInto [] (final.ext.map fun e => (e.1, e.2.1, e.2.2.1))

/-- A further region's final contents at a store's place, reassembled as a load reassembles
them. -/
def extPiece (cx : Ctx) (final : St) (p : Nat × Nat × MemWidth) : E :=
  let c := fun i => final.cell cx (.ext p.1) (p.2.1 + i)
  mkCat p.2.2 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)

theorem extPiece_byte (ρ : Env) (cx : Ctx) (final : St) (p : Nat × Nat × MemWidth) (i : Nat)
    (hi : i < p.2.2.bytes.toNat) :
    ((extPiece cx final p).eval ρ).toBitVec.extractLsb' (8 * i) 8 =
      ((final.cell cx (.ext p.1) (p.2.1 + i)).eval ρ).toUInt8.toBitVec := by
  have hw : p.2.2.bytes.toNat ≤ 8 := by cases p.2.2 <;> decide
  unfold extPiece
  rw [mkCat_eval, E.eval, window_byte _ _ _ _ _ _ _ _ _ i hi,
    getD8 (fun m => ((final.cell cx (.ext p.1) (p.2.1 + m)).eval ρ).toUInt8) 0 i (by omega)]

/-- The path a successful run asks the circuit to prove: its conditions (`pruneConds`), register 0, one word
per store into the first input region (`writes`, `pieceE`), then one per store into a further
region (`extWrites`, `extPiece`). -/
def writeSpec (cx : Ctx) (final : St) (conds : List Cond) : PathSpec :=
  { ver := cx.ver, conds := pruneConds conds,
    outs := final.regs[0]! ::
      ((writes final).map (pieceE cx final) ++ (extWrites final).map (extPiece cx final)) }

/-- **A satisfied write circuit is a run of the reference machine, with its writes.** For a
run of the executor to the outermost exit (`ran`), the circuit of its conditions, register 0
and written regions (`hc`), and public words and a witness satisfying it (`hsat`) whose first
public words are the path's atoms on the space (`hin`): trjitt's machine halts successfully
from `spaceVm` with register 0 the first output, the path's units spent, byte `i` of the
`m`-th store into the first region (`writes`) byte `i` of output `m + 1`, and byte `i` of the
`m`-th store into a further region (`extWrites`) byte `i` of output `|writes| + m + 1`; every byte of the
first region no store covers, and every byte of a further region no store into that region
covers, is the input space's byte at its offset, as the runtime entered the run.

Who discharges the hypotheses: as in `run_lowerPath`. -/
theorem run_lowerWrites {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} {ks : List UInt32}
    (hsys : SysOkOn ks prog.cfg sv 1 svmCrypto sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget fuel : Nat} {hints rest : List Bool}
    {final : St} {conds : List Cond}
    (ran : run (runCtx image prog sh known svs ks) none (fun _ => false) budget fuel (runSt prog sh gs)
      hints [] = .ok (.exit final, rest, conds))
    {c : SlabCircuit} (hc : pathCircuit? (writeSpec (runCtx image prog sh known svs ks) final conds) = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    {space : ByteArray} (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v)
    {vars : List UInt64} (hsv : SvRel (runCtx image prog sh known svs ks) (spaceEnv prog space vars) sv)
    (hbud : (budget : Int) ≤ cu.toInt)
    (hin : AtomsHold pubIo (spaceEnv prog space vars)
      (writeSpec (runCtx image prog sh known svs ks) final conds).atoms)
    (hreq : ReqsHold svmCrypto pubIo (writeSpec (runCtx image prog sh known svs ks) final conds)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      out.regs[0]!.toBitVec =
        ((writeSpec (runCtx image prog sh known svs ks) final conds).outputs pubIo).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used ∧
      (∀ m (hm : m < (writes final).length) i, i < (writes final)[m].2.bytes.toNat →
        (writes final)[m].1 + i < sh.first.size →
        (out.mem.input.data.get! ((writes final)[m].1 + i)).toBitVec =
          (((writeSpec (runCtx image prog sh known svs ks) final conds).outputs pubIo).getD (m + 1)
            0#64).extractLsb' (8 * i) 8) ∧
      (∀ m (hm : m < (extWrites final).length) i, i < (extWrites final)[m].2.2.bytes.toNat →
        (hr : (extWrites final)[m].1 < sh.rest.size) →
        (extWrites final)[m].2.1 + i < sh.rest[(extWrites final)[m].1].size →
        ((out.mem.extRegions[(extWrites final)[m].1]!).data.get!
            ((extWrites final)[m].2.1 + i)).toBitVec =
          (((writeSpec (runCtx image prog sh known svs ks) final conds).outputs pubIo).getD
            ((writes final).length + m + 1) 0#64).extractLsb' (8 * i) 8) ∧
      (∀ j, j < sh.first.size → (∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) →
        out.mem.input.data.get! j = space.get! j) ∧
      (∀ r (hr : r < sh.rest.size) j, j < sh.rest[r].size →
        (∀ p ∈ extWrites final, ¬ (p.1 = r ∧ p.2.1 ≤ j ∧ j < p.2.1 + p.2.2.bytes.toNat)) →
        (out.mem.extRegions[r]!).data.get! j = space.get! (sh.rest[r].off + j)) := by
  obtain ⟨hconds, houts⟩ := pathCircuit_sound hc hsat (spaceEnv prog space vars) rfl hin hreq
  obtain ⟨out, k, hrun, rel⟩ := run_path_rel slots hsys ran cu hok hknown hsv hbud (pruneConds_holds hconds)
  refine ⟨out, k, hrun, ?_, rel.cu, ?_, ?_, ?_, ?_⟩
  · rw [houts 0 (by simp [writeSpec]), rel.regs 0 (by omega)]
    rfl
  · intro m hm i hi hsz
    have hout : (writeSpec (runCtx image prog sh known svs ks) final conds).outs.getD (m + 1) (.k 0) =
        pieceE (runCtx image prog sh known svs ks) final (writes final)[m] := by
      simp [writeSpec, List.getD_eq_getElem?_getD, List.getElem?_append_left, hm]
    rw [houts (m + 1) (by simp [writeSpec]; omega), hout, pieceE_byte _ _ _ _ i hi,
      rel.input.bytes _ hsz]
  · intro m hm i hi hr hsz
    have hout : (writeSpec (runCtx image prog sh known svs ks) final conds).outs.getD
        ((writes final).length + m + 1) (.k 0) =
        extPiece (runCtx image prog sh known svs ks) final (extWrites final)[m] := by
      simp [writeSpec, List.getD_eq_getElem?_getD, hm]
    have hr' : (extWrites final)[m].1 < (runCtx image prog sh known svs ks).ext.size := by
      simpa [runCtx] using hr
    have hx := rel.ext _ hr'
    have hxs : ((runCtx image prog sh known svs ks).ext[(extWrites final)[m].1]!).size =
        sh.rest[(extWrites final)[m].1].size := by
      rw [getElem!_pos (runCtx image prog sh known svs ks).ext _ hr']
      simp [runCtx]
    rw [houts _ (by simp [writeSpec]; omega), hout, extPiece_byte _ _ _ _ i hi,
      hx.bytes _ (by rw [hxs]; exact hsz)]
  · intro j hj hcov
    obtain ⟨-, -, -, -⟩ := ok_parts hok
    rw [rel.input.bytes j hj, input_cell_unwritten _ _ j hcov]
    exact inputByte_eval hknown _ rfl (spaceEnv prog space vars) rfl j
  · intro r hr j hj hcov
    obtain ⟨-, hoff, -, -, hfit⟩ := ok_parts hok
    have hr' : r < (runCtx image prog sh known svs ks).ext.size := by simpa [runCtx] using hr
    have hx := rel.ext r hr'
    have hxs : ((runCtx image prog sh known svs ks).ext[r]!).size = sh.rest[r].size := by
      rw [getElem!_pos (runCtx image prog sh known svs ks).ext r hr']
      simp [runCtx]
    have hb : (runCtx image prog sh known svs ks).extBase r = sh.rest[r].off := by
      have hlt : sh.rest[r].off < 2 ^ 64 := by
        have := hfit _ (rest_mem hr); have := (ok_parts hok).2.2.2.1; omega
      unfold Ctx.extBase
      simp only [runCtx, Array.getElem?_map, Array.getElem?_eq_getElem hr, Option.map_some,
        Option.getD_some, hoff]
      rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero, UInt64.add_comm inputBase,
        UInt64.add_sub_cancel]
      simp [Nat.toUInt64, Nat.mod_eq_of_lt hlt]
    have hn : extByteAt final.ext r j = none :=
      extByteAt_none _ r j fun p hp => hcov p ((mem_uniqInto p [] _).mpr (Or.inr hp))
    rw [hx.bytes j (by rw [hxs]; exact hj)]
    simp only [St.cell, hn, Option.getD_none, hb]
    exact inputByte_eval hknown _ rfl (spaceEnv prog space vars) rfl _

end SolanaLift.Path
