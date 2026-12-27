-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Record
import SolanaLift.Cpi.Callee
import Trjitt.SbpfEncode
import Trjitt.ElfWrite

/-! Reconstruct the same two transactions as sbpf_cfg_cost/trjitt_runs.rs,
plus a heterogeneous multi-value sBPF v3 batch exercising dynamic `.endian`,
dynamic 64/32-bit shifts, 64-bit `.div`/`.mod`, and certified 128-bit `__multi3`
under ONE shared K1 key. No program or parameter data is recovered from the
compiled witness. -/
namespace SolanaLift.TrjittBatch.Fixtures
open Svm
set_option autoImplicit false

def env : ExecEnv :=
  { features := {active := fun g => g != .direct_account_pointers_in_program_input}
    sysvars := {}, epochStakes := .unavailable, slot := 1, heapSize := 32768 }

private def addr (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def holder : Account := ⟨1000000000,.empty,.systemProgram,false⟩
private def token (owner : UInt8) (amount : Nat) : Account :=
  let data := (addr 0x11).bytes ++ (addr owner).bytes ++ Bytes.u64le amount ++ Bytes.zeros 93
  ⟨2039280,data.set! 108 1,.tokenProgram,false⟩

private def mint : Account :=
  ⟨1461600,Bytes.le 4 1 ++ (addr 0x22).bytes ++ Bytes.u64le 1000000 ++
    ByteArray.mk #[6,1] ++ Bytes.zeros 36,.tokenProgram,false⟩

private def counter (amount : Nat) : Account :=
  ⟨5000000,(addr 0x22).bytes ++ Bytes.u64le amount,addr 0xc0,false⟩

def input (spl : Bool) : Except String (TxnCtx × InstrInfo) := do
  let keys := if spl then #[addr 0x55,addr 0x11,addr 0x66,addr 0x22,.tokenProgram]
    else #[addr 0xc1,addr 0x22,addr 0xc0]
  let accounts := if spl then #[token 0x22 1000000,mint,token 0x77 5,holder]
    else #[counter 3,holder]
  let data := if spl then ByteArray.mk #[12] ++ Bytes.u64le 250000 ++ ByteArray.mk #[6]
    else ByteArray.mk #[7]
  let n := accounts.size
  let ix : InstrInfo := ⟨n,(Array.range n).map (fun j => ⟨j,j,decide (j+1 < n),j+1 == n⟩),data⟩
  let tx : TxnCtx := {keys,accounts}
  let .ok t := (tx.beginTopLevel ix 0).push ix | throw "rejected instruction push"
  return (t,ix)

def run (elf record : ByteArray) (spl : Bool) : Except String Admitted := do
  let (tx,ix) ← input spl
  let d ← Path.RunDump.Run.parse record
  let invoke := executeInstrN 4 env
  let cert ← admit invoke env tx ix 200000 elf d
  let x := cert.row
  let out := x.job.execute
  let final := x.job.returned (x.cuts (Cfg.Receiver.visits x.key x.data).length)
  let expected := if spl then (tx.setAccount 0 (token 0x22 750000)).setAccount 2 (token 0x77 250005)
    else tx.setAccount 0 (counter 10)
  unless out.result = .ok () ∧ out.txn = expected ∧ out.txn = final.txn ∧
      final.result = out.result ∧ final.cu = out.cu ∧ out.cu + d.steps = 200000 do
    throw "wrong transaction write-back"
  unless x.data.initialR2 != 0 && x.data.initialR2 == x.job.start.getReg 2 do
    throw "wrong data pointer"
  let badIx := {ix with data := ix.data.set! 0 0}
  if let .ok _ := admit invoke env tx badIx 200000 elf d then throw "accepted changed transaction"
  return cert

def calls (elf : ByteArray) (close : Bool) : Except String Admitted := do
  let (base,ix) : TxnCtx × InstrInfo := if close then
      ({keys := #[addr 0x55,addr 0x66,addr 0x22,.tokenProgram]
        accounts := #[token 0x22 0,token 0x77 5,holder]},
        ⟨3,#[⟨0,0,true,false⟩,⟨1,1,true,false⟩,⟨2,2,false,true⟩],⟨#[9]⟩⟩)
    else
      ({keys := #[addr 0xc1,addr 0x22,addr 0x33,.systemProgram,addr 0xc0]
        accounts := #[counter 3,holder,holder,⟨1,.empty,.nativeLoader,true⟩,⟨1,elf,.bpfLoader,true⟩]},
        ⟨4,#[⟨0,0,false,false⟩,⟨1,1,true,true⟩,⟨2,2,true,false⟩,⟨3,3,false,false⟩],⟨#[3,7]⟩⟩)
  let .ok tx := (base.beginTopLevel ix 0).push ix | throw "rejected handler case"
  let cert ← fromRuntime (executeInstrN 4 env) env tx ix 200000 elf
  let w := cert.row.data
  let out := cert.row.job.execute
  unless out.result = .ok () ∧ w.exitCode = 0 do throw s!"program returned {w.exitCode}"
  let receiver := fun (i : Nat) => (out.txn.accounts[i]?).map (·.lamports)
  if close then
    unless w.calls.map (·.key) == #[0x3770fb22] && w.used == 128 && receiver 0 == some 0 && receiver 1 == some 4078560 &&
        out.txn.resizeDelta + 165 == tx.resizeDelta do throw s!"close effects {w.calls.map (·.key)} {receiver 0} {receiver 1} {out.txn.resizeDelta}"
  else
    unless (Cfg.invocations w.calls.toList).length == 1 && receiver 1 == some 999999993 &&
        receiver 2 == some 1000000007 do throw "tip effects"
  if (Cfg.Receiver.receive cert.row.job cert.row.key {w with calls := #[]}).isSome then
    throw "accepted missing calls"
  return cert

private def encodeInsns (ver : Trjitt.Sbpf.Version) (insns : Array Trjitt.Sbpf.Insn) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  let mut pc := 0
  for insn in insns do
    let (w0, w1?) := Trjitt.Sbpf.encodeInsnRaw ver pc insn
    buf := Trjitt.Sbpf.pushRawWord buf w0
    pc := pc + 1
    if let some w1 := w1? then
      buf := Trjitt.Sbpf.pushRawWord buf w1
      pc := pc + 1
  return buf

/-- Standalone sBPF v3 program exercising `.endian` (be64/be32/be16/le32/le16),
dynamic 64-bit & 32-bit shifts (`lsh`/`rsh`/`arsh`), dynamic 64-bit `.div`/`.mod`
(register and immediate), and a certified 128-bit `__multi3` callee. -/
def dynamicElf : ByteArray :=
  let multi3Pc : Nat := 61
  let caller : Array Trjitt.Sbpf.Insn := #[
    .alu64Reg .mov 6 1,
    -- 1) Dynamic endianness
    .ldx .b8 2 6 96,
    .alu64Reg .mov 3 2,
    .endian .be64 3,
    .alu64Reg .mov 4 2,
    .endian .be32 4,
    .alu64Reg .xor 3 4,
    .alu64Reg .mov 4 2,
    .endian .be16 4,
    .alu64Reg .xor 3 4,
    .alu64Reg .mov 4 2,
    .endian .le32 4,
    .alu64Reg .xor 3 4,
    .alu64Reg .mov 4 2,
    .endian .le16 4,
    .alu64Reg .xor 3 4,
    .stx .b8 6 3 152,
    -- 2) Dynamic 64-bit barrel shifts
    .ldx .b8 2 6 104,
    .ldx .b8 5 6 112,
    .alu64Reg .mov 3 2,
    .alu64Reg .lsh 3 5,
    .alu64Reg .mov 4 2,
    .alu64Reg .rsh 4 5,
    .alu64Reg .xor 3 4,
    .alu64Reg .mov 4 2,
    .alu64Reg .arsh 4 5,
    .alu64Reg .xor 3 4,
    .stx .b8 6 3 160,
    -- 3) Dynamic 32-bit barrel shifts
    .alu64Reg .mov 3 2,
    .alu32Reg .lsh 3 5,
    .alu64Reg .mov 4 2,
    .alu32Reg .rsh 4 5,
    .alu64Reg .xor 3 4,
    .alu64Reg .mov 4 2,
    .alu32Reg .arsh 4 5,
    .alu64Reg .xor 3 4,
    .stx .b8 6 3 168,
    -- 4) Dynamic 64-bit unsigned div/mod (register and immediate)
    .ldx .b8 2 6 120,
    .ldx .b8 4 6 136,
    .alu64Reg .mov 3 2,
    .alu64Reg .div 3 4,
    .stx .b8 6 3 176,
    .alu64Reg .mov 3 2,
    .alu64Reg .mod 3 4,
    .stx .b8 6 3 184,
    .alu64Reg .mov 3 2,
    .alu64Imm .div 3 13,
    .alu64Reg .mov 4 2,
    .alu64Imm .mod 4 13,
    .alu64Reg .xor 3 4,
    .stx .b8 6 3 192,
    -- 5) Certified 128-bit __multi3(r1 = r10 - 16, a_lo, a_hi, b_lo, b_hi)
    .alu64Reg .mov 1 10,
    .alu64Imm .add 1 (-16),
    .ldx .b8 2 6 120,
    .ldx .b8 3 6 128,
    .ldx .b8 4 6 136,
    .ldx .b8 5 6 144,
    .callImm multi3Pc,
    .ldx .b8 2 10 (-16),
    .ldx .b8 3 10 (-8),
    .stx .b8 6 2 200,
    .stx .b8 6 3 208,
    .alu64Imm .mov 0 0,
    .exit
  ]
  let multi3 := Trjitt.Decompile.Multi3.table.toArray.map Prod.snd
  -- Fixup callImm target to actual caller.size
  let insns := caller.map (fun i => match i with | .callImm _ => .callImm caller.size | x => x) ++ multi3
  Trjitt.Sbpf.writeElf .v3 (encodeInsns .v3 insns) ByteArray.empty 0

structure DynamicCase where
  xEnd : UInt64
  xVal : UInt64
  xSh : UInt64
  aLo : UInt64
  aHi : UInt64
  bLo : UInt64
  bHi : UInt64
  deriving Inhabited

def dynamicCases : Array DynamicCase := #[
  ⟨0x0123456789abcdef, 0x8000123487654321, 3,  0x0001234500006789, 0x1111222233334444, 0x0000000700000005, 0x0102030405060708⟩,
  ⟨0xfedcba9876543210, 0x7fffabcd9012ef01, 13, 0x0002468a00011111, 0xfedcba9876543210, 0x0000000b0000000d, 0x89abcdef01234567⟩,
  ⟨0xdeadbeefcafebabe, 0x91827364a5b6c7d8, 27, 0x0003141500009265, 0x5555aaaa3333cccc, 0x0000001300000017, 0xdeadbeefcafebabe⟩,
  ⟨0x13579bdf2468ace0, 0x0102030485060708, 53, 0x000499990001abcd, 0x9876543210fedcba, 0x0000001d0000001f, 0x0f1e2d3c4b5a6978⟩
]

private def putU64s (xs : Array UInt64) : ByteArray :=
  xs.foldl (fun b x => b ++ Bytes.u64le x.toNat) ByteArray.empty

private def expectedOutputs (c : DynamicCase) : Array UInt64 :=
  open Trjitt.Sbpf in
  let o0 := evalEndian .be64 c.xEnd ^^^ evalEndian .be32 c.xEnd ^^^
            evalEndian .be16 c.xEnd ^^^ evalEndian .le32 c.xEnd ^^^ evalEndian .le16 c.xEnd
  let o1 := (c.xVal <<< (c.xSh &&& 63)) ^^^ (c.xVal >>> (c.xSh &&& 63)) ^^^ arsh64 c.xVal c.xSh
  let x32 := c.xVal.toUInt32
  let s32 := (c.xSh.toUInt32 &&& 31)
  let o2 := (x32 <<< s32).toUInt64 ^^^ (x32 >>> s32).toUInt64 ^^^ arsh32 c.xVal c.xSh
  let o3 := c.aLo / c.bLo
  let o4 := c.aLo % c.bLo
  let o5 := (c.aLo / 13) ^^^ (c.aLo % 13)
  let prod := (c.aLo.toNat + 2^64 * c.aHi.toNat) * (c.bLo.toNat + 2^64 * c.bHi.toNat)
  let o6 := prod.toUInt64
  let o7 := (prod >>> 64).toUInt64
  #[o0, o1, o2, o3, o4, o5, o6, o7]

/-- Run all 4 distinct dynamic-operand transactions through the real SVM runtime,
verify exact write-back, verify ZERO frozen operands (all 4 share ONE identical
SBPCFGK1 byte-for-byte!), verify `cold = 0` and `summaries = 1`, and verify
that flipping any output byte is rejected by the decoded receiver. -/
def dynamicBatch : Except String (Array Admitted) := do
  let elf := dynamicElf
  let mut admitted : Array Admitted := #[]
  let mut firstKey : Option ByteArray := none
  for c in dynamicCases, idx in [:dynamicCases.size] do
    let inBytes := putU64s #[c.xEnd, c.xVal, c.xSh, c.aLo, c.aHi, c.bLo, c.bHi]
    let payload := inBytes ++ Bytes.zeros 64
    let acct : Account := ⟨5000000, payload, addr 0xd0, false⟩
    let ix : InstrInfo := ⟨1, #[⟨0, 0, true, false⟩], ByteArray.empty⟩
    let base : TxnCtx := { keys := #[addr 0xd1, addr 0xd0], accounts := #[acct] }
    let .ok tx := (base.beginTopLevel ix 0).push ix | throw s!"dynamic case {idx} push failed"
    let cert ← fromRuntime (executeInstrN 4 env) env tx ix 200000 elf
    let w := cert.row.data
    let out := cert.row.job.execute
    unless out.result = .ok () ∧ w.exitCode = 0 do
      throw s!"dynamic case {idx} failed with r0={w.exitCode}"
    let wantPayload := inBytes ++ putU64s (expectedOutputs c)
    let some actualAcct := out.txn.accounts[0]? | throw "missing output account"
    unless actualAcct.data == wantPayload do
      throw s!"dynamic case {idx} output mismatch"
    match firstKey with
    | none => firstKey := some cert.row.key.encode
    | some k0 =>
      unless cert.row.key.encode == k0 do
        throw s!"dynamic case {idx} produced a different K1 key (operand leaked into K1!)"
    -- Negative check: mutating a single output byte in the witness account post-image must fail.
    if let some a0 := w.accounts[1]? then
      let badAfter := a0.after.set! (a0.after.size - 1) (a0.after[a0.after.size - 1]! ^^^ 1)
      let badW := { w with accounts := w.accounts.set! 1 { a0 with after := badAfter } }
      if (Cfg.Receiver.receive cert.row.job cert.row.key badW).isSome then
        throw s!"dynamic case {idx} accepted mutated post-image"
    admitted := admitted.push cert
  -- Also check builder stats directly on case 0: cold == 0, summaries == 1, residual == false.
  let c0 := dynamicCases[0]!
  let inBytes := putU64s #[c0.xEnd, c0.xVal, c0.xSh, c0.aLo, c0.aHi, c0.bLo, c0.bHi]
  let acct : Account := ⟨5000000, inBytes ++ Bytes.zeros 64, addr 0xd0, false⟩
  let ix : InstrInfo := ⟨1, #[⟨0, 0, true, false⟩], ByteArray.empty⟩
  let base : TxnCtx := { keys := #[addr 0xd1, addr 0xd0], accounts := #[acct] }
  let .ok tx := (base.beginTopLevel ix 0).push ix | throw "stats push failed"
  let .ok loaded := Elf.load (Elf.configFor env.features false) elf | throw "stats load failed"
  let .ok sr := serializeParameters (.ofFeatures env.features) tx ix false | throw "stats ser failed"
  let j : Cfg.Receiver.Job := ⟨executeInstrN 4 env, env, tx, ix, 200000, loaded, sr⟩
  let start := j.start
  let out := j.execute
  let some resAcct := out.txn.accounts[0]? | throw "stats missing acct"
  let d0 : Path.RunDump.Run := {
    index := 0, depth := 1, parent := none, tx := 0, version := (elf.get! 48).toNat
    entryPc := start.pc, textOff := j.program.textOff, textHash := 0, textWords := j.program.text.size
    vasAdjust := j.program.vasAdjust, elf, regs := start.reg.toArray.extract 0 11
    cu := start.cu, heapSize := start.mem.heap.size, stackSize := start.mem.stack.size
    input := start.mem.input.map fun r => ⟨r.vaddrOffset, r.addressSpaceReserved, r.writable, r.hostBase, r.data⟩
    sys := #[], status := 0, steps := start.cu - out.cu, r0 := 0, cuLeft := out.cu
    final := start.mem.input.mapIdx fun i r =>
      (i, if i == 1 then resAcct.data else r.data) }
  let (_, _, b0) ← Emit.compileOpened Trjitt.Ir.FusedPipeline.optimizePackedFusedFull.run d0
  unless !b0.residual && b0.cold == 0 && b0.summaries == 1 do
    let (im, p) ← Path.RunDump.program d0
    let cells ← Emit.image d0
    let ws := #[(1 : UInt64),0,0,0,1,d0.entryPc.toUInt64,0,d0.cu.toUInt64] ++ d0.regs.extract 0 11 ++ #[Emit.ones,0]
    let packedErr := match (Emit.execute Trjitt.Ir.FusedPipeline.optimizePackedFusedFull.run d0 im p).run {ws, cells} with
      | .ok _ => "ok"
      | .error e => e
    throw s!"unexpected dynamic builder stats: residual={b0.residual} cold={b0.cold} summaries={b0.summaries} packedErr={packedErr}"
  return admitted

end SolanaLift.TrjittBatch.Fixtures

def main (args : List String) : IO Unit := do
  IO.ofExcept SolanaLift.TrjittBatch.Emit.mutantTests
  match args with
  | "--runtime" :: counterElf :: tokenElf :: dirs =>
    for (name, elfPath, spl) in [("counter", counterElf, false), ("checked", tokenElf, true)] do
      let (tx, ix) ← IO.ofExcept (SolanaLift.TrjittBatch.Fixtures.input spl)
      let elf ← IO.FS.readBinFile elfPath
      let c ← IO.ofExcept (SolanaLift.TrjittBatch.fromRuntime
        (Svm.executeInstrN 4 SolanaLift.TrjittBatch.Fixtures.env)
        SolanaLift.TrjittBatch.Fixtures.env tx ix 200000 elf)
      IO.println s!"admitted {name}: r2={c.row.data.initialR2} cu={c.row.data.used} mappings={c.row.data.accounts.size}"
      if let [dir] := dirs then IO.FS.writeBinFile s!"{dir}/{name}.wit" c.row.data.encode
    for (name, elfPath, close) in [("close", tokenElf, true), ("tip", counterElf, false)] do
      let c ← IO.ofExcept (SolanaLift.TrjittBatch.Fixtures.calls (← IO.FS.readBinFile elfPath) close)
      let w := c.row.data
      IO.println s!"admitted {name}: cu={w.used} calls={w.calls.size} ram={w.memory.size}"
      if let [dir] := dirs then IO.FS.writeBinFile s!"{dir}/{name}.wit" w.encode
    let certs ← IO.ofExcept SolanaLift.TrjittBatch.Fixtures.dynamicBatch
    if let some c0 := certs[0]? then
      IO.println s!"admitted dynamic multi-value batch: n={certs.size} shared_k1_bytes={c0.row.key.encode.size} cu={c0.row.data.used}"
    if let [dir] := dirs then
      for c in certs, i in [:certs.size] do
        IO.FS.writeBinFile s!"{dir}/dyn{i}.wit" c.row.data.encode
  | "--dynamic" :: dirs =>
    let certs ← IO.ofExcept SolanaLift.TrjittBatch.Fixtures.dynamicBatch
    if let some c0 := certs[0]? then
      IO.println s!"admitted dynamic multi-value batch: n={certs.size} shared_k1_bytes={c0.row.key.encode.size} cu={c0.row.data.used}"
    if let [dir] := dirs then
      for c in certs, i in [:certs.size] do
        IO.FS.writeBinFile s!"{dir}/dyn{i}.wit" c.row.data.encode
  | counterElf::counterRecord::tokenElf::tokenRecord::dirs =>
    for (elf,record,spl) in [(counterElf,counterRecord,false),(tokenElf,tokenRecord,true)] do
      let c ← IO.ofExcept (SolanaLift.TrjittBatch.Fixtures.run
        (← IO.FS.readBinFile elf) (← IO.FS.readBinFile record) spl)
      IO.println s!"admitted {record}: r2={c.row.data.initialR2} cu={c.row.data.used} mappings={c.row.data.accounts.size}"

    for (name,elf,close) in [("close",tokenElf,true),("tip",counterElf,false)] do
      let c ← IO.ofExcept (SolanaLift.TrjittBatch.Fixtures.calls (← IO.FS.readBinFile elf) close)
      let w := c.row.data
      IO.println s!"admitted {name}: cu={w.used} calls={w.calls.size} ram={w.memory.size}"
      if let [dir] := dirs then IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".wit") w.encode

    let certs ← IO.ofExcept SolanaLift.TrjittBatch.Fixtures.dynamicBatch
    if let some c0 := certs[0]? then
      IO.println s!"admitted dynamic multi-value batch: n={certs.size} shared_k1_bytes={c0.row.key.encode.size} cu={c0.row.data.used}"
    if let [dir] := dirs then
      for c in certs, i in [:certs.size] do
        IO.FS.writeBinFile s!"{dir}/dyn{i}.wit" c.row.data.encode
  | _ =>
    throw (IO.userError "usage: solana-trjitt-mapped-test [--dynamic [OUT_DIR] | COUNTER_ELF COUNTER_RUN TOKEN_ELF TOKEN_RUN [OUT_DIR]]")
