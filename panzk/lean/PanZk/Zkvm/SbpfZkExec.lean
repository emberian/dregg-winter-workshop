-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemBookLookFree
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.GigacircuitShardOps
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SbpfZkExec` — Single-Source Ragged `sBPF v0..v3` Execution `SemBook` + Sparse-RAM Boundary Weld

Single-source Lean 4 specification, ragged 8-region `SemBook` (`sbpf_zk_exec.sembook`), and lifted
basic-block settlement `WordCircuit` (`sbpf_lifted_token_settlement.wprog`) for proving stateful
Solana `sBPF v0..v3` smart-contract execution end-to-end:

1. **Complete Non-Syscall `sBPF v0..v3` ISA Coverage (matching `Trjitt.Sbpf` / `Trjitt.SbpfSem`):**
   - Inline fast-path in `R_1` (`sbpf_step`, `AdjacentLinkCo` `callNextW`): 64-bit & 32-bit
     `ADD`, `SUB` (with `v2` `swapSubImm`), `OR`, `AND`, `XOR`, `NEG` (disabled in `v2`), `MOV`
     (with `v2/v3` `explicitSignExt`), `v2` `HOR64`, `r10` frame-pointer protection (allowing only
     `v1/v2` 64-byte-aligned `ADD64_IMM r10, imm`), `JA`, `JCC64`, and `v3` `JCC32` branches.
   - Ragged `R_2` (`sbpf_shift_endian`): 6-stage / 5-stage barrel shifters (`LSH64/32`, `RSH64/32`,
     `ARSH64/32`) and `LE`/`BE` 16/32/64 byte-swaps.
   - Ragged `R_3` (`sbpf_call_lddw`): 2-slot `LDDW` (`0x18`, disabled in `v2`), internal
     `CALL_IMM` (`0x85, src = 1`) and `CALLX` (`0x8d` with `v0..v3` register encoding) pushing
     `(r6..r10, retPc)` onto a 64-frame arena call stack with version-accurate `r10` frame bumps,
     and nested `EXIT` (`0x95`) frame pops.
   - Ragged `R_4` (`sbpf_mul_div`): isolates the sole `64×64 → 128` `IntMulCo` (`mulLoHiW`) for
     `MUL64/32`, `v2` PQR `UHMUL64` / `SHMUL64`, `DIV64/32`, `MOD64/32`, `SDIV64/32`, and
     `SMOD64/32` (so non-multiply instructions pay `0` `IntMul` slots and `0` `Wiring` copies).
   - Ragged `R_5` (`sbpf_mem_ld_st`): 1/2/4/8-byte `LDX`, `STX`, and `ST_IMM` (both classic
     `v0/v1/v3` and `v2` moved memory classes), supporting zero-copy read-only `.rodata` loads as
     well as aligned, intra-word subword, and cross-8-byte-boundary mutable RAM loads & stores.
2. **Direct In-Circuit `GigacircuitSparseRam` RMW & `GF(2^320)` Boundary Weld (Zero Advice Gap):**
   - Every mutable RAM word access in `R_5` verifies `GigacircuitShardOps.opRowOk` (`prev1`/`next1`
     doubly-linked per-address RMW chain) directly against `opCell = pOps + 4 * opIdx` and advances
     `opIdx`.
   - `R_0` (`sbpf_shard_entry`) enforces `finalOpIdx == nOps`, invokes `R_6` (`sbpf_ram_dict_row`)
     to check `StrictlySortedSlots` + `dictRowOk` + `GF(2^320)` UFD rational accumulator
     `Acc_s * preP == postP` over Fiat–Shamir `(α, γ)`, emits the exact salted 48-byte
     `DRGLINK/BUS/v1` `"GIGARAM1"` commitment consumed by `gigacircuit_sparse_ram_merge.sembook`,
     and binds `(progDigest, sbfVer, initRegsDigest, preDict, postDict, exitCode, cuUsed, bus48)`
     into `settled_root`.
-/

namespace PanZk.Zkvm.SbpfZkExec

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.GigacircuitSparseRam

set_option autoImplicit false

/-! ## 1. Domain Constants & `settled_root` Injectivity -/

/-- Domain tag `"SBPFPROG"` authenticating sBPF ISA version, bytecode words, and entry PC. -/
def domSbpfProg : BitVec 64 := 0x5342504650524F47#64
/-- Domain tag `"SBPFREGS"` authenticating initial registers `r1..r10`. -/
def domSbpfRegs : BitVec 64 := 0x5342504652454753#64
/-- Domain tag `"SBPFSTLD"` authenticating the shard's public IO and `"GIGARAM1"` bus commitment. -/
def domSbpfSettled : BitVec 64 := 0x5342504653544C44#64
/-- Canonical `DRGLINK/BUS/v1` domain prefix `"DRGLINK/"`. -/
def domDrgLinkA : BitVec 64 := 0x2F4B4E494C475244#64
/-- Canonical `DRGLINK/BUS/v1` domain suffix `"BUS/v1\0\0"`. -/
def domDrgLinkB : BitVec 64 := 0x000031762F535542#64
/-- `"GIGARAM1"` bus schema shared with `gigacircuit_sparse_ram_merge.sembook`. -/
def schemaGigaRamBus : BitVec 64 := 0x314D415241474947#64
/-- `"GIGASUM1"` summary domain shared with `gigacircuit_sparse_ram_merge.sembook`. -/
def domGigaSummary : BitVec 64 := 0x314D555341474947#64

/-- 256-bit (`4 × 64`-bit) digest tuple. -/
abbrev SbpfHash256 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
/-- 384-bit (`6 × 64`-bit) `DRGLINK/BUS/v1` commitment tuple. -/
abbrev SbpfHash384 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
/-- 64-byte (`8 × 64`-bit) block input to 12-round `TurboSHAKE12`. -/
abbrev SbpfBlock64 :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
/-- Idealized 64-byte → 32-byte sponge compression oracle. -/
abbrev SbpfSponge64 := SbpfBlock64 → SbpfHash256

def sbpfHashPair (H : SbpfSponge64) (a b : SbpfHash256) : SbpfHash256 :=
  H (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

def SbpfCollisionFree (H : SbpfSponge64) : Prop :=
  ∀ x y : SbpfBlock64, H x = H y → x = y

private theorem sbpfHashPair_inj {H : SbpfSponge64} (hH : SbpfCollisionFree H)
    {a₁ b₁ a₂ b₂ : SbpfHash256} (h : sbpfHashPair H a₁ b₁ = sbpfHashPair H a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hblk := hH _ _ h
  rcases a₁ with ⟨a10, a11, a12, a13⟩
  rcases b₁ with ⟨b10, b11, b12, b13⟩
  rcases a₂ with ⟨a20, a21, a22, a23⟩
  rcases b₂ with ⟨b20, b21, b22, b23⟩
  injection hblk with e0 r1
  injection r1 with e1 r2
  injection r2 with e2 r3
  injection r3 with e3 r4
  injection r4 with e4 r5
  injection r5 with e5 r6
  injection r6 with e6 e7
  subst e0 e1 e2 e3 e4 e5 e6 e7
  exact ⟨rfl, rfl⟩

/-- Pure specification of `sbpf_zk_exec`'s 256-bit `settled_root`, binding `(progDig, initRegsDig,
preDictDig, postDictDig, sbfVer, exitCode, cuUsed, bus48)` injectively under `H`. -/
def sbpfSettledRoot (H : SbpfSponge64)
    (progDig initRegsDig preDictDig postDictDig : SbpfHash256)
    (sbfVer exitCode cuUsed : BitVec 64)
    (bus48 : SbpfHash384) : SbpfHash256 :=
  let progRegsH := sbpfHashPair H progDig initRegsDig
  let ramH := sbpfHashPair H preDictDig postDictDig
  let metaBusLo := H (domSbpfSettled, sbfVer, exitCode, cuUsed,
                      bus48.1, bus48.2.1, bus48.2.2.1, bus48.2.2.2.1)
  let metaBusHi := H (domSbpfSettled ^^^ 1#64, bus48.2.2.2.2.1, bus48.2.2.2.2.2, 0#64,
                      metaBusLo.1, metaBusLo.2.1, metaBusLo.2.2.1, metaBusLo.2.2.2)
  sbpfHashPair H (sbpfHashPair H progRegsH ramH) metaBusHi

/-- Collision-resistance injectivity of `sbpfSettledRoot` over all 8 committed public-IO fields. -/
theorem sbpfSettledRoot_inj {H : SbpfSponge64} (hH : SbpfCollisionFree H)
    {p₁ p₂ r₁ r₂ pr₁ pr₂ po₁ po₂ : SbpfHash256}
    {v₁ v₂ e₁ e₂ c₁ c₂ : BitVec 64}
    {b₁ b₂ : SbpfHash384}
    (heq : sbpfSettledRoot H p₁ r₁ pr₁ po₁ v₁ e₁ c₁ b₁ =
           sbpfSettledRoot H p₂ r₂ pr₂ po₂ v₂ e₂ c₂ b₂) :
    p₁ = p₂ ∧ r₁ = r₂ ∧ pr₁ = pr₂ ∧ po₁ = po₂ ∧
    v₁ = v₂ ∧ e₁ = e₂ ∧ c₁ = c₂ ∧ b₁ = b₂ := by
  unfold sbpfSettledRoot at heq
  obtain ⟨hleft, hhi⟩ := sbpfHashPair_inj hH heq
  obtain ⟨hpr, hram⟩ := sbpfHashPair_inj hH hleft
  obtain ⟨hp, hr⟩ := sbpfHashPair_inj hH hpr
  obtain ⟨hpre, hpost⟩ := sbpfHashPair_inj hH hram
  have hblkHi := hH _ _ hhi
  injection hblkHi with _ r1
  injection r1 with hb4 r2
  injection r2 with hb5 r3
  injection r3 with _ r4
  injection r4 with m0 r5
  injection r5 with m1 r6
  injection r6 with m2 m3
  have hloEq : H (domSbpfSettled, v₁, e₁, c₁, b₁.1, b₁.2.1, b₁.2.2.1, b₁.2.2.2.1) =
               H (domSbpfSettled, v₂, e₂, c₂, b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1) := by
    exact Prod.ext m0 (Prod.ext m1 (Prod.ext m2 m3))
  have hblkLo := hH _ _ hloEq
  injection hblkLo with _ s1
  injection s1 with hv s2
  injection s2 with he s3
  injection s3 with hc s4
  injection s4 with hb0 s5
  injection s5 with hb1 s6
  injection s6 with hb2 hb3
  have hbEq : b₁ = b₂ :=
    Prod.ext hb0 (Prod.ext hb1 (Prod.ext hb2 (Prod.ext hb3 (Prod.ext hb4 hb5))))
  exact ⟨hp, hr, hpre, hpost, hv, he, hc, hbEq⟩

/-! ## 2. `SemDsl` Hardware Primitives for `sBPF v0..v3` -/

/-- Arithmetic right shift by constant `s` bits in `SemM`. -/
def sarW (a : W .u64) (s : UInt8) : SemM (W .u64) :=
  emitW .u64 (.shift a.id (.sar s))

/-- Full 128-bit unsigned `64×64 → 128` multiplication `(lo64, hi64)` (`IntMulCo`). -/
def mulLoHiW (a b : W .u64) : SemM (W .u64 × W .u64) := fun _ => do
  let lo ← CertSP.emitOp (.mul a.id b.id) rfl
  return (⟨lo⟩, ⟨lo + 1⟩)

/-- Zero-extend low 32 bits to 64 bits (`1` `WordAndRow`). -/
def zext32W (w : W .u64) : SemM (W .u64) := do
  let m32 ← constW 0xFFFF_FFFF#64
  (w &&w m32)

/-- Sign-extend low 32 bits to 64 bits (`0` `WordAndRow`s, pure linear shifts). -/
def sext32W (w : W .u64) : SemM (W .u64) := do
  let hi ← shlW w 32
  sarW hi 32

/-- Sign-extend low 16 bits to 64 bits (`0` `WordAndRow`s, pure linear shifts). -/
def sext16W (w : W .u64) : SemM (W .u64) := do
  let hi ← shlW w 48
  sarW hi 48

/-- 6-stage dynamic 64-bit left barrel shifter (`x <<< (sh &&& 63)`). -/
def sllVar64W (x sh : W .u64) : SemM (W .u64) := do
  let b0 ← bit0W sh;              let t0 ← shlW x 1;   let s0 ← muxW b0 t0 x
  let q1 ← shrW sh 1; let b1 ← bit0W q1; let t1 ← shlW s0 2;  let s1 ← muxW b1 t1 s0
  let q2 ← shrW sh 2; let b2 ← bit0W q2; let t2 ← shlW s1 4;  let s2 ← muxW b2 t2 s1
  let q3 ← shrW sh 3; let b3 ← bit0W q3; let t3 ← shlW s2 8;  let s3 ← muxW b3 t3 s2
  let q4 ← shrW sh 4; let b4 ← bit0W q4; let t4 ← shlW s3 16; let s4 ← muxW b4 t4 s3
  let q5 ← shrW sh 5; let b5 ← bit0W q5; let t5 ← shlW s4 32; muxW b5 t5 s4

/-- 6-stage dynamic 64-bit logical right barrel shifter (`x >>> (sh &&& 63)`). -/
def srlVar64W (x sh : W .u64) : SemM (W .u64) := do
  let b0 ← bit0W sh;              let t0 ← shrW x 1;   let s0 ← muxW b0 t0 x
  let q1 ← shrW sh 1; let b1 ← bit0W q1; let t1 ← shrW s0 2;  let s1 ← muxW b1 t1 s0
  let q2 ← shrW sh 2; let b2 ← bit0W q2; let t2 ← shrW s1 4;  let s2 ← muxW b2 t2 s1
  let q3 ← shrW sh 3; let b3 ← bit0W q3; let t3 ← shrW s2 8;  let s3 ← muxW b3 t3 s2
  let q4 ← shrW sh 4; let b4 ← bit0W q4; let t4 ← shrW s3 16; let s4 ← muxW b4 t4 s3
  let q5 ← shrW sh 5; let b5 ← bit0W q5; let t5 ← shrW s4 32; muxW b5 t5 s4

/-- 6-stage dynamic 64-bit arithmetic right barrel shifter (`x.sshiftRight (sh &&& 63)`). -/
def sraVar64W (x sh : W .u64) : SemM (W .u64) := do
  let b0 ← bit0W sh;              let t0 ← sarW x 1;   let s0 ← muxW b0 t0 x
  let q1 ← shrW sh 1; let b1 ← bit0W q1; let t1 ← sarW s0 2;  let s1 ← muxW b1 t1 s0
  let q2 ← shrW sh 2; let b2 ← bit0W q2; let t2 ← sarW s1 4;  let s2 ← muxW b2 t2 s1
  let q3 ← shrW sh 3; let b3 ← bit0W q3; let t3 ← sarW s2 8;  let s3 ← muxW b3 t3 s2
  let q4 ← shrW sh 4; let b4 ← bit0W q4; let t4 ← sarW s3 16; let s4 ← muxW b4 t4 s3
  let q5 ← shrW sh 5; let b5 ← bit0W q5; let t5 ← sarW s4 32; muxW b5 t5 s4

/-- Zero-copy 64-bit word read from `baseCell` (`2` packed 64-bit words per cons cell). -/
def readArenaWord64W (baseCell wordIdx : W .u64) : SemM (W .u64) := do
  let halfIdx ← shrW wordIdx 1
  let cellPtr ← (baseCell +w halfIdx)
  let (w0, w1) ← consReadW cellPtr.toConsPtr
  let isOdd ← bit0W wordIdx
  muxW isOdd w1 w0

/-- Select 1 of 11 `sBPF` registers `r0..r10` by 4-bit index `idx` (entries `11..15` padded with `0`). -/
def muxReg11W (z : W .u64) (regs11 : List (W .u64)) (idx : W .u64) : SemM (W .u64) := do
  let all16 : List (W .u64) := (List.range 16).map fun i => regs11.getD i z
  let b0 ← bit0W idx
  let l1 ← (List.range 8).mapM fun i => muxW b0 (all16.getD (2 * i + 1) z) (all16.getD (2 * i) z)
  let s1 ← shrW idx 1; let b1 ← bit0W s1
  let l2 ← (List.range 4).mapM fun i => muxW b1 (l1.getD (2 * i + 1) z) (l1.getD (2 * i) z)
  let s2 ← shrW idx 2; let b2 ← bit0W s2
  let l3 ← (List.range 2).mapM fun i => muxW b2 (l2.getD (2 * i + 1) z) (l2.getD (2 * i) z)
  let s3 ← shrW idx 3; let b3 ← bit0W s3
  muxW b3 (l3.getD 1 z) (l3.getD 0 z)

/-- Byte-swap low 16 bits (`BE16`), clearing bits `16..64`. -/
def bswap16W (x : W .u64) : SemM (W .u64) := do
  let b0 ← extractFieldW 0 8 x
  let b1 ← extractFieldW 8 8 x
  let s0 ← shlW b0 8
  (s0 ||w b1)

/-- Byte-swap low 32 bits (`BE32`), clearing bits `32..64`. -/
def bswap32W (x : W .u64) : SemM (W .u64) := do
  let b0 ← extractFieldW 0 8 x
  let b1 ← extractFieldW 8 8 x
  let b2 ← extractFieldW 16 8 x
  let b3 ← extractFieldW 24 8 x
  let s0 ← shlW b0 24
  let s1 ← shlW b1 16
  let s2 ← shlW b2 8
  let o1 ← (s0 ||w s1)
  let o2 ← (o1 ||w s2)
  (o2 ||w b3)

/-- Byte-swap all 64 bits (`BE64`). -/
def bswap64W (x : W .u64) : SemM (W .u64) := do
  let lo ← bswap32W x
  let xHi ← shrW x 32
  let hi ← bswap32W xHi
  let loSh ← shlW lo 32
  (loSh ||w hi)

/-- The run's layout words sit in three header cells of the arena, read by the entry region into
the statement and by the call and memory regions where they are used:
cell `18` = `(textVaddr, roVaddr)`, cell `19` = `(gaps, stackLen)`, cell `20` = `(heapLen, inputLen)`.
`textVaddr` is the address `callx` counts slots from, `roVaddr` the address of the read-only data,
`gaps` (`0` or `1`) whether every stack frame is followed by an unmapped frame, and the three
lengths the byte sizes of the stack, the heap and the input. -/
def sbpfCfgCell : BitVec 64 := 18#64

/-! ## 3. Ragged `sBPF v0..v3` Execution Regions (`R_2 .. R_7`, `R_1`, `R_0`) -/

/-- **`R_2`: `sbpf_shift_endian` (`cost = 1`).**
`arg0 = kind` (`0..5`: `LSH32`, `RSH32`, `ARSH32`, `LSH64`, `RSH64`, `ARSH64`;
`6..11`: `LE16`, `LE32`, `LE64`, `BE16`, `BE32`, `BE64`),
`arg1 = pairPtr` holding `(dstVal, rhsVal)` -> returns `rdVal`. -/
def sbpfShiftEndianProg : SemM (W .u64) := do
  let kind ← arg0W
  let pairPtr ← arg1W .consPtr
  let (a, b) ← consReadW pairPtr
  let m16 ← constW 0xFFFF#64
  let m1f ← constW 0x1F#64
  let sh5 ← (b &&w m1f)
  let a32 ← zext32W a
  let a32s ← sext32W a
  sem_match_tag kind with
  | 0#64  => do let s ← sllVar64W a32 sh5; zext32W s
  | 1#64  => do let s ← srlVar64W a32 sh5; zext32W s
  | 2#64  => do let s ← sraVar64W a32s sh5; zext32W s
  | 3#64  => sllVar64W a b
  | 4#64  => srlVar64W a b
  | 5#64  => sraVar64W a b
  | 6#64  => (a &&w m16)
  | 7#64  => zext32W a
  | 8#64  => return a
  | 9#64  => bswap16W a
  | 10#64 => bswap32W a
  | 11#64 => bswap64W a

/-- **`R_3`: `sbpf_call_lddw` (`cost = 1`).**
Handles 2-slot `LDDW` (`mode = 0`), internal `CALL_IMM` (`mode = 1`, the argument is the target
slot), `CALLX` (`mode = 3`, the argument is the register's value: an address at or above
`textVaddr`, eight bytes a slot), and nested subroutine `EXIT` (`mode = 2`, `callDepth > 0`). A
call saves `r6..r9`, `r10` and the return slot and advances `r10` by nothing where the program
moves its own frame pointer (`v1`, `v2`), else by one frame, or two where the stack has gaps. -/
def sbpfCallLddwProg : SemM (W .hashPtr) := do
  let mode ← arg0W
  let qPtr ← arg1W
  let (pc, tgtOrLo, depth, frameHead) ← hashReadW qPtr.toHashPtr
  let (sbfVer, codeBase, numSlots, r10) ← hashReadW (← addKW qPtr 2#64).toHashPtr
  let (r6, r7, r8, r9) ← hashReadW (← addKW qPtr 4#64).toHashPtr
  let z ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let maxDepth ← constW 64#64
  let (textVaddr, _) ← consReadW (← constW sbpfCfgCell).toConsPtr
  let (gapsW, _) ← consReadW (← constW (sbpfCfgCell + 1#64)).toConsPtr
  let isXMode ← (mode === three)
  let isCallMode ← ((← (mode === one)) ||w isXMode)
  let xTarget ← shrW (← (tgtOrLo -w textVaddr)) 3
  let callTarget ← muxW isXMode xTarget tgtOrLo
  let modeSel ← muxW isCallMode one mode
  let (lddwVal, nextPc, nextDepth, nextFrame, nR6, nR7, nR8, nR9, nR10) ← (sem_match_tag modeSel with
  | 0#64 => do
    let isV2 ← (sbfVer === two)
    requireW (← ~w isV2)
    let pc1 ← addKW pc 1#64
    requireLtW pc1 numSlots
    let raw2 ← readArenaWord64W codeBase pc1
    let opc2 ← extractFieldW 0 8 raw2
    requireEqW opc2 z
    let hiMask ← constW 0xFFFF_FFFF_0000_0000#64
    let hiPart ← (raw2 &&w hiMask)
    let loPart ← zext32W tgtOrLo
    let full ← (loPart ||w hiPart)
    let pc2 ← addKW pc 2#64
    return (full, pc2, depth, frameHead, r6, r7, r8, r9, r10)
  | 1#64 => do
    sem_when isXMode do
      requireLeW textVaddr tgtOrLo
    requireLtW callTarget numSlots
    let nextD ← addKW depth 1#64
    requireLtW nextD maxDepth
    let retPc ← addKW pc 1#64
    let savedRegsPtr ← hashAllocW r6 r7 r8 r9
    let newFramePtr ← hashAllocW r10 retPc frameHead ⟨savedRegsPtr.id⟩
    let manual ← ((← (sbfVer === one)) ||w (← (sbfVer === two)))
    let b0 ← muxW (← bit0W gapsW) (← constW 8192#64) (← constW 4096#64)
    let bump ← muxW manual z b0
    let bumpedR10 ← (r10 +w bump)
    return (z, callTarget, nextD, ⟨newFramePtr.id⟩, r6, r7, r8, r9, bumpedR10)
  | 2#64 => do
    requireLtW z depth
    let prevD ← (depth -w one)
    let (savedR10, retPc, prevFrame, savedRegsPtr) ← hashReadW frameHead.toHashPtr
    let (sR6, sR7, sR8, sR9) ← hashReadW savedRegsPtr.toHashPtr
    return (z, retPc, prevD, prevFrame, sR6, sR7, sR8, sR9, savedR10))
  let out0 ← hashAllocW lddwVal nextPc nextDepth nextFrame
  let out1 ← hashAllocW nR6 nR7 nR8 nR9
  let out2 ← consAllocW nR10 z
  hashAllocW ⟨out0.id⟩ ⟨out1.id⟩ ⟨out2.id⟩ z

/-- **`R_4`: `sbpf_mul_div` (`cost = 1`).**
Isolates the sole `64×64 → 128` `mulLoHiW` (`IntMulCo`) across all 12 `sBPF v0..v3` multiply,
high-multiply, divide, and modulo instructions. -/
def sbpfMulDivProg : SemM (W .u64) := do
  let ctrl ← arg0W
  let qPtr ← arg1W .hashPtr
  let (a, b, qWit, rWit) ← hashReadW qPtr
  let z ← constW 0#64
  let two ← constW 2#64
  let sign64 ← constW 0x8000_0000_0000_0000#64
  let all1_64 ← constW 0xFFFF_FFFF_FFFF_FFFF#64
  let sign32 ← constW 0x8000_0000#64
  let all1_32 ← constW 0xFFFF_FFFF#64

  let kind ← extractFieldW 0 4 ctrl
  let isImmBit ← extractFieldW 4 1 ctrl
  let isImm ← bit0W isImmBit
  let sbfVer ← extractFieldW 5 2 ctrl
  let isV2 ← (sbfVer === two)

  let a32 ← zext32W a
  let b32 ← zext32W b
  let immV2 ← (isImm &&w isV2)
  let udiv64D ← muxW immV2 b32 b
  let uhmulRhs ← muxW isImm b32 b

  let aNeg64 ← (sign64 <=w a)
  let bNeg64 ← (sign64 <=w b)
  let negA64 ← (z -w a)
  let negB64 ← (z -w b)
  let absA64 ← muxW aNeg64 negA64 a
  let absB64 ← muxW bNeg64 negB64 b

  let aNeg32 ← (sign32 <=w a32)
  let bNeg32 ← (sign32 <=w b32)
  let negA32 ← zext32W (← (z -w a32))
  let negB32 ← zext32W (← (z -w b32))
  let absA32 ← muxW aNeg32 negA32 a32
  let absB32 ← muxW bNeg32 negB32 b32

  let isK1 ← (kind === (← constW 1#64))
  let isK3 ← (kind === (← constW 3#64))
  let isK4 ← (kind === (← constW 4#64))
  let isK5 ← (kind === (← constW 5#64))
  let isK6 ← (kind === (← constW 6#64))
  let isK7 ← (kind === (← constW 7#64))
  let isK8 ← (kind === (← constW 8#64))
  let isK9 ← (kind === (← constW 9#64))
  let isK10 ← (kind === (← constW 10#64))
  let isK11 ← (kind === (← constW 11#64))

  let isUdiv64 ← (isK3 ||w isK4)
  let isUdiv32 ← (isK6 ||w isK7)
  let isSdiv64 ← (isK8 ||w isK9)
  let isSdiv32 ← (isK10 ||w isK11)
  let d1 ← (isUdiv64 ||w isUdiv32)
  let d2 ← (isSdiv64 ||w isSdiv32)
  let isAnyDiv ← (d1 ||w d2)

  let lhs1 ← muxW isK5 a32 a
  let lhs2 ← muxW isUdiv64 udiv64D lhs1
  let lhs3 ← muxW isUdiv32 b32 lhs2
  let lhs4 ← muxW isSdiv64 absB64 lhs3
  let mulLhs ← muxW isSdiv32 absB32 lhs4

  let rhs1 ← muxW isK1 uhmulRhs b
  let rhs2 ← muxW isK5 b32 rhs1
  let mulRhs ← muxW isAnyDiv qWit rhs2

  let (prodLo, prodHi) ← mulLoHiW mulLhs mulRhs

  sem_match_tag kind with
  | 0#64 => return prodLo
  | 1#64 => return prodHi
  | 2#64 => do
    let sub1 ← muxW aNeg64 b z
    let sub2 ← muxW bNeg64 a z
    let t1 ← (prodHi -w sub1)
    (t1 -w sub2)
  | 3#64 => do
    requireW (← neZeroW udiv64D)
    requireEqW prodHi z
    requireLtW rWit udiv64D
    requireLeW prodLo a
    requireEqW (← (prodLo +w rWit)) a
    return qWit
  | 4#64 => do
    requireW (← neZeroW udiv64D)
    requireEqW prodHi z
    requireLtW rWit udiv64D
    requireLeW prodLo a
    requireEqW (← (prodLo +w rWit)) a
    return rWit
  | 5#64 => do
    let s32 ← sext32W prodLo
    let z32 ← zext32W prodLo
    muxW isV2 z32 s32
  | 6#64 => do
    requireW (← neZeroW b32)
    requireEqW prodHi z
    requireLtW rWit b32
    requireLeW prodLo a32
    requireEqW (← (prodLo +w rWit)) a32
    return qWit
  | 7#64 => do
    requireW (← neZeroW b32)
    requireEqW prodHi z
    requireLtW rWit b32
    requireLeW prodLo a32
    requireEqW (← (prodLo +w rWit)) a32
    return rWit
  | 8#64 => do
    requireW (← neZeroW b)
    let ovf ← ((← (a === sign64)) &&w (← (b === all1_64)))
    requireW (← ~w ovf)
    requireEqW prodHi z
    requireLtW rWit absB64
    requireLeW prodLo absA64
    requireEqW (← (prodLo +w rWit)) absA64
    let qNeg ← (aNeg64 ^w bNeg64)
    muxW qNeg (← (z -w qWit)) qWit
  | 9#64 => do
    requireW (← neZeroW b)
    let ovf ← ((← (a === sign64)) &&w (← (b === all1_64)))
    requireW (← ~w ovf)
    requireEqW prodHi z
    requireLtW rWit absB64
    requireLeW prodLo absA64
    requireEqW (← (prodLo +w rWit)) absA64
    muxW aNeg64 (← (z -w rWit)) rWit
  | 10#64 => do
    requireW (← neZeroW b32)
    let ovf ← ((← (a32 === sign32)) &&w (← (b32 === all1_32)))
    requireW (← ~w ovf)
    requireEqW prodHi z
    requireLtW rWit absB32
    requireLeW prodLo absA32
    requireEqW (← (prodLo +w rWit)) absA32
    let qNeg ← (aNeg32 ^w bNeg32)
    zext32W (← muxW qNeg (← (z -w qWit)) qWit)
  | 11#64 => do
    requireW (← neZeroW b32)
    let ovf ← ((← (a32 === sign32)) &&w (← (b32 === all1_32)))
    requireW (← ~w ovf)
    requireEqW prodHi z
    requireLtW rWit absB32
    requireLeW prodLo absA32
    requireEqW (← (prodLo +w rWit)) absA32
    zext32W (← muxW aNeg32 (← (z -w rWit)) rWit)

/-- Verify one 64-bit aligned mutable-RAM word access at `opIdx` against `GigacircuitShardOps.opRowOk`
(`prev1`/`next1` doubly-linked RMW record in `pOps` and `DictRec` in `pDict`), returning `curV`. -/
def verifyOneRamOpW (pDict nDict pOps nOps opIdx expIsW expAddr storeMask storeBits : W .u64) :
    SemM (W .u64) := do
  let one ← constW 1#64
  let two ← constW 2#64
  requireLtW opIdx nOps
  let opCell ← (pOps +w (← shlW opIdx 2))
  let (isW, slot, addr, val) ← hashReadW opCell.toHashPtr
  let (curV, prev1, next1, _) ← hashReadW (← addKW opCell 2#64).toHashPtr
  requireLtW isW two
  requireEqW isW expIsW
  requireEqW addr expAddr
  requireLtW slot nDict
  let dictCell ← (pDict +w (← shlW slot 1))
  let (dAddr, dPre, dPost, dFirst) ← hashReadW dictCell.toHashPtr
  requireEqW dAddr expAddr
  let isWriteMask ← bit0W isW
  let nMask ← ~w storeMask
  let kept ← (curV &&w nMask)
  let ins ← (storeBits &&w storeMask)
  let expectedWriteVal ← (kept ||w ins)
  let expectedVal ← muxW isWriteMask expectedWriteVal curV
  requireEqW val expectedVal
  let afterV ← muxW isWriteMask val curV
  let opIdx1 ← addKW opIdx 1#64
  let hasPrev ← neZeroW prev1
  sem_if hasPrev then do
    let prevIdx ← (prev1 -w one)
    requireLtW prevIdx opIdx
    let prevCell ← (pOps +w (← shlW prevIdx 2))
    let (pIsW, pSlot, _, pVal) ← hashReadW prevCell.toHashPtr
    let (pCurV, _, pNext1, _) ← hashReadW (← addKW prevCell 2#64).toHashPtr
    let pAfter ← muxW (← bit0W pIsW) pVal pCurV
    requireEqW pSlot slot
    requireEqW pAfter curV
    requireEqW pNext1 opIdx1
  else do
    requireEqW curV dPre
    requireEqW dFirst opIdx
  let hasNext ← neZeroW next1
  sem_if hasNext then do
    let nextIdx ← (next1 -w one)
    requireLtW opIdx nextIdx
    requireLtW nextIdx nOps
    let nextCell ← (pOps +w (← shlW nextIdx 2))
    let (_, nSlot, _, _) ← hashReadW nextCell.toHashPtr
    let (_, nPrev1, _, _) ← hashReadW (← addKW nextCell 2#64).toHashPtr
    requireEqW nSlot slot
    requireEqW nPrev1 opIdx1
  else do
    requireEqW afterV dPost
  return curV

/-- **`R_5`: `sbpf_mem_ld_st` (`cost = 1`).**
Executes 1/2/4/8-byte `LDX`, `STX`, and `ST_IMM` across read-only `.rodata` and mutable RAM. -/
def sbpfMemLdStProg : SemM (W .consPtr) := do
  let ctrl ← arg0W
  let qPtr ← arg1W
  let (vaddr, storeVal, opIdx, roBase) ← hashReadW qPtr.toHashPtr
  let (roLen, pDict, pOps, nPacked) ← hashReadW (← addKW qPtr 2#64).toHashPtr
  let nDict ← extractFieldW 0 32 nPacked
  let nOps ← shrW nPacked 32
  let (_, roVaddr) ← consReadW (← constW sbpfCfgCell).toConsPtr
  let (gapsW, stackLen) ← consReadW (← constW (sbpfCfgCell + 1#64)).toConsPtr
  let (heapLen, inputLen) ← consReadW (← constW (sbpfCfgCell + 2#64)).toConsPtr
  let z ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let c7 ← constW 7#64
  let c8 ← constW 8#64
  let c64 ← constW 64#64
  let clr3 ← constW (~~~7#64)

  let isStoreW ← extractFieldW 0 1 ctrl
  let isStore ← bit0W isStoreW
  let widthCode ← extractFieldW 1 2 ctrl

  let (widthBytes, widthMask) ← (sem_match_tag widthCode with
  | 0#64 => return (one, ← constW 0xFF#64)
  | 1#64 => return (← constW 2#64, ← constW 0xFFFF#64)
  | 2#64 => return (← constW 4#64, ← constW 0xFFFF_FFFF#64)
  | 3#64 => return (c8, ← constW 0xFFFF_FFFF_FFFF_FFFF#64))

  let hi32 ← shrW vaddr 32
  let lo32 ← zext32W vaddr
  let isStack ← (hi32 === two)
  let isHeap ← (hi32 === three)
  let isInput ← (hi32 === (← constW 4#64))
  let isMutRam ← ((← (isStack ||w isHeap)) ||w isInput)

  sem_if isMutRam then do
    let gaps ← bit0W gapsW
    let stackGapped ← (isStack &&w gaps)
    sem_if stackGapped then do
      requireLtW lo32 (← shlW stackLen 1)
      requireEqW (← extractFieldW 12 1 lo32) z
      requireLeW (← ((← (lo32 &&w (← constW 4095#64))) +w widthBytes)) (← constW 4096#64)
    else do
      let len1 ← muxW isHeap heapLen inputLen
      let regionLen ← muxW isStack stackLen len1
      requireLeW (← (lo32 +w widthBytes)) regionLen
    let alignedAddr ← (vaddr &&w clr3)
    let byteOff ← (vaddr &&w c7)
    let shBits ← shlW byteOff 3
    let endByte ← (byteOff +w widthBytes)
    let crosses ← (c8 <w endByte)
    let maskedStore ← (storeVal &&w widthMask)
    let loMask ← sllVar64W widthMask shBits
    let loStore ← sllVar64W maskedStore shBits
    let curV0 ← verifyOneRamOpW pDict nDict pOps nOps opIdx isStoreW alignedAddr loMask loStore
    let hiShift ← (c64 -w shBits)
    let curV1 ← sem_if crosses then do
      let hiMask ← srlVar64W widthMask hiShift
      let hiStore ← srlVar64W maskedStore hiShift
      let opIdx1 ← addKW opIdx 1#64
      let addr1 ← addKW alignedAddr 8#64
      verifyOneRamOpW pDict nDict pOps nOps opIdx1 isStoreW addr1 hiMask hiStore
    else return z
    let loRead ← srlVar64W curV0 shBits
    let hiRead ← sem_if crosses then sllVar64W curV1 hiShift else return z
    let merged ← ((← (loRead ||w hiRead)) &&w widthMask)
    let loaded ← muxW isStore z merged
    let nextOpIdx ← muxW crosses (← addKW opIdx 2#64) (← addKW opIdx 1#64)
    consAllocW loaded nextOpIdx
  else do
    requireEqW isStoreW z
    requireLeW roVaddr vaddr
    let roOff ← (vaddr -w roVaddr)
    let roEnd ← (roOff +w widthBytes)
    requireLeW roEnd roLen
    requireLeW roOff roEnd
    let wordIdx ← shrW roOff 3
    let byteOff ← (roOff &&w c7)
    let shBits ← shlW byteOff 3
    let endByte ← (byteOff +w widthBytes)
    let crosses ← (c8 <w endByte)
    let w0 ← readArenaWord64W roBase wordIdx
    let loRead ← srlVar64W w0 shBits
    let hiRead ← sem_if crosses then do
      let w1 ← readArenaWord64W roBase (← addKW wordIdx 1#64)
      let hiShift ← (c64 -w shBits)
      sllVar64W w1 hiShift
    else return z
    let loaded ← ((← (loRead ||w hiRead)) &&w widthMask)
    consAllocW loaded opIdx

/-! ### Modular Decoders for `R_1` (`sbpf_step`) -/

structure MemClassW where
  isLdx       : W .mask
  isStx       : W .mask
  isStore     : W .mask
  isMem       : W .mask
  widthCode   : W .u64

def sbpfDecodeMemW (opc : W .u64) (isV2 notV2 : W .mask) : SemM MemClassW := do
  let z ← constW 0#64; let one ← constW 1#64; let two ← constW 2#64; let three ← constW 3#64
  let mL1 ← (opc === (← constW 0x71#64)); let mL2 ← (opc === (← constW 0x69#64))
  let mL4 ← (opc === (← constW 0x61#64)); let mL8 ← (opc === (← constW 0x79#64))
  let mX1 ← (opc === (← constW 0x73#64)); let mX2 ← (opc === (← constW 0x6b#64))
  let mX4 ← (opc === (← constW 0x63#64)); let mX8 ← (opc === (← constW 0x7b#64))
  let mI1 ← (opc === (← constW 0x72#64)); let mI2 ← (opc === (← constW 0x6a#64))
  let mI4 ← (opc === (← constW 0x62#64)); let mI8 ← (opc === (← constW 0x7a#64))
  let v2L1 ← (opc === (← constW 0x2c#64)); let v2L2 ← (opc === (← constW 0x3c#64))
  let v2L4 ← (opc === (← constW 0x8c#64)); let v2L8 ← (opc === (← constW 0x9c#64))
  let v2I1 ← (opc === (← constW 0x27#64)); let v2I2 ← (opc === (← constW 0x37#64))
  let v2I4 ← (opc === (← constW 0x87#64)); let v2I8 ← (opc === (← constW 0x97#64))
  let v2X1 ← (opc === (← constW 0x2f#64)); let v2X2 ← (opc === (← constW 0x3f#64))
  let v2X4 ← (opc === (← constW 0x8f#64)); let v2X8 ← (opc === (← constW 0x9f#64))
  let ldx1 ← ((← (mL1 &&w notV2)) ||w (← (v2L1 &&w isV2)))
  let ldx2 ← ((← (mL2 &&w notV2)) ||w (← (v2L2 &&w isV2)))
  let ldx4 ← ((← (mL4 &&w notV2)) ||w (← (v2L4 &&w isV2)))
  let ldx8 ← ((← (mL8 &&w notV2)) ||w (← (v2L8 &&w isV2)))
  let stx1 ← ((← (mX1 &&w notV2)) ||w (← (v2X1 &&w isV2)))
  let stx2 ← ((← (mX2 &&w notV2)) ||w (← (v2X2 &&w isV2)))
  let stx4 ← ((← (mX4 &&w notV2)) ||w (← (v2X4 &&w isV2)))
  let stx8 ← ((← (mX8 &&w notV2)) ||w (← (v2X8 &&w isV2)))
  let sti1 ← ((← (mI1 &&w notV2)) ||w (← (v2I1 &&w isV2)))
  let sti2 ← ((← (mI2 &&w notV2)) ||w (← (v2I2 &&w isV2)))
  let sti4 ← ((← (mI4 &&w notV2)) ||w (← (v2I4 &&w isV2)))
  let sti8 ← ((← (mI8 &&w notV2)) ||w (← (v2I8 &&w isV2)))
  let isLdx ← ((← (ldx1 ||w ldx2)) ||w (← (ldx4 ||w ldx8)))
  let isStx ← ((← (stx1 ||w stx2)) ||w (← (stx4 ||w stx8)))
  let isSti ← ((← (sti1 ||w sti2)) ||w (← (sti4 ||w sti8)))
  let isStore ← (isStx ||w isSti)
  let isMem ← (isLdx ||w isStore)
  let memW2 ← ((← (ldx2 ||w stx2)) ||w sti2)
  let memW4 ← ((← (ldx4 ||w stx4)) ||w sti4)
  let memW8 ← ((← (ldx8 ||w stx8)) ||w sti8)
  let wc1 ← muxW memW2 one z
  let wc2 ← muxW memW4 two wc1
  let widthCode ← muxW memW8 three wc2
  return { isLdx, isStx, isStore, isMem, widthCode }

structure MulShiftClassW where
  isShiftEndian : W .mask
  shiftEndKind  : W .u64
  isMulDiv      : W .mask
  mulDivKind    : W .u64

def sbpfDecodeMulShiftW (opc cls hi4 imm32u : W .u64) (isV2 notV2 : W .mask) :
    SemM MulShiftClassW := do
  let z ← constW 0#64; let one ← constW 1#64; let two ← constW 2#64; let three ← constW 3#64
  let isAlu32Cls ← (cls === (← constW 0x4#64))
  let isAlu64Cls ← (cls === (← constW 0x7#64))
  let hiLsh ← (hi4 === (← constW 0x6#64))
  let hiRsh ← (hi4 === (← constW 0x7#64))
  let hiArsh ← (hi4 === (← constW 0xc#64))
  let isShiftOp ← ((← (hiLsh ||w hiRsh)) ||w hiArsh)
  let isShift32 ← (isAlu32Cls &&w isShiftOp)
  let isShift64 ← (isAlu64Cls &&w isShiftOp)
  let isOpcLe ← ((← (opc === (← constW 0xd4#64))) &&w notV2)
  let isOpcBe ← (opc === (← constW 0xdc#64))
  let imm16 ← (imm32u === (← constW 16#64))
  let imm32 ← (imm32u === (← constW 32#64))
  let imm64 ← (imm32u === (← constW 64#64))
  let validEndImm ← ((← (imm16 ||w imm32)) ||w imm64)
  let isEndian ← ((← (isOpcLe ||w isOpcBe)) &&w validEndImm)
  let isShiftEndian ← ((← (isShift32 ||w isShift64)) ||w isEndian)
  let sk1 ← muxW hiRsh one z
  let sk2 ← muxW hiArsh two sk1
  let sk64 ← (sk2 +w three)
  let skShift ← muxW isShift64 sk64 sk2
  let ekBase ← muxW isOpcBe (← constW 9#64) (← constW 6#64)
  let ekOff1 ← muxW imm32 one z
  let ekOff ← muxW imm64 two ekOff1
  let ekKind ← (ekBase +w ekOff)
  let shiftEndKind ← muxW isEndian ekKind skShift

  let hiMul ← (hi4 === two)
  let hiDiv ← (hi4 === three)
  let hiMod ← (hi4 === (← constW 0x9#64))
  let clsMul32 ← ((← (isAlu32Cls &&w hiMul)) &&w notV2)
  let clsDiv32 ← ((← (isAlu32Cls &&w hiDiv)) &&w notV2)
  let clsMod32 ← ((← (isAlu32Cls &&w hiMod)) &&w notV2)
  let clsMul64 ← ((← (isAlu64Cls &&w hiMul)) &&w notV2)
  let clsDiv64 ← ((← (isAlu64Cls &&w hiDiv)) &&w notV2)
  let clsMod64 ← ((← (isAlu64Cls &&w hiMod)) &&w notV2)
  let isPqrCls ← ((← (cls === (← constW 0x6#64))) &&w isV2)
  let pqrUhmul ← (isPqrCls &&w (← (hi4 === three)))
  let pqrDiv32 ← (isPqrCls &&w (← (hi4 === (← constW 0x4#64))))
  let pqrDiv64 ← (isPqrCls &&w (← (hi4 === (← constW 0x5#64))))
  let pqrMod32 ← (isPqrCls &&w (← (hi4 === (← constW 0x6#64))))
  let pqrMod64 ← (isPqrCls &&w (← (hi4 === (← constW 0x7#64))))
  let pqrMul32 ← (isPqrCls &&w (← (hi4 === (← constW 0x8#64))))
  let pqrMul64 ← (isPqrCls &&w (← (hi4 === (← constW 0x9#64))))
  let pqrShmul ← (isPqrCls &&w (← (hi4 === (← constW 0xb#64))))
  let pqrSdiv32 ← (isPqrCls &&w (← (hi4 === (← constW 0xc#64))))
  let pqrSdiv64 ← (isPqrCls &&w (← (hi4 === (← constW 0xd#64))))
  let pqrSmod32 ← (isPqrCls &&w (← (hi4 === (← constW 0xe#64))))
  let pqrSmod64 ← (isPqrCls &&w (← (hi4 === (← constW 0xf#64))))
  let mdMul64 ← (clsMul64 ||w pqrMul64)
  let mdDiv64 ← (clsDiv64 ||w pqrDiv64)
  let mdMod64 ← (clsMod64 ||w pqrMod64)
  let mdMul32 ← (clsMul32 ||w pqrMul32)
  let mdDiv32 ← (clsDiv32 ||w pqrDiv32)
  let mdMod32 ← (clsMod32 ||w pqrMod32)
  let g1 ← ((← (mdMul64 ||w pqrUhmul)) ||w (← (pqrShmul ||w mdDiv64)))
  let g2 ← ((← (mdMod64 ||w mdMul32)) ||w (← (mdDiv32 ||w mdMod32)))
  let g3 ← ((← (pqrSdiv64 ||w pqrSmod64)) ||w (← (pqrSdiv32 ||w pqrSmod32)))
  let isMulDiv ← ((← (g1 ||w g2)) ||w g3)
  let mk1 ← muxW pqrUhmul one z
  let mk2 ← muxW pqrShmul two mk1
  let mk3 ← muxW mdDiv64 three mk2
  let mk4 ← muxW mdMod64 (← constW 4#64) mk3
  let mk5 ← muxW mdMul32 (← constW 5#64) mk4
  let mk6 ← muxW mdDiv32 (← constW 6#64) mk5
  let mk7 ← muxW mdMod32 (← constW 7#64) mk6
  let mk8 ← muxW pqrSdiv64 (← constW 8#64) mk7
  let mk9 ← muxW pqrSmod64 (← constW 9#64) mk8
  let mk10 ← muxW pqrSdiv32 (← constW 10#64) mk9
  let mulDivKind ← muxW pqrSmod32 (← constW 11#64) mk10
  return { isShiftEndian, shiftEndKind, isMulDiv, mulDivKind }

def sbpfEvalFastAluW (opc cls hi4 imm32u dstVal aluRhs a32 b32 : W .u64)
    (isRegSrc isImmSrc isV2 notV2 : W .mask) : SemM (W .mask × W .u64) := do
  let z ← constW 0#64; let one ← constW 1#64
  let isAlu32Cls ← (cls === (← constW 0x4#64))
  let isAlu64Cls ← (cls === (← constW 0x7#64))
  let hiAdd ← (hi4 === z)
  let hiSub ← (hi4 === one)
  let hiOr  ← (hi4 === (← constW 0x4#64))
  let hiAnd ← (hi4 === (← constW 0x5#64))
  let hiNeg ← ((← ((← (hi4 === (← constW 0x8#64))) &&w isImmSrc)) &&w notV2)
  let hiXor ← (hi4 === (← constW 0xa#64))
  let hiMov ← (hi4 === (← constW 0xb#64))
  let a1 ← ((← (hiAdd ||w hiSub)) ||w (← (hiOr ||w hiAnd)))
  let a2 ← ((← (hiNeg ||w hiXor)) ||w hiMov)
  let isCommonAluHi ← (a1 ||w a2)
  let isHor64 ← ((← (opc === (← constW 0xf7#64))) &&w isV2)
  let isFastAlu32 ← (isAlu32Cls &&w isCommonAluHi)
  let isFastAlu64 ← ((← (isAlu64Cls &&w isCommonAluHi)) ||w isHor64)
  let isFastAlu ← (isFastAlu32 ||w isFastAlu64)

  let swapSub ← (isImmSrc &&w isV2)
  let lhsAdd ← muxW isFastAlu32 a32 dstVal
  let rhsAdd ← muxW isFastAlu32 b32 aluRhs
  let sumVal ← (lhsAdd +w rhsAdd)
  let subLhs ← muxW swapSub rhsAdd lhsAdd
  let subRhs ← muxW swapSub lhsAdd rhsAdd
  let diffVal ← (subLhs -w subRhs)
  let orVal ← (lhsAdd ||w rhsAdd)
  let andVal ← (lhsAdd &&w rhsAdd)
  let xorVal ← (lhsAdd ^w rhsAdd)
  let negVal ← (z -w lhsAdd)
  let horVal ← (dstVal ||w (← shlW imm32u 32))

  let sum32Ext ← muxW isV2 (← zext32W sumVal) (← sext32W sumVal)
  let diff32Ext ← muxW isV2 (← zext32W diffVal) (← sext32W diffVal)
  let neg32Ext ← zext32W negVal
  let mov32NeedSext ← (isRegSrc &&w isV2)
  let mov32Ext ← muxW mov32NeedSext (← sext32W b32) b32

  let addOut ← muxW isFastAlu32 sum32Ext sumVal
  let subOut ← muxW isFastAlu32 diff32Ext diffVal
  let negOut ← muxW isFastAlu32 neg32Ext negVal
  let movOut ← muxW isFastAlu32 mov32Ext aluRhs

  let ar1 ← muxW hiSub subOut addOut
  let ar2 ← muxW hiOr orVal ar1
  let ar3 ← muxW hiAnd andVal ar2
  let ar4 ← muxW hiXor xorVal ar3
  let ar5 ← muxW hiNeg negOut ar4
  let ar6 ← muxW hiMov movOut ar5
  let fastAluVal ← muxW isHor64 horVal ar6
  return (isFastAlu, fastAluVal)

def sbpfEvalBranchW (opc cls hi4 dstVal aluRhs a32 b32 : W .u64) (isV3 : W .mask) :
    SemM (W .mask × W .mask) := do
  let one ← constW 1#64; let two ← constW 2#64; let three ← constW 3#64
  let isJa ← (opc === (← constW 0x05#64))
  let isJmp64Cls ← (cls === (← constW 0x5#64))
  let isJmp32Cls ← ((← (cls === (← constW 0x6#64))) &&w isV3)
  let jEq  ← (hi4 === one)
  let jGt  ← (hi4 === two)
  let jGe  ← (hi4 === three)
  let jSet ← (hi4 === (← constW 0x4#64))
  let jNe  ← (hi4 === (← constW 0x5#64))
  let jSgt ← (hi4 === (← constW 0x6#64))
  let jSge ← (hi4 === (← constW 0x7#64))
  let jLt  ← (hi4 === (← constW 0xa#64))
  let jLe  ← (hi4 === (← constW 0xb#64))
  let jSlt ← (hi4 === (← constW 0xc#64))
  let jSle ← (hi4 === (← constW 0xd#64))
  let b1 ← ((← (jEq ||w jGt)) ||w (← (jGe ||w jSet)))
  let b2 ← ((← (jNe ||w jSgt)) ||w (← (jSge ||w jLt)))
  let b3 ← ((← (jLe ||w jSlt)) ||w jSle)
  let validJccHi ← ((← (b1 ||w b2)) ||w b3)
  let isJcc64 ← (isJmp64Cls &&w validJccHi)
  let isJcc32 ← (isJmp32Cls &&w validJccHi)
  let isBranch ← ((← (isJa ||w isJcc64)) ||w isJcc32)

  let cmpA ← muxW isJcc32 a32 dstVal
  let cmpB ← muxW isJcc32 b32 aluRhs
  let signBit ← muxW isJcc32 (← constW 0x8000_0000#64) (← constW 0x8000_0000_0000_0000#64)
  let sCmpA ← (cmpA ^w signBit)
  let sCmpB ← (cmpB ^w signBit)

  let cEq ← (cmpA === cmpB)
  let cNe ← ~w cEq
  let cLt ← (cmpA <w cmpB)
  let cLe ← (cmpA <=w cmpB)
  let cGt ← ~w cLe
  let cGe ← ~w cLt
  let cSlt ← (sCmpA <w sCmpB)
  let cSle ← (sCmpA <=w sCmpB)
  let cSgt ← ~w cSle
  let cSge ← ~w cSlt
  let cSet ← neZeroW (← (cmpA &&w cmpB))

  let tk1 ← muxW jGt cGt cEq
  let tk2 ← muxW jGe cGe tk1
  let tk3 ← muxW jSet cSet tk2
  let tk4 ← muxW jNe cNe tk3
  let tk5 ← muxW jSgt cSgt tk4
  let tk6 ← muxW jSge cSge tk5
  let tk7 ← muxW jLt cLt tk6
  let tk8 ← muxW jLe cLe tk7
  let tk9 ← muxW jSlt cSlt tk8
  let tkJcc ← muxW jSle cSle tk9
  let brTaken ← (isJa ||w tkJcc)
  return (isBranch, brTaken)

/-- **`R_1`: `sbpf_step` (Cycle Stepper Carrying `r0..r10` + Call Stack + RMW Cursor, `cost = 2`, `ncarry = 24`).** -/
def sbpfStepProg : SemM (W .hashPtr) := do
  let pc ← arg0W
  let stepIdx ← arg1W
  let regs ← (List.range 11).mapM fun i => carryInW i
  let callDepth ← carryInW 11
  let frameHead ← carryInW 12
  let opIdx ← carryInW 13
  let sbfVer ← carryInW 14
  let codeBase ← carryInW 15
  let numSlots ← carryInW 16
  let tapeBase ← carryInW 17
  let roBase ← carryInW 18
  let roLen ← carryInW 19
  let pDict ← carryInW 20
  let pOps ← carryInW 21
  let nPacked ← carryInW 22
  let fuelBudget ← carryInW 23

  let z ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let ten ← constW 10#64

  requireLtW stepIdx fuelBudget
  requireLtW pc numSlots

  let raw ← readArenaWord64W codeBase pc
  let opc ← extractFieldW 0 8 raw
  let dst ← extractFieldW 8 4 raw
  let src ← extractFieldW 12 4 raw
  let off16u ← extractFieldW 16 16 raw
  let imm32u ← shrW raw 32
  let imm64s ← sext32W imm32u
  let off64s ← sext16W off16u

  requireLeW dst ten
  requireLeW src ten
  let dstVal ← muxReg11W z regs dst
  let srcVal ← muxReg11W z regs src

  let cls ← extractFieldW 0 3 opc
  let srcBitW ← extractFieldW 3 1 opc
  let isRegSrc ← bit0W srcBitW
  let isImmSrc ← ~w isRegSrc
  let hi4 ← extractFieldW 4 4 opc

  let isV1 ← (sbfVer === one)
  let isV2 ← (sbfVer === two)
  let isV3 ← (sbfVer === three)
  let notV2 ← ~w isV2
  let isV1OrV2 ← (isV1 ||w isV2)

  let isOpcExit ← (opc === (← constW 0x95#64))
  let depthZero ← (callDepth === z)
  let isTopExit ← (isOpcExit &&w depthZero)
  let isSubExit ← (isOpcExit &&w (← ~w depthZero))
  let isLddw ← ((← (opc === (← constW 0x18#64))) &&w notV2)
  let isCallImm ← ((← (opc === (← constW 0x85#64))) &&w (← (src === one)))
  let isCallReg ← (opc === (← constW 0x8d#64))
  let isCallAny ← (isCallImm ||w isCallReg)
  let isCallLddw ← ((← (isLddw ||w isCallAny)) ||w isSubExit)

  let aluRhs ← muxW isRegSrc srcVal imm64s
  let a32 ← zext32W dstVal
  let b32 ← zext32W aluRhs

  let mc ← sbpfDecodeMemW opc isV2 notV2
  let ms ← sbpfDecodeMulShiftW opc cls hi4 imm32u isV2 notV2
  let (isFastAlu, fastAluVal) ← sbpfEvalFastAluW opc cls hi4 imm32u dstVal aluRhs a32 b32
    isRegSrc isImmSrc isV2 notV2
  let (isBranch, brTaken) ← sbpfEvalBranchW opc cls hi4 dstVal aluRhs a32 b32 isV3

  let v1 ← ((← (isTopExit ||w isCallLddw)) ||w (← (mc.isMem ||w ms.isShiftEndian)))
  let v2 ← ((← (ms.isMulDiv ||w isFastAlu)) ||w isBranch)
  requireW (← (v1 ||w v2))

  let writesDst ← ((← (isFastAlu ||w ms.isShiftEndian)) ||w (← (ms.isMulDiv ||w (← (mc.isLdx ||w isLddw)))))
  let isAdd64Imm ← (opc === (← constW 0x07#64))
  let aligned64 ← ((← (imm32u &&w (← constW 63#64))) === z)
  let allowR10Bump ← ((← (isV1OrV2 &&w isAdd64Imm)) &&w aligned64)
  sem_when (← (writesDst &&w (← ~w allowR10Bump))) do
    requireLtW dst ten

  let pc1 ← addKW pc 1#64

  let shiftEndVal ← sem_if ms.isShiftEndian then do
    let p ← consAllocW dstVal aluRhs
    callW (← constW 2#64) ms.shiftEndKind ⟨p.id⟩
  else return z

  let mulDivVal ← sem_if ms.isMulDiv then do
    let isImmnum ← muxW isImmSrc (← constW 16#64) z
    let verSh ← shlW sbfVer 5
    let ctrl ← ((← (ms.mulDivKind ||w isImmnum)) ||w verSh)
    let tapeCell ← (tapeBase +w (← shlW stepIdx 1))
    let (qWit, rWit) ← consReadW tapeCell.toConsPtr
    let q ← hashAllocW dstVal aluRhs qWit rWit
    callW (← constW 4#64) ctrl ⟨q.id⟩
  else return z

  let (memLoadVal, memNextOpIdx) ← sem_if mc.isMem then do
    let baseReg ← muxW mc.isLdx srcVal dstVal
    let vaddr ← (baseReg +w off64s)
    let storeVal ← muxW mc.isStx srcVal imm64s
    let stBit ← muxW mc.isStore one z
    let wSh ← shlW mc.widthCode 1
    let vSh ← shlW sbfVer 3
    let ctrl ← ((← (stBit ||w wSh)) ||w vSh)
    let q0 ← hashAllocW vaddr storeVal opIdx roBase
    let q1 ← hashAllocW roLen pDict pOps nPacked
    requireEqW (← addKW ⟨q0.id⟩ 2#64) ⟨q1.id⟩
    let outP ← callW (← constW 5#64) ctrl ⟨q0.id⟩
    consReadW outP.toConsPtr
  else return (z, opIdx)

  let (clVal, clPc, clDepth, clFrame, clR6, clR7, clR8, clR9, clR10) ← sem_if isCallLddw then do
    let cx1 ← muxW isV2 src imm32u
    let cxReg ← muxW isV3 dst cx1
    sem_when isCallReg do
      requireLtW cxReg ten
    let cxTarget ← muxReg11W z regs cxReg
    let immTarget ← (pc1 +w imm64s)
    let callTarget ← muxW isCallReg cxTarget immTarget
    let tgtOrLo ← muxW isLddw imm32u callTarget
    let m1 ← muxW isCallImm one z
    let m3 ← muxW isCallReg three m1
    let mode ← muxW isSubExit two m3
    let q0 ← hashAllocW pc tgtOrLo callDepth frameHead
    let q1 ← hashAllocW sbfVer codeBase numSlots (regs.getD 10 z)
    let q2 ← hashAllocW (regs.getD 6 z) (regs.getD 7 z) (regs.getD 8 z) (regs.getD 9 z)
    requireEqW (← addKW ⟨q0.id⟩ 2#64) ⟨q1.id⟩
    requireEqW (← addKW ⟨q1.id⟩ 2#64) ⟨q2.id⟩
    let resPtr ← callW (← constW 3#64) mode ⟨q0.id⟩
    let (o0, o1, o2, _) ← hashReadW resPtr.toHashPtr
    let (lv, npc, nd, nf) ← hashReadW o0.toHashPtr
    let (nr6, nr7, nr8, nr9) ← hashReadW o1.toHashPtr
    let (nr10, _) ← consReadW o2.toConsPtr
    return (lv, npc, nd, nf, nr6, nr7, nr8, nr9, nr10)
  else
    return (z, pc1, callDepth, frameHead,
            regs.getD 6 z, regs.getD 7 z, regs.getD 8 z, regs.getD 9 z, regs.getD 10 z)

  let rv1 ← muxW isFastAlu fastAluVal z
  let rv2 ← muxW ms.isShiftEndian shiftEndVal rv1
  let rv3 ← muxW ms.isMulDiv mulDivVal rv2
  let rv4 ← muxW mc.isLdx memLoadVal rv3
  let rdVal ← muxW isLddw clVal rv4

  let isCallOrSubExit ← (isCallAny ||w isSubExit)
  let nextRegs ← (List.range 11).mapM fun i => do
    let rCur := regs.getD i z
    let kW ← constW (BitVec.ofNat 64 i)
    let hit ← (writesDst &&w (← (dst === kW)))
    let afterRd ← muxW hit rdVal rCur
    if i == 6 then muxW isCallOrSubExit clR6 afterRd
    else if i == 7 then muxW isCallOrSubExit clR7 afterRd
    else if i == 8 then muxW isCallOrSubExit clR8 afterRd
    else if i == 9 then muxW isCallOrSubExit clR9 afterRd
    else if i == 10 then muxW isCallOrSubExit clR10 afterRd
    else return afterRd

  let brTarget ← (pc1 +w off64s)
  let brNextPc ← muxW brTaken brTarget pc1
  let npc1 ← muxW isBranch brNextPc pc1
  let nextPc ← muxW isCallLddw clPc npc1
  let nextDepth ← muxW isCallLddw clDepth callDepth
  let nextFrame ← muxW isCallLddw clFrame frameHead
  let nextOpIdx ← muxW mc.isMem memNextOpIdx opIdx
  let step1 ← addKW stepIdx 1#64

  sem_if isTopExit then
    hashAllocW (regs.getD 0 z) step1 opIdx z
  else do
    let selfId ← constW 1#64
    let r ← callNextW selfId nextPc step1
      (nextRegs ++ [nextDepth, nextFrame, nextOpIdx, sbfVer, codeBase, numSlots,
                    tapeBase, roBase, roLen, pDict, pOps, nPacked, fuelBudget])
    return r.toHashPtr

/-- **`R_7`: `sbpf_code_hash` (`cost = 1`, `ncarry = 5`).**
Hashes all `numCodePairs` 2-slot cons cells of the sBPF bytecode text into `codeHash`. -/
def sbpfCodeHashProg : SemM (W .hashPtr) := do
  let idx ← arg0W
  let numPairs ← arg1W
  let codeBase ← carryInW 0
  let h0 ← carryInW 1; let h1 ← carryInW 2; let h2 ← carryInW 3; let h3 ← carryInW 4
  let one ← constW 1#64
  let selfId ← constW 7#64
  let cellPtr ← (codeBase +w idx)
  let (cw0, cw1) ← consReadW cellPtr.toConsPtr
  let nh ← hash8W h0 h1 h2 h3 cw0 cw1 idx one
  let idx1 ← addKW idx 1#64
  let more ← (idx1 <w numPairs)
  sem_if more then do
    let r ← callNextW selfId idx1 numPairs [codeBase, nh.1, nh.2.1, nh.2.2.1, nh.2.2.2]
    return r.toHashPtr
  else
    hashAllocW nh.1 nh.2.1 nh.2.2.1 nh.2.2.2

/-! ### `SP` Helpers for `R_6` (`GF(2^320)` Sparse-RAM Dictionary UFD) and `R_0` (`sbpf_shard_entry`) -/

def readCellsSP (en c n : Nat) : SP (List Nat) := do
  let mut out : List Nat := []
  for k in List.range n do
    let p ← SP.addK c (BitVec.ofNat 64 k)
    let (a, b) ← SP.consRead en p
    out := out ++ [a, b]
  return out

def neqWordsSP (xs ys : List Nat) : SP Nat := do
  let mut acc ← SP.const 0#64
  for (x, y) in xs.zip ys do
    let d ← SP.neZero (← SP.xor x y)
    acc ← SP.or acc d
  return acc

def orAllSP (xs : List Nat) : SP Nat := do
  let mut acc ← SP.const 0#64
  for x in xs do
    acc ← SP.or acc x
  return acc

def ts12SP (en w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : SP (List Nat) := do
  let (a0, a1, a2, a3) ← SP.hash64 en [w0, w1, w2, w3, w4, w5, w6, w7]
  return [a0, a1, a2, a3]

def packExt5SP (en : Nat) (ws : List Nat) : SP Nat := do
  let hp ← SP.hashAlloc en (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)
  SP.consAlloc en hp (ws.getD 4 0)

def unpackExt5SP (en cPtr : Nat) : SP (List Nat) := do
  let (hp, w4) ← SP.consRead en cPtr
  let (w0, w1, w2, w3) ← SP.hashRead en hp
  return [w0, w1, w2, w3, w4]

def extNonZeroMaskSP (e : Nat) : SP Nat := do
  let ws ← SP.extToWords e
  let o ← orAllSP ws
  SP.neZero o

def ramFactorSbpfSP (alpha alpha2 gamma addr val : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let t1 ← SP.extMul alpha (← SP.extFromWords [addr, z, z, z, z])
  let t2 ← SP.extMul alpha2 (← SP.extFromWords [val, z, z, z, z])
  SP.extLin 0 [(gamma, 0), (t1, 0), (t2, 0)]

def gigaSummary256SbpfSP (en sIdx eIdx : Nat) (preD postD : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let dr ← ts12SP en (preD.getD 0 z) (preD.getD 1 z) (preD.getD 2 z) (preD.getD 3 z)
    (postD.getD 0 z) (postD.getD 1 z) (postD.getD 2 z) (postD.getD 3 z)
  ts12SP en (← SP.const domGigaSummary) sIdx eIdx (dr.getD 0 z) (dr.getD 1 z) (dr.getD 2 z) (dr.getD 3 z) z

def drglinkCommit48SbpfSP (en schema : Nat) (payload salt : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let dA ← SP.const domDrgLinkA
  let dB ← SP.const domDrgLinkB
  let dA1 ← SP.const (domDrgLinkA ^^^ 1#64)
  let six ← SP.const 6#64
  let p0 := payload.getD 0 z; let p1 := payload.getD 1 z
  let p2 := payload.getD 2 z; let p3 := payload.getD 3 z
  let s0 := salt.getD 0 z; let s1 := salt.getD 1 z
  let s2 := salt.getD 2 z; let s3 := salt.getD 3 z
  let sh ← ts12SP en dA dB schema s0 s1 s2 s3 six
  let cLo ← ts12SP en (sh.getD 0 z) (sh.getD 1 z) (sh.getD 2 z) (sh.getD 3 z) p0 p1 p2 p3
  let x0 ← SP.xor p0 s0; let x1 ← SP.xor p1 s1
  let x2 ← SP.xor p2 s2; let x3 ← SP.xor p3 s3
  let cHi ← ts12SP en dA1 schema x0 x1 x2 x3 (cLo.getD 0 z) (cLo.getD 1 z)
  return cLo ++ (cHi.take 2)

/-- **`R_6`: `sbpf_ram_dict_row` (`cost = 1`, `ncarry = 23`).** -/
def sbpfRamDictRowSrc : SemSrc := SP.regionC 6 "sbpf_ram_dict_row" 1 23 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 6#64
  let idx ← SP.arg0
  let nDict ← SP.arg1
  let prevAddr ← SP.carryIn 0
  let preDig ← (List.range 4).mapM fun k => SP.carryIn (1 + k)
  let postDig ← (List.range 4).mapM fun k => SP.carryIn (5 + k)
  let preProdW ← (List.range 5).mapM fun k => SP.carryIn (9 + k)
  let postProdW ← (List.range 5).mapM fun k => SP.carryIn (14 + k)
  let pDict ← SP.carryIn 19
  let pChalCell ← SP.carryIn 20
  let pOps ← SP.carryIn 21
  let nOps ← SP.carryIn 22

  let sw ← readCellsSP one (← SP.add pDict (← SP.shl idx 1)) 2
  let addr := sw.getD 0 z
  let preV := sw.getD 1 z
  let postV := sw.getD 2 z
  let firstIdx := sw.getD 3 z
  let badOrder ← SP.and (← SP.neZero idx) (← SP.isZero (← SP.ltu prevAddr addr))
  let firstOk ← SP.ltu firstIdx nOps
  let fop ← readCellsSP firstOk (← SP.add pOps (← SP.shl firstIdx 2)) 4
  let badFirstOp ← SP.or (← SP.isZero firstOk) (← neqWordsSP [fop.getD 1 z, fop.getD 5 z] [idx, z])
  SP.trapIf (← SP.or badOrder badFirstOp)

  let cw ← readCellsSP one pChalCell 5
  let alpha ← SP.extFromWords (cw.take 5)
  let gamma ← SP.extFromWords ((cw.drop 5).take 5)
  let alpha2 ← SP.extMul alpha alpha
  let nPreP ← SP.extToWords (← SP.extMul (← SP.extFromWords preProdW) (← ramFactorSbpfSP alpha alpha2 gamma addr preV))
  let nPostP ← SP.extToWords (← SP.extMul (← SP.extFromWords postProdW) (← ramFactorSbpfSP alpha alpha2 gamma addr postV))
  let nPreD ← ts12SP one (preDig.getD 0 z) (preDig.getD 1 z) (preDig.getD 2 z) (preDig.getD 3 z) addr preV idx one
  let nPostD ← ts12SP one (postDig.getD 0 z) (postDig.getD 1 z) (postDig.getD 2 z) (postDig.getD 3 z) addr postV idx (← SP.const 2#64)

  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 nDict
  let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 nDict ([addr] ++ nPreD ++ nPostD ++ nPreP ++ nPostP ++ [pDict, pChalCell, pOps, nOps])
  let pD ← SP.consAlloc fin (← SP.hashAlloc fin (nPreD.getD 0 z) (nPreD.getD 1 z) (nPreD.getD 2 z) (nPreD.getD 3 z))
    (← SP.hashAlloc fin (nPostD.getD 0 z) (nPostD.getD 1 z) (nPostD.getD 2 z) (nPostD.getD 3 z))
  let pP ← SP.consAlloc fin (← packExt5SP fin nPreP) (← packExt5SP fin nPostP)
  SP.mux more r (← SP.consAlloc fin pD pP)

/-- The end of the entry region: the boundary accumulator over the dictionary's products, the bus
commitment, and the settled root over every public word. -/
def settleSP (one z shardIdx sbfVer nDict pChal pAcc exitCode cuUsed hasDict topPtr : Nat)
    (progDig initRegsDig salt claimedBus48 : List Nat) : SP Nat := do
  let (pD, pP) ← SP.consRead hasDict topPtr
  let (pPrD, pPoD) ← SP.consRead hasDict pD
  let (pPrP, pPoP) ← SP.consRead hasDict pP
  let (prd0, prd1, prd2, prd3) ← SP.hashRead hasDict pPrD
  let (pod0, pod1, pod2, pod3) ← SP.hashRead hasDict pPoD
  let preD ← [prd0, prd1, prd2, prd3].mapM fun w => SP.mux hasDict w z
  let postD ← [pod0, pod1, pod2, pod3].mapM fun w => SP.mux hasDict w z

  let fsOut ← SP.perm ([shardIdx, nDict] ++ progDig ++ initRegsDig ++ preD ++ postD ++
    [← SP.const 0x1F#64, ← SP.const 0x8000000000000000#64] ++ List.replicate 5 z)
  let chalW ← readCellsSP hasDict pChal 5
  let rawPrePW ← unpackExt5SP hasDict pPrP
  let rawPostPW ← unpackExt5SP hasDict pPoP
  let safePrePW := [← SP.mux hasDict (rawPrePW.getD 0 z) one,
                    ← SP.mux hasDict (rawPrePW.getD 1 z) z,
                    ← SP.mux hasDict (rawPrePW.getD 2 z) z,
                    ← SP.mux hasDict (rawPrePW.getD 3 z) z,
                    ← SP.mux hasDict (rawPrePW.getD 4 z) z]
  let safePostPW := [← SP.mux hasDict (rawPostPW.getD 0 z) one,
                     ← SP.mux hasDict (rawPostPW.getD 1 z) z,
                     ← SP.mux hasDict (rawPostPW.getD 2 z) z,
                     ← SP.mux hasDict (rawPostPW.getD 3 z) z,
                     ← SP.mux hasDict (rawPostPW.getD 4 z) z]
  let preP ← SP.extFromWords safePrePW
  let postP ← SP.extFromWords safePostPW
  let rawAccW ← readCellsSP hasDict pAcc 3
  let safeAccW := [← SP.mux hasDict (rawAccW.getD 0 z) one,
                   ← SP.mux hasDict (rawAccW.getD 1 z) z,
                   ← SP.mux hasDict (rawAccW.getD 2 z) z,
                   ← SP.mux hasDict (rawAccW.getD 3 z) z,
                   ← SP.mux hasDict (rawAccW.getD 4 z) z]
  let accE ← SP.extFromWords safeAccW
  SP.trapIf (← SP.and hasDict (← orAllSP [
    ← neqWordsSP chalW (fsOut.take 10),
    ← SP.isZero (← extNonZeroMaskSP preP),
    ← extNonZeroMaskSP (← SP.extAdd (← SP.extMul accE preP) postP)]))

  let sum256 ← gigaSummary256SbpfSP one shardIdx (← SP.addK shardIdx 1#64) preD postD
  let bus48 ← drglinkCommit48SbpfSP one (← SP.const schemaGigaRamBus) sum256 salt
  SP.trapIf (← neqWordsSP claimedBus48 bus48)

  let progRegsH ← ts12SP one (progDig.getD 0 z) (progDig.getD 1 z) (progDig.getD 2 z) (progDig.getD 3 z)
    (initRegsDig.getD 0 z) (initRegsDig.getD 1 z) (initRegsDig.getD 2 z) (initRegsDig.getD 3 z)
  let ramH ← ts12SP one (preD.getD 0 z) (preD.getD 1 z) (preD.getD 2 z) (preD.getD 3 z)
    (postD.getD 0 z) (postD.getD 1 z) (postD.getD 2 z) (postD.getD 3 z)
  let leftH ← ts12SP one (progRegsH.getD 0 z) (progRegsH.getD 1 z) (progRegsH.getD 2 z) (progRegsH.getD 3 z)
    (ramH.getD 0 z) (ramH.getD 1 z) (ramH.getD 2 z) (ramH.getD 3 z)
  let metaBusLo ← ts12SP one (← SP.const domSbpfSettled) sbfVer exitCode cuUsed
    (bus48.getD 0 z) (bus48.getD 1 z) (bus48.getD 2 z) (bus48.getD 3 z)
  let metaBusHi ← ts12SP one (← SP.const (domSbpfSettled ^^^ 1#64)) (bus48.getD 4 z) (bus48.getD 5 z) z
    (metaBusLo.getD 0 z) (metaBusLo.getD 1 z) (metaBusLo.getD 2 z) (metaBusLo.getD 3 z)
  let stH ← ts12SP one (leftH.getD 0 z) (leftH.getD 1 z) (leftH.getD 2 z) (leftH.getD 3 z)
    (metaBusHi.getD 0 z) (metaBusHi.getD 1 z) (metaBusHi.getD 2 z) (metaBusHi.getD 3 z)
  SP.hashAlloc one (stH.getD 0 z) (stH.getD 1 z) (stH.getD 2 z) (stH.getD 3 z)

/-- **`R_0`: `sbpf_shard_entry` (`cost = 3`).** -/
def sbpfShardEntrySrc : SemSrc := SP.region 0 "sbpf_shard_entry" 3 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let four ← SP.const 4#64
  let h0 ← readCellsSP one z 4
  let shardIdx := h0.getD 0 z
  let sbfVer := h0.getD 1 z
  let entryPc := h0.getD 2 z
  let numSlots := h0.getD 3 z
  let codeBase := h0.getD 4 z
  let roBase := h0.getD 5 z
  let roLen := h0.getD 6 z
  let tapeBase := h0.getD 7 z

  let initRegs1_10 ← readCellsSP one (← SP.const 4#64) 5
  let h9 ← readCellsSP one (← SP.const 9#64) 4
  let nDict := h9.getD 0 z
  let pDict := h9.getD 1 z
  let nOps := h9.getD 2 z
  let pOps := h9.getD 3 z
  let pChal := h9.getD 4 z
  let pAcc := h9.getD 5 z
  let fuelBudget := h9.getD 6 z

  let salt ← readCellsSP one (← SP.const 13#64) 2
  let claimedBus48 ← readCellsSP one (← SP.const 15#64) 3
  let lay ← readCellsSP one (← SP.const sbpfCfgCell) 3
  let textVaddr := lay.getD 0 z
  let roVaddr := lay.getD 1 z
  let gaps := lay.getD 2 z
  let stackLen := lay.getD 3 z
  let heapLen := lay.getD 4 z
  let inputLen := lay.getD 5 z

  -- Sizes fit their windows, a gapped stack is whole frames within half a window, and the
  -- read-only data ends below the stack.
  let two ← SP.const 2#64
  let two32 ← SP.const 0x1_0000_0000#64
  let cap32 ← SP.const 0x1_0000_0001#64
  let cap31 ← SP.const 0x8000_0001#64
  let cap33 ← SP.const 0x2_0000_0001#64
  let gapsBit ← SP.bit0 gaps
  let stackCap ← SP.mux gapsBit cap31 cap32
  SP.trapIf (← orAllSP [
    ← SP.isZero (← SP.ltu sbfVer four),
    ← SP.isZero (← SP.ltu z numSlots),
    ← SP.isZero (← SP.ltu entryPc numSlots),
    ← SP.isZero (← SP.ltu numSlots two32),
    ← SP.isZero (← SP.ltu nDict two32),
    ← SP.isZero (← SP.ltu nOps two32),
    -- The memory region reads a record as a hash record (cells `p`, `p ^ 1`), the dictionary
    -- region as consecutive cells: the two are the same cells where the lists start on an even cell.
    ← SP.bit0 (← SP.or pDict pOps),
    ← SP.isZero (← SP.ltu gaps two),
    ← SP.isZero (← SP.ltu stackLen stackCap),
    ← SP.and gapsBit (← SP.neZero (← SP.and stackLen (← SP.const 4095#64))),
    ← SP.isZero (← SP.ltu heapLen cap32),
    ← SP.isZero (← SP.ltu inputLen cap32),
    ← SP.isZero (← SP.ltu roVaddr cap33),
    ← SP.isZero (← SP.ltu roLen cap33),
    ← SP.isZero (← SP.ltu (← SP.add roVaddr roLen) cap33)])

  -- The read-only data's cells follow the code's, and one hash chain covers both.
  let codePairs ← SP.shr (← SP.addK numSlots 1#64) 1
  let roPairs ← SP.shr (← SP.addK roLen 15#64) 4
  SP.trapIf (← neqWordsSP [roBase] [← SP.add codeBase codePairs])
  let numPairs ← SP.add codePairs roPairs
  let pSeed ← ts12SP one (← SP.const domSbpfProg) sbfVer numSlots entryPc roLen textVaddr roVaddr gaps
  let codeDigPtr ← SP.callRow0 one 7 z numPairs [codeBase, pSeed.getD 0 z, pSeed.getD 1 z, pSeed.getD 2 z, pSeed.getD 3 z]
  let (cd0, cd1, cd2, cd3) ← SP.hashRead one codeDigPtr
  let progDig := [cd0, cd1, cd2, cd3]

  let rH0 ← ts12SP one (← SP.const domSbpfRegs)
    (initRegs1_10.getD 0 z) (initRegs1_10.getD 1 z) (initRegs1_10.getD 2 z)
    (initRegs1_10.getD 3 z) (initRegs1_10.getD 4 z) (initRegs1_10.getD 5 z) (initRegs1_10.getD 6 z)
  let rH1 ← ts12SP one (rH0.getD 0 z) (rH0.getD 1 z) (rH0.getD 2 z) (rH0.getD 3 z)
    (initRegs1_10.getD 7 z) (initRegs1_10.getD 8 z) (initRegs1_10.getD 9 z) z
  let initRegsDig ← ts12SP one (rH1.getD 0 z) (rH1.getD 1 z) (rH1.getD 2 z) (rH1.getD 3 z)
    stackLen heapLen inputLen z

  let nPacked ← SP.or nDict (← SP.shl nOps 32)
  let initRegs11 := [z] ++ (List.range 10).map (fun i => initRegs1_10.getD i z)
  let stepOutPtr ← SP.callRow0 one 1 entryPc z
    (initRegs11 ++ [z, z, z, sbfVer, codeBase, numSlots, tapeBase, roBase, roLen, pDict, pOps, nPacked, fuelBudget])
  let (exitCode, cuUsed, finalOpIdx, _) ← SP.hashRead one stepOutPtr

  SP.trapIf (← orAllSP [
    ← neqWordsSP [finalOpIdx] [nOps],
    ← SP.ltu fuelBudget cuUsed])

  let hasDict ← SP.neZero nDict
  let hasOps ← SP.neZero nOps
  SP.trapIf (← neqWordsSP [hasDict] [hasOps])

  let topPtr ← SP.callC hasDict (← SP.const 6#64) z nDict
    ([z] ++ List.replicate 8 z ++ [one, z, z, z, z, one, z, z, z, z, pDict, pChal, pOps, nOps])
  settleSP one z shardIdx sbfVer nDict pChal pAcc exitCode cuUsed hasDict topPtr progDig initRegsDig salt claimedBus48

/-! ## 4. Complete 8-Region `SemBook` (`sbpfZkExecBook`) & Lifted `WPRG` Settlement Kernel -/

def sbpfStepSrc        : SemSrc := SemM.regionC 1 "sbpf_step"         2 24 sbpfStepProg
def sbpfShiftEndianSrc : SemSrc := SemM.region  2 "sbpf_shift_endian" 1    sbpfShiftEndianProg
def sbpfCallLddwSrc    : SemSrc := SemM.region  3 "sbpf_call_lddw"    1    sbpfCallLddwProg
def sbpfMulDivSrc      : SemSrc := SemM.region  4 "sbpf_mul_div"      1    sbpfMulDivProg
def sbpfMemLdStSrc     : SemSrc := SemM.region  5 "sbpf_mem_ld_st"    1    sbpfMemLdStProg
def sbpfCodeHashSrc    : SemSrc := SemM.regionC 7 "sbpf_code_hash"    1 5  sbpfCodeHashProg

/-- Canonical 8-region `SemBook` emitted to `panzk/crates/panzk-zkvm/artifacts/sbpf/sbpf_zk_exec.sembook`. -/
def sbpfZkExecBook : SemBook :=
  { name     := "sbpf_zk_exec"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs     := [ sbpfShardEntrySrc
                , sbpfStepSrc
                , sbpfShiftEndianSrc
                , sbpfCallLddwSrc
                , sbpfMulDivSrc
                , sbpfMemLdStSrc
                , sbpfRamDictRowSrc
                , sbpfCodeHashSrc ] }

/-- Structural & active row-0 anchor verification for `sbpfZkExecBook` (`R_0` unconditionally
anchors both `R_1` `sbpf_step` and `R_7` `sbpf_code_hash` at physical row `0`). -/
theorem sbpfZkExecBook_anchors_ok :
    checkBookCosts sbpfZkExecBook = true ∧
    checkUniqueRegionIds sbpfZkExecBook = true ∧
    chainedRegions sbpfZkExecBook = [] ∧
    activelyRow0Anchored sbpfZkExecBook 0 1 = true ∧
    activelyRow0Anchored sbpfZkExecBook 0 7 = true := by
  have ⟨hCh, _⟩ := PanZk.Zkvm.SemBookLookFree.chainedRegions_nil_of_noLook sbpfZkExecBook
    (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, hCh, by decide +kernel, by decide +kernel⟩

/-- **Lifted Basic-Block `sBPF` Token-2022 / DeFi Settlement Region (`0` `mulRows`, pure 64-bit `WPRG` v1).** -/
def sbpfLiftedSettlementProg : SemM (W .u64) := do
  let expectedDigestLo ← arg0W
  let expectedDigestHi ← arg1W
  let srcPre       ← carryInW 0
  let srcPost      ← carryInW 1
  let dstPre       ← carryInW 2
  let dstPost      ← carryInW 3
  let feeVaultPre  ← carryInW 4
  let feeVaultPost ← carryInW 5
  let grossAmt     ← carryInW 6
  let netAmt       ← carryInW 7
  let feeAmt       ← carryInW 8
  let maxFee       ← carryInW 9
  let minNetOut    ← carryInW 10
  let authOk       ← carryInW 11
  let one ← constW 1#64
  requireEqW authOk one
  requireLeW feeAmt maxFee
  requireLeW minNetOut netAmt
  requireLeW grossAmt srcPre
  requireEqW (← (srcPre -w grossAmt)) srcPost
  let splitSum ← (netAmt +w feeAmt)
  requireLeW netAmt splitSum
  requireEqW splitSum grossAmt
  let newDst ← (dstPre +w netAmt)
  requireLeW dstPre newDst
  requireEqW newDst dstPost
  let newVault ← (feeVaultPre +w feeAmt)
  requireLeW feeVaultPre newVault
  requireEqW newVault feeVaultPost
  let s1 ← shlW srcPost 1
  let s2 ← shlW dstPre 2
  let s3 ← shlW dstPost 3
  let x1 ← (srcPre ^w s1)
  let x2 ← (x1 ^w s2)
  let foldLo ← (x2 ^w s3)
  let v1 ← shlW feeVaultPost 1
  let v2 ← shlW grossAmt 2
  let v3 ← shlW feeAmt 3
  let y1 ← (feeVaultPre ^w v1)
  let y2 ← (y1 ^w v2)
  let foldHi ← (y2 ^w v3)
  requireEqW foldLo expectedDigestLo
  requireEqW foldHi expectedDigestHi
  return netAmt

def sbpfLiftedSettlementSrc : SemSrc :=
  SemM.regionC 0 "sbpf_lifted_token_settlement" 1 12 sbpfLiftedSettlementProg

def sbpfLiftedSettlementCircuit : WordCircuit :=
  (SemReg.compile sbpfLiftedSettlementSrc).circuit

/-- Emit `sbpf_zk_exec.sembook` and `sbpf_lifted_token_settlement.wprog`. -/
def emitSbpfZkExecArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let semBytes := encodeSemBook sbpfZkExecBook
  let semPath := s!"{outDir}/sbpf_zk_exec.sembook"
  IO.FS.writeBinFile semPath semBytes
  let dg := PanZk.Zkvm.SemVmBookDigest.bookDigest sbpfZkExecBook
  let dgHex := String.join (dg.map PanZk.Zkvm.SemVmBookDigest.hexByte)
  for r in sbpfZkExecBook.regions do
    IO.println s!"sbpf_zk_exec R_{r.src.regionId} ({r.src.name}): words={r.circuit.numWords} andRows={r.circuit.andRows.length} muls={r.circuit.mulRows.length} effects={r.effects.length}"
  let wc := sbpfLiftedSettlementCircuit
  let wprgBytes := encodeWordCircuitWprg wc
  let wprgPath := s!"{outDir}/sbpf_lifted_token_settlement.wprog"
  IO.FS.writeBinFile wprgPath wprgBytes
  IO.println s!"EMITTED {semPath} (bytes={semBytes.size}, digest={dgHex})"
  IO.println s!"EMITTED {wprgPath} (words={wc.numWords}, inputs={wc.inputWords}, outOff={wc.outputOffset}, outs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, bytes={wprgBytes.size})"

end PanZk.Zkvm.SbpfZkExec

#assert_std_axioms
  PanZk.Zkvm.SbpfZkExec.sbpfSettledRoot_inj
  PanZk.Zkvm.SbpfZkExec.sbpfZkExecBook_anchors_ok
