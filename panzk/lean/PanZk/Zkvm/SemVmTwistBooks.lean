-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmTwist

/-! # `PanZk.Zkvm.SemVmTwistBooks` — authoring memory ports, their shape, and two books

* `TwistLayout`: where a region's cells go. The cells of a port are one aligned block of
  `4 * slots` words set aside at the start of the region (`SOp.reserve`), slot `s` at
  `base + 4 s`; `L.rd` / `L.wr` are the read and the write of a slot, `L.read` a read that writes
  back what it read, `L.pad` the disabled access of an unused slot.
* `twistShapeOk`: the shape `sem_vm` requires of a region on load, as one decidable check: the
  accesses are bracketed (`SemVmTwist.twistWF`), every port's digits are one-hot digits whose
  stored indicators fit a word, and every port's cells in program order are one block
  `base, base + 4, ..` of a power of two of slots (at least two), `base` a multiple of its size.
  The Twist argument reads the block as its cycle table, slot after slot, so with this shape its
  cycles are `SemVmTwist.tableOps`.
* `twistVmBook`: a register-and-memory machine. Region 1 is a chain; each lane draws its operand
  registers from a carried xorshift word, reads `r[src]`, updates `r[dst] += r[src] + seed` in one
  access, and updates `mem[(r[src] ^ r[dst]) mod 1024] += r[dst]'` in one access, with a carried
  checksum. Sixteen registers are port `0`, the 1024 words port `1`.
* `twistVmMuxBook`: the same machine with the sixteen registers carried from lane to lane and
  selected by mux trees (the form `SbpfZkExec`'s `muxReg11W` has); its memory is the same port.
  The two books return the same word on the same inputs. -/

namespace PanZk.Zkvm.SemVmTwistBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmTwist

set_option autoImplicit false

/-! ## 1. Layout -/

/-- A region's memory layout: its carried-input count and its ports, each with its slot count
(a power of two, at least 2). -/
structure TwistLayout where
  ncarry : Nat
  ports : List (TwistPort × Nat)
  deriving Repr

/-- The least multiple of `a` that is at least `n`. -/
def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- Each port's block base, and the first word past the blocks. The first free word of a region
is `7 + ncarry` (`SemReg.initSt`). -/
def TwistLayout.place (L : TwistLayout) : List Nat × Nat :=
  L.ports.foldl (fun (acc : List Nat × Nat) ps =>
    let b := alignUp acc.2 (4 * ps.2)
    (acc.1 ++ [b], b + 4 * ps.2)) ([], 7 + L.ncarry)

/-- The cell of slot `slot` of the `i`-th port. -/
def TwistLayout.cell (L : TwistLayout) (i slot : Nat) : Nat := L.place.1.getD i 0 + 4 * slot

def TwistLayout.port (L : TwistLayout) (i : Nat) : TwistPort := (L.ports.getD i (⟨0, []⟩, 0)).1

/-- Set the blocks aside: the first operation of the region. -/
def TwistLayout.begin (L : TwistLayout) : SP Unit := do
  let _ ← SP.emit (.reserve (L.place.2 - (7 + L.ncarry)))

/-- The read of slot `slot` of port `i` under `c` at `addr`: the word read. -/
def TwistLayout.rd (L : TwistLayout) (i slot c addr : Nat) : SP Nat :=
  SP.emit (.twistRd (L.port i) (L.cell i slot) c addr)

/-- The write of slot `slot` of port `i`. -/
def TwistLayout.wr (L : TwistLayout) (i slot v : Nat) : SP Unit := do
  let _ ← SP.emit (.twistWr (L.cell i slot) v)

/-- A read: the access writes back the word it read. -/
def TwistLayout.read (L : TwistLayout) (i slot c addr : Nat) : SP Nat := do
  let rv ← L.rd i slot c addr
  L.wr i slot rv
  pure rv

/-- A write: the word that was there. -/
def TwistLayout.write (L : TwistLayout) (i slot c addr v : Nat) : SP Nat := do
  let old ← L.rd i slot c addr
  L.wr i slot v
  pure old

/-- The disabled access of an unused slot. -/
def TwistLayout.pad (L : TwistLayout) (i slot : Nat) : SP Unit := do
  let z ← SP.const 0#64
  let rv ← L.rd i slot z z
  L.wr i slot rv

/-! ## 2. The shape `sem_vm` loads -/

/-- The ports of a region with their cells in program order, ports in order of first use. -/
def portsOf (effs : List Effect) : List (TwistPort × List Nat) :=
  let ps := effs.foldl (fun (acc : List TwistPort) e => match e with
    | .twistRd p _ _ _ => if acc.contains p then acc else acc ++ [p]
    | _ => acc) []
  ps.map fun p => (p, portCells p effs)

def isPow2 (n : Nat) : Bool := n != 0 && (n &&& (n - 1)) == 0

/-- A port's digits: at least one, each at least two bits wide, their stored indicators within
one word, and addresses within the gated address word. -/
def digitsOk (p : TwistPort) : Bool :=
  p.digits != [] && p.digits.all (2 ≤ ·) && (p.digits.map (2 ^ · - 1)).sum ≤ 64 && p.logK ≤ 63

/-- A port's cells are one block: `base, base + 4, ..`, a power of two of them (at least two),
`base` a multiple of the block's size. -/
def blockOk (cells : List Nat) : Bool :=
  let n := cells.length
  2 ≤ n && isPow2 n &&
    match cells with
    | [] => false
    | b :: _ => b % (4 * n) == 0 && cells == (List.range n).map (b + 4 * ·)

/-- **The shape of a region's memory accesses**, checked by the emitter and by `sem_vm` on load. -/
def twistShapeOk (effs : List Effect) : Bool :=
  twistWF effs &&
    (portsOf effs).all (fun pc => digitsOk pc.1 && blockOk pc.2) &&
    ((portsOf effs).map (·.1.id)).Nodup &&
    ((portsOf effs).flatMap (·.2)).Nodup

/-! ## 3. The machine with memory ports -/

/-- Sixteen registers. -/
def twRegs : TwistPort := ⟨0, [5]⟩

/-- 1024 words of memory. -/
def twRam : TwistPort := ⟨1, [4, 4, 3]⟩

def twistVmLayout : TwistLayout := { ncarry := 1, ports := [(twRegs, 2), (twRam, 2)] }

/-- Region 0: `n ≥ 1` steps of the machine from the seed `arg0`; the checksum. -/
def twistVmMain (chain : Nat) (carry0 : Nat) : SemSrc := SP.region 0 "twist_vm_main" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let seed ← SP.arg0
  let n ← SP.arg1
  let nZero ← SP.isZero n
  SP.trapIf nZero
  let n1 ← SP.subK n 1#64
  SP.callRow0 one chain seed n1 (List.replicate carry0 z)

/-- The xorshift step of the carried seed, and the two register indices it names. -/
def vmDecode (seed : Nat) : SP (Nat × Nat × Nat) := do
  let t1 ← SP.shl seed 13
  let x1 ← SP.xor seed t1
  let t2 ← SP.shr x1 7
  let x2 ← SP.xor x1 t2
  let t3 ← SP.shl x2 17
  let seed1 ← SP.xor x2 t3
  let m15 ← SP.const 15#64
  let dst ← SP.and seed m15
  let s4 ← SP.shr seed 4
  let src ← SP.and s4 m15
  pure (seed1, dst, src)

/-- Region 1: one step. `arg0` is the seed, `arg1` the steps left after this one, the carried
word the checksum. -/
def twistVmStep : SemSrc := SP.regionC 1 "twist_vm_step" 1 1 do
  let L := twistVmLayout
  L.begin
  let one ← SP.const 1#64
  let selfId ← SP.const 1#64
  let seed ← SP.arg0
  let rem ← SP.arg1
  let acc ← SP.carryIn 0
  let (seed1, dst, src) ← vmDecode seed
  let a ← L.read 0 0 one src
  let b ← L.rd 0 1 one dst
  let s ← SP.add a b
  let new ← SP.add s seed
  L.wr 0 1 new
  let addr ← SP.xor a b
  let old ← L.rd 1 0 one addr
  let mnew ← SP.add old new
  L.wr 1 0 mnew
  L.pad 1 1
  let acc1 ← SP.xor acc mnew
  let more ← SP.neZero rem
  let rem1 ← SP.subK rem 1#64
  let r ← SP.callNext more selfId seed1 rem1 [acc1]
  SP.mux more r acc1

def twistVmBook : SemBook :=
  { name := "twist_vm", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [twistVmMain 1 1, twistVmStep] }

/-! ## 4. The same machine with carried registers and mux trees -/

def twistVmMuxLayout : TwistLayout := { ncarry := 17, ports := [(twRam, 2)] }

/-- The masks of the four low bits of `idx`. -/
def idxBits (idx : Nat) : SP (List Nat) := do
  let b0 ← SP.bit0 idx
  let s1 ← SP.shr idx 1
  let b1 ← SP.bit0 s1
  let s2 ← SP.shr idx 2
  let b2 ← SP.bit0 s2
  let s3 ← SP.shr idx 3
  let b3 ← SP.bit0 s3
  pure [b0, b1, b2, b3]

/-- One level of a mux tree: neighbours selected by `m`. -/
def muxLevel (m : Nat) : List Nat → SP (List Nat)
  | f :: t :: rest => do
    let x ← SP.mux m t f
    let xs ← muxLevel m rest
    pure (x :: xs)
  | xs => pure xs

/-- `regs[idx]` for sixteen values: a tree of fifteen muxes on the bits of `idx`. -/
def muxReg16 (bits regs : List Nat) : SP Nat := do
  let l1 ← muxLevel (bits.getD 0 0) regs
  let l2 ← muxLevel (bits.getD 1 0) l1
  let l3 ← muxLevel (bits.getD 2 0) l2
  let l4 ← muxLevel (bits.getD 3 0) l3
  pure (l4.getD 0 0)

/-- The registers after `regs[dst] := new`: per register an equality test and a mux. -/
def storeReg16 (dst new : Nat) : Nat → List Nat → SP (List Nat)
  | _, [] => pure []
  | i, r :: rest => do
    let k ← SP.const (BitVec.ofNat 64 i)
    let hit ← SP.eq dst k
    let r1 ← SP.mux hit new r
    let rs ← storeReg16 dst new (i + 1) rest
    pure (r1 :: rs)

/-- Region 1 of the mux book: the step of `twistVmStep`, registers in the carried words `1..16`. -/
def twistVmMuxStep : SemSrc := SP.regionC 1 "twist_vm_mux_step" 1 17 do
  let L := twistVmMuxLayout
  L.begin
  let one ← SP.const 1#64
  let selfId ← SP.const 1#64
  let seed ← SP.arg0
  let rem ← SP.arg1
  let acc ← SP.carryIn 0
  let regs := (List.range 16).map (3 + ·)
  let (seed1, dst, src) ← vmDecode seed
  let sb ← idxBits src
  let db ← idxBits dst
  let a ← muxReg16 sb regs
  let b ← muxReg16 db regs
  let s ← SP.add a b
  let new ← SP.add s seed
  let regs1 ← storeReg16 dst new 0 regs
  let addr ← SP.xor a b
  let old ← L.rd 0 0 one addr
  let mnew ← SP.add old new
  L.wr 0 0 mnew
  L.pad 0 1
  let acc1 ← SP.xor acc mnew
  let more ← SP.neZero rem
  let rem1 ← SP.subK rem 1#64
  let r ← SP.callNext more selfId seed1 rem1 (acc1 :: regs1)
  SP.mux more r acc1

def twistVmMuxBook : SemBook :=
  { name := "twist_vm_mux", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [twistVmMain 1 17, twistVmMuxStep] }

/-- The books this module emits (`semvm-twist-emit`). -/
def books : List (String × SemBook) :=
  [("twist_vm.sembook", twistVmBook), ("twist_vm_mux.sembook", twistVmMuxBook)]

/-! ## 5. The books have the shape, and their lanes run their memories -/

theorem twistVmStep_shape : twistShapeOk (compile twistVmStep).effects = true := by decide +kernel

theorem twistVmMuxStep_shape : twistShapeOk (compile twistVmMuxStep).effects = true := by decide +kernel

theorem twistVmStep_wf : twistWF (compile twistVmStep).effects = true := by
  have h := twistVmStep_shape
  simp only [twistShapeOk, Bool.and_eq_true] at h
  exact h.1.1.1

/-- **The machine's registers and memory.** For a table of enabled lanes of `twist_vm_step`, each
satisfying its circuit, with the Twist argument holding of both ports' cells: the source program's
own logs run the sixteen registers from zero and the 1024 words from zero, lane after lane. -/
theorem twistVm_sound (ws : List (Nat → BitVec 64))
    (hsat : ∀ w ∈ ws, (compile twistVmStep).circuit.Sat w ∧ (compile twistVmStep).FieldSat w ∧
      w wEn = BitVec.allOnes 64)
    (hRegs : TwistFact twRegs twistVmStep ws) (hRam : TwistFact twRam twistVmStep ws) :
    (∃ R, EvalRun twRegs twistVmStep zeroMem ws R) ∧ (∃ M, EvalRun twRam twistVmStep zeroMem ws M) := by
  obtain ⟨R, hR, _⟩ := twist_table_evalSrc twRegs (by decide) twistVmStep (by decide) (by decide) ws hsat
    twistVmStep_wf hRegs
  obtain ⟨M, hM, _⟩ := twist_table_evalSrc twRam (by decide) twistVmStep (by decide) (by decide) ws hsat
    twistVmStep_wf hRam
  exact ⟨⟨R, hR⟩, ⟨M, hM⟩⟩

end PanZk.Zkvm.SemVmTwistBooks

#assert_std_axioms PanZk.Zkvm.SemVmTwistBooks.twistVmStep_shape
#assert_std_axioms PanZk.Zkvm.SemVmTwistBooks.twistVm_sound
