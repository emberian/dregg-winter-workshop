-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.FastRun
import Dreggference.Evm.Dsl

/-!
# Gas of a call tree under Jaune, every frame's checks taken on their passing side

`run world top calldata gas` executes the code at `top` with Jaune's own step function
(`FastRun.stepWith` with one jump-destination table per frame, equal to `Jaune.step` by
`FastRun.stepWith_eq`), and every child frame the same way, recording for each frame the gas it
used inclusive of its children: what a `callTracer` reports as a call's `gasUsed`.

One step is not Jaune's: at a `JUMPI` whose two successors are a straight run to `REVERT` and
something else, the condition word on the stack is replaced by the value that takes the other
successor (`passing`). `JUMPI` charges `Gas.high` and pops both words whatever the condition is,
so the step costs what Jaune charges. The run then has the gas of a run on calldata whose checked
values agree; this equality holds when no other instruction's gas depends on those values,
which the caller states and checks per module (`OpeningGas`: equal gas on independent random
fills, and genuine passing inputs where the module allows them). Each frame reports how many
checks were taken on their passing side against the value they read (`flipped`), so a run whose
input fails a shape check (a size, a range) shows up as an unexpected flip rather than as a
silently wrong count.
-/

namespace Dreggference.Evm.Cost.GasRun
open Jaune

/-- Straight-line code from `pc` reaches `REVERT` before any jump, stop, return or invalid
opcode (64 instructions at most). -/
def revertsAt (code : ByteArray) (pc0 : Nat) : Bool := Id.run do
  let mut pc := pc0
  for _ in [0:64] do
    if h : pc < code.size then
      let op := code[pc]
      if op == 0xfd then return true
      if op == 0x56 || op == 0x57 || op == 0x00 || op == 0xf3 || op == 0xfe then return false
      pc := if 0x60 ≤ op && op ≤ 0x7f then pc + (op - 0x5f).toNat + 1 else pc + 1
    else return false
  return false

/-- At a `JUMPI` with exactly one reverting successor, the frame with the condition that takes
the other one, and whether that changed which successor is taken. -/
def passing (r : Frame.Running) : Frame.Running × Bool :=
  match r.getOp with
  | some (.jump .jumpi) =>
    match r.state.machine.stack with
    | dest :: cond :: rest =>
      let code := r.context.code
      let toDest := revertsAt code dest.toNat
      let fall := revertsAt code (r.pc + 1)
      let set (v : U256) : Frame.Running :=
        { r with state := { r.state with machine := { r.state.machine with stack := dest :: v :: rest } } }
      if toDest && !fall && cond != 0 then (set 0, true)
      else if fall && !toDest && cond == 0 then (set 1, true)
      else (r, false)
    | _ => (r, false)
  | _ => (r, false)

/-- One frame of the call tree: its code address, depth, inclusive gas, how many checks were
taken on their passing side against the value read, and its instruction count. -/
structure FrameGas where
  address : Address
  depth : Nat
  gas : Nat
  flipped : Nat
  steps : Nat
  final : Option Frame.State

def exitState : Frame.Exit → Frame.State
  | .finished _ s | .reverted _ s | .halted _ s => s

def exitOk : Frame.Exit → Bool
  | .finished .. => true
  | _ => false

instance : Inhabited (Except Fault Frame.Exit × Array FrameGas) :=
  ⟨(.error (.internal (.invariant .none)), #[])⟩

/-- Run a frame to its exit; children run the same way. With `force`, every check is
taken on its passing side (`passing`); without it the run is Jaune's. Frames are appended in the order they
exit (children before their caller). -/
partial def runFrame (force : Bool) (depth : Nat) (r0 : Frame.Running) (acc0 : Array FrameGas) :
    Except Fault Frame.Exit × Array FrameGas :=
  let ok := FastRun.okOf (FastRun.jumpTable r0.context.code)
  let gas0 := r0.state.machine.gasLeft
  let finish (out : Except Fault Frame.Exit) (acc : Array FrameGas) (flipped steps : Nat) :=
    let (used, final) := match out with
      | .ok e => (gas0 - (exitState e).machine.gasLeft, some (exitState e))
      | .error _ => (gas0, none)
    (out, acc.push ⟨r0.context.recipient, depth, used, flipped, steps, final⟩)
  let rec loop (r : Frame.Running) (acc : Array FrameGas) (flipped steps : Nat) :
      Except Fault Frame.Exit × Array FrameGas :=
    let (r', f) := if force then passing r else (r, false)
    let flipped := if f then flipped + 1 else flipped
    let steps := steps + 1
    match FastRun.stepWith ok r' with
    | .error fault => finish (.error fault) acc flipped steps
    | .ok (.exit e) => finish (.ok e) acc flipped steps
    | .ok (.next pc s) => loop ⟨pc, r'.context, s⟩ acc flipped steps
    | .ok (.spawn child p pc) =>
      let (settled, acc) : Except Fault Frame.Result × Array FrameGas := match enter child with
        | .done settled => (settled, acc)
        | .run cr =>
          let (x, acc) := runFrame force (depth + 1) cr acc
          (x >>= settle child, acc)
      match Trace.resumed r'.context.block.rules child p settled with
      | .ok (.ok s) => loop ⟨pc, r'.context, s⟩ acc flipped steps
      | .ok (.error (reason, s)) => finish (.ok (.halted reason s)) acc flipped steps
      | .error fault => finish (.error fault) acc flipped steps
  loop r0 acc0 0 0

/-- The Osaka call context of a top-level call to `to` from a fixed caller. -/
def callCtx (to : Address) (code : ByteArray) (calldata : ByteArray) : CallContext :=
  { (default : CallContext) with
    caller := 0x1111111111111111111111111111111111111111
    recipient := to
    calldata := calldata.data.toList
    code := code
    block := { (default : BlockContext) with
      fork := .osaka, number := 1, timestamp := 1700000000, gasLimit := 60000000, chainId := 31337 } }

/-- A frame state over `world` with `gas`, nothing accessed but the callee. -/
def frameState (world : State) (to : Address) (gas : Nat) : Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := gas,
                 stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 }, returnData := [] }
    world := { state := world, transientStorage := .empty }
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := (Std.HashSet.emptyWithCapacity : AddressSet).insert to,
                  accessedStorageKeys := .emptyWithCapacity,
                  touchedAccounts := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

/-- A world holding each `(address, code)`. -/
def deploy (codes : List (Address × ByteArray)) : State :=
  codes.foldl (fun w (a, code) =>
    w.setPresent a { nonce := 1, balance := 0, storage := .empty, code := code }) .empty

/-- The outcome of one top-level call: whether it finished, its output and the call tree. -/
structure Outcome where
  finished : Bool
  output : List UInt8
  final : Option Frame.State
  frames : Array FrameGas

def run (world : State) (to : Address) (calldata : ByteArray) (force : Bool := true)
    (gas : Nat := 50000000) : Outcome :=
  let code := (world.get to).code
  let r : Frame.Running := ⟨0, callCtx to code calldata, frameState world to gas⟩
  let (out, frames) := runFrame force 0 r #[]
  match out with
  | .ok e => ⟨exitOk e, (match e with | .finished o _ | .reverted o _ => o | _ => []), some (exitState e), frames⟩
  | .error _ => ⟨false, [], none, frames⟩

/-- Inclusive gas summed over the frames at `a`, as the measurement script sums `callTracer`
frames by address. -/
def gasAt (o : Outcome) (a : Address) : Nat :=
  o.frames.foldl (fun s f => if f.address == a then s + f.gas else s) 0

/-- The word at `offset` of the last memory of the first frame at `a`. -/
def wordAt (o : Outcome) (a : Address) (offset : Nat) : Option Nat := do
  let f ← o.frames.find? (·.address == a)
  let s ← f.final
  return bytesToNatBE (s.machine.memory.read offset 32).1

def flippedAt (o : Outcome) (a : Address) : Nat :=
  o.frames.foldl (fun s f => if f.address == a then s + f.flipped else s) 0

def callsAt (o : Outcome) (a : Address) : Nat :=
  o.frames.foldl (fun s f => if f.address == a then s + 1 else s) 0

end Dreggference.Evm.Cost.GasRun
