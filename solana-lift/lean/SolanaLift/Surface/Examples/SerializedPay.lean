-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Examples.Circuits
import SolanaLift.Surface.ToSkewMosaic
import Dsig.Tooth

/-!
# Three serialized accounts through both targets

The aligned, copied ABI has a single region without an account-pointer
trailer. Run the loaded ELF on the runtime's buffer and compare every
returned byte to the unique post-state admitted by the circuit.
-/
namespace SolanaLift.Surface.Circuits.Pay
open Trjitt.Sbpf Dsig.Compiler Dsig.Compiler.SlabCircuit
open Svm (serializeParameters)
open SolanaLift.Surface.ToSlab (memOf memOf_size)
set_option autoImplicit false

def cfg : Svm.SerializeCfg := ⟨false, false, false⟩
def ix := payCall 30 12
def layout := several 3

/-- Reusing the second transaction index forces the short duplicate marker. -/
#tooth duplicate_marker :
    (SolanaLift.Refine.legacyRecord payTable {ix with accounts := ix.accounts.set! 2 ⟨1,1,true,false⟩} 2).size = 8 ∧
    (SolanaLift.Refine.legacyRecord payTable ix 2).size = 10344 := by decide +kernel

def boot (b : ByteArray) (u : Int64) : VmState :=
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, frame]
    pc := 0, cu := u, frames := #[], mem := upI (Skew.image .empty layout.length) b }

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
/-- The call has one witnessed post-state. With the compiler's budget the
    loaded program reaches it from the SVM serialization. -/
theorem elf_and_witness {f : Compiled} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (hf : Kernels.payAll.compile = .ok f) (hc : Kernels.payAll.compileSlab 4 layout = .ok (c, ds))
    (free : f.tree.free = true) (u : Int64) (cu : (f.tree.cost 4 [] : Int) ≤ u.toInt) :
    payTable.keys.toList.Nodup ∧
    c.Sat (payArgs ++ [100,5,0] ++ [58,35,12]) (slabRun c ds (payArgs ++ [100,5,0])) ∧
    (∀ post, post.length = 3 → post ≠ [58,35,12] → ¬ ∃ w, c.Sat (payArgs ++ [100,5,0] ++ post) w) ∧
    ∃ sr v, serializeParameters cfg payTable ix false = .ok sr ∧
      sr.inputRegions payTable ix = #[SolanaLift.Refine.wholeInput sr.buffer] ∧
      runFuel f.prog defaultSyscallHandler (f.tree.cost 4 []) (boot sr.buffer u) = .halt .ok v ∧
      v.getReg 0 = 0 ∧ v.mem.input.data = memOf (layout.words payArgs [58,35,12]) := by
  obtain ⟨keys, ⟨sr, ok, reg, ha⟩, _, ⟨sat, unique⟩, _⟩ := pay3_circuit hc
  have size : 8 * layout.length + 8 ≤ 2^32 := by decide +kernel
  have la : payArgs.length = layout.args := by decide +kernel
  have n : 3 = layout.states := by decide +kernel
  let G := Skew.image .empty layout.length
  have F := Skew.image_flat (ro := .empty) (by decide) size
  have init : Boot (boot sr.buffer u) (layout.guest G payArgs [100,5,0]) := by
    rw [ha]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, upI_flat F ?_, ?_⟩
    · rw [memOf_size, Layout.words_length]; exact (bytesOf_size _ _).symm
    · simp [Layout.guest, G, upI, Skew.image, bytesOf_size]
  refine ⟨keys, sat, unique, sr, ?_⟩
  rcases Program.runs_what_settles (as := payArgs) (pre := [100,5,0]) (post := [58,35,12])
      hf hc no_calls.2 F (bytesOf_size _ _) la n n init sat (f.tree.cost 4 []) with ⟨v,r,z,m⟩ | ⟨_, h⟩
  · exact ⟨v, ok, reg, r, z, congrArg (·.data) m.input⟩
  · exact ((h free).elim (Nat.lt_irrefl _) (Int.not_lt.mpr cu)).elim

/-- Evaluate the scalar checker on the actual encoded circuit. -/
def checked (c : SlabCall.Circuit) (w : Nat → BitVec 64) (post : List (BitVec 64)) : Bool :=
  let bytes := Slbc.toL (encodeSlabCircuitSlbc c.base)
  let words := payArgs ++ [100,5,0] ++ post
  Dsig.Verifier.SlbcCheckC.check (Dsig.Verifier.SlbcCheckCSound.M ⟨bytes, w, words⟩)
    (.ofNat bytes.length) (.ofNat words.length)

/-- Check the actual compiler result in the kernel. The error branch fails this
test as well, so an unsuccessful compilation cannot certify the format. -/
private def formatReady : Except String (SlabCall.Circuit × List SlabCall.Def) → Bool
  | .error _ => false
  | .ok (c, _) => decide (c.base.FitsU32 ∧ Dsig.Verifier.SlbcLength.slbcSize c.base < 2 ^ 64 - 1)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 16000000 in
private theorem payReady : formatReady (Kernels.payAll.compileSlab 4 layout) = true := by
  decide +kernel

theorem compiled_format {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (hc : Kernels.payAll.compileSlab 4 layout = .ok (c, ds)) :
    c.base.FitsU32 ∧ Dsig.Verifier.SlbcLength.slbcSize c.base < 2 ^ 64 - 1 := by
  have h := payReady
  rw [hc, formatReady] at h
  exact of_decide_eq_true h

/-- The computed witness passes for exactly the post-state of the program. -/
theorem checked_run {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (hc : Kernels.payAll.compileSlab 4 layout = .ok (c, ds))
    (post : List (BitVec 64)) (n : post.length = 3) :
    checked c (fun i => (runWords c ds (payArgs ++ [100,5,0])).getD i 0#64) post = true ↔
      Kernels.payAll.meaning ToSlab.noCalls 4 (layout.guest (blank layout.length) payArgs [100,5,0]) =
        .ok (layout.guest (blank layout.length) payArgs post) := by
  obtain ⟨fits, len⟩ := compiled_format hc
  obtain ⟨F, hG⟩ := blank_flat (n := layout.length) (by decide +kernel)
  have states : 3 = layout.states := by decide +kernel
  exact Program.compileSlab_runWords (as := payArgs) (pre := [100,5,0]) (post := post) hc F hG
    (by decide +kernel) states (n.trans states) fits len (by simp [payArgs, n])

/-- The emitted run passes the checker.
    Even a different witness cannot authorize a different output. -/
theorem checked_post {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (hc : Kernels.payAll.compileSlab 4 layout = .ok (c, ds)) :
    checked c (fun i => (runWords c ds (payArgs ++ [100,5,0])).getD i 0#64) [58,35,12] = true ∧
    ∀ (post : List (BitVec 64)) w, post.length = 3 → checked c w post = true → post = [58,35,12] := by
  obtain ⟨fits, len⟩ := compiled_format hc
  obtain ⟨_, _, _, ⟨sat, unique⟩, _⟩ := pay3_circuit hc
  have spec (post : List (BitVec 64)) (w : Nat → BitVec 64) (n : post.length = 3) :
      checked c w post = true ↔ c.Sat (payArgs ++ [100,5,0] ++ post) w :=
    Program.compileSlab_check hc fits len (by simp [payArgs, n]) w
  refine ⟨(spec _ _ rfl).mpr ?_, ?_⟩
  · rw [runWords_eq_slabRun]
    exact sat
  · intro post w n yes
    exact Classical.byContradiction fun ne => unique post n ne ⟨w, (spec _ _ n).mp yes⟩

def execute (as pre : List (BitVec 64)) : Option VmState := do
  let [_, _, _, _, x, y] := as | none
  let .ok f := Kernels.payAll.compile | none
  let bound := f.tree.cost 4 []
  guard (f.tree.free && bound ≤ 200000)
  let .ok sr := serializeParameters cfg payTable (payCall x.toNat y.toNat) false | none
  guard (pre.length = 3 ∧ sr.buffer = memOf (layout.words as pre))
  let .halt .ok v := runFuel f.prog defaultSyscallHandler bound (boot sr.buffer 200000) | none
  return v

/-- The emitter calls this after the compiled checker accepts a witness. -/
def replay (as pre post : List (BitVec 64)) : Bool := Id.run do
  let some v := execute as pre | return false
  return v.getReg 0 == 0 && post.length == 3 && v.mem.input.data == memOf (layout.words as post)

#assert_std_axioms duplicate_marker elf_and_witness compiled_format checked_run checked_post
#guard replay payArgs [100,5,0] [58,35,12]
#guard replay (payArgs.set 5 13) [100,5,0] [57,35,13]
#guard !replay payArgs [100,5,0] [58,35,13]
#guard (execute ((payArgs.set 4 90).set 5 20) [100,5,0]).any fun v => v.getReg 0 != 0

end SolanaLift.Surface.Circuits.Pay
