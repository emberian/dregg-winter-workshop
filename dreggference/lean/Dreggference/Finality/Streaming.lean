-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Passkey.Sha256

/-! Linear-time block traversal for the full Agave ProgramData ELF.
The passkey specification measures each remaining suffix to split it.
Cache that count once, and feed each block directly into the shared
compression function without allocating a list of blocks. -/
namespace Dreggference.Finality.Streaming
open PanZk.Passkey
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
set_option autoImplicit false

private def step (h : Vector UInt32 8) (b : List UInt8) :=
  sha256Compress h (blockWords b)

private def loop (n : Nat) (h : Vector UInt32 8) (bs : List UInt8) : Vector UInt32 8 :=
  if n ≤ 64 then
    if bs.isEmpty then h else step h bs
  else loop (n - 64) (step h (bs.take 64)) (bs.drop 64)
termination_by n
decreasing_by omega

theorem loop_eq (n : Nat) (h : Vector UInt32 8) (bs : List UInt8)
    (count : n = bs.length) : loop n h bs = sha256Iter h bs := by
  rw [loop, sha256Iter, blocks64]
  by_cases small : n ≤ 64
  · have bound : bs.length ≤ 64 := count ▸ small
    simp only [small,bound,↓reduceIte]
    cases bs <;> simp [step]
  · have large : ¬bs.length ≤ 64 := count ▸ small
    simp only [small,large,↓reduceIte]
    exact loop_eq (n - 64) _ (bs.drop 64) (by simp [count])
termination_by n
decreasing_by omega

def sha256 (bs : List UInt8) : List UInt8 :=
  let padded := sha256Pad bs
  digestBytes (loop padded.length shaH0 padded)

theorem sha256_eq (bs : List UInt8) : sha256 bs = PanZk.Passkey.sha256 bs := by
  unfold sha256 PanZk.Passkey.sha256
  exact congrArg digestBytes (loop_eq _ _ (sha256Pad bs) rfl)

end Dreggference.Finality.Streaming
