-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.RealCryptoDescriptors

/-!
# SHA-256's compression function, as compiled code runs it

`Dsig.Emit.RealCrypto.sha256Compress` is written for the theorems about it: its message schedule
is a list grown by appending (`schedPrefix`), and each round reads its schedule word and its
constant by walking a list. Compiled as written, every compression walks those lists again, and a
receiver that hashes a block's proof of history (`Solana.SlotReceipt.receiveBytes`) spends its
time there.

`sha256CompressFast` is the same function with the schedule and the round constants in arrays.
`sha256Compress_eq_fast` proves the two equal and is `@[csimp]`: code compiled in a module that
imports this one runs the array form wherever it calls `sha256Compress`; every theorem keeps
speaking of `sha256Compress`. `Dsig.Emit.Sha256Bytes` imports this module, so `Dsig.Sha256.sha256`
and everything built on it is compiled against the array form.
-/

namespace Dsig.Emit.RealCrypto

set_option autoImplicit false

/-- `W_0 .. W_(15 + n)` (`schedPrefix`) in an array. -/
def schedArr (m : Vector UInt32 16) : Nat → Array UInt32
  | 0 => m.toArray
  | n + 1 =>
    let ws := schedArr m n
    ws.push (smallSigma1 (ws.getD (n + 14) 0) + ws.getD (n + 9) 0 + smallSigma0 (ws.getD (n + 1) 0) +
      ws.getD n 0)

theorem schedArr_toList (m : Vector UInt32 16) : ∀ n, (schedArr m n).toList = schedPrefix m n
  | 0 => rfl
  | n + 1 => by
    have ih := schedArr_toList m n
    have get : ∀ i, (schedArr m n).getD i 0 = (schedPrefix m n).getD i 0 := fun i => by
      rw [← ih, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    simp only [schedArr, schedPrefix, Array.toList_push, ih, get]

/-- The round constants `K_0 .. K_63` (`shaK`) as words in an array. -/
def shaKArr : Array UInt32 := (shaK.map UInt32.ofNat).toArray

theorem shaKArr_getD (t : Nat) : shaKArr.getD t 0 = UInt32.ofNat (shaK.getD t 0) := by
  simp only [shaKArr, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases shaK[t]? <;> rfl

/-- `roundState` with the schedule and the constants read from arrays. -/
def roundStateArr (hin : Vector UInt32 8) (ws : Array UInt32) : Nat → Vector UInt32 8
  | 0 => hin
  | t + 1 => roundStep (roundStateArr hin ws t) (shaKArr.getD t 0) (ws.getD t 0)

theorem roundStateArr_eq (hin : Vector UInt32 8) (ws : Array UInt32) :
    ∀ t, roundStateArr hin ws t = roundState hin (fun t => ws.toList.getD t 0) t
  | 0 => rfl
  | t + 1 => by
    have get : ws.getD t 0 = ws.toList.getD t 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    simp only [roundStateArr, roundState, roundStateArr_eq hin ws t, shaKArr_getD, get]

/-- `sha256Compress` with its schedule and round constants in arrays. -/
def sha256CompressFast (hin : Vector UInt32 8) (m : Vector UInt32 16) : Vector UInt32 8 :=
  let v := roundStateArr hin (schedArr m 48) 64
  Vector.ofFn fun i => hin[i] + v[i]

/-- **The array form is the compression function.** Compiled code runs `sha256CompressFast`
where it calls `sha256Compress`. -/
@[csimp] theorem sha256Compress_eq_fast : @sha256Compress = @sha256CompressFast := by
  funext hin m
  simp only [sha256Compress, sha256CompressFast, scheduleList, roundStateArr_eq, schedArr_toList]

-- The fast form on the FIPS 180-4 one-block example "abc", evaluated through the compiler.
#guard (sha256Compress shaH0 abcBlock).toList ==
  [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
#guard (sha256CompressFast shaH0 abcBlock).toList == (sha256Compress shaH0 abcBlock).toList

end Dsig.Emit.RealCrypto
