-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Runtime

/-!
# The ledger's hash on Solana

The ledger hashes with TurboSHAKE256, whose permutation, the last twelve rounds of Keccak-f[1600], the runtime has no function for. `permuteF` is it, on the 25 words
at `lanes`: a round (`roundF`) reads them, leaves the lanes that `rho` and `pi` make in `mid`, and writes the row step back.

`compress` is one block: two digests of four words. `absorb` and what goes with it is the hash of longer data, framed as `digest50_framed` frames it.
-/

namespace SolanaLift.Vault
open Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

def lanes := shared
def mid := lanes + 200

/-- `RHO[x + 5 y]`. -/
def rho : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The constants of the last twelve rounds. -/
def rounds12 : List UInt64 := [
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `d := d ^ rotl(s, 1)`, with `t` free. -/
def xorRot1 (d s t : Reg) : List Insn := [mov t s, lsh t 1, xor d t, mov t s, rsh t 63, xor d t]

/-- What a round keeps while its registers are short: what each column is changed by, and the round's constant. -/
def spare := lanes + 400
def roundAt := lanes + 440

/-- One round, its constant at `roundAt`. The five columns are in `r2` to `r6`, then what each is changed by in `r7`, `r8`, `r9`, `r0`, `r2`. -/
def roundF : Stm :=
  let lane (i : Nat) : Int16 := .ofNat (8 * i)
  let b (i : Nat) : Int16 := .ofNat (200 + 8 * i)
  let c (x : Nat) : Reg := .ofNat (2 + x)
  let d (x : Nat) : Reg := [r7, r8, r9, r0, r2].getD x r0
  .raw <|
    [const r1 (.ofNat lanes)] ++
    ((List.range 5).flatMap fun x => ld64 (c x) r1 (lane x) :: (List.range 4).flatMap fun y => [ld64 r0 r1 (lane (x + 5 * (y + 1))), xor (c x) r0]) ++
    -- `D[x] = C[x - 1] ^ rotl(C[x + 1], 1)`, each kept in `spare` while the columns are read.
    ((List.range 5).flatMap fun x => [mov r7 (c ((x + 4) % 5))] ++ xorRot1 r7 (c ((x + 1) % 5)) r8 ++ [st64 r1 (.ofNat (400 + 8 * x)) r7]) ++
    ((List.range 5).map fun x => ld64 (d x) r1 (.ofNat (400 + 8 * x))) ++
    -- Lane `i = x + 5 y` after `pi` is lane `(x + 3 y) mod 5 + 5 x` turned.
    ((List.range 25).flatMap fun i =>
      let s := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)
      let n := rho.getD s 0
      [ld64 r3 r1 (lane s), xor r3 (d (s % 5))] ++
      (if n = 0 then [] else [mov r4 r3, lsh r3 (.ofNat n), rsh r4 (.ofNat (64 - n)), .alu64Reg .or r3 r4]) ++ [st64 r1 (b i) r3]) ++
    -- The rows.
    ((List.range 5).flatMap fun y =>
      ((List.range 5).map fun x => ld64 (c x) r1 (b (x + 5 * y))) ++
      (List.range 5).flatMap fun x =>
        [mov r7 (c ((x + 1) % 5)), .alu64Imm .xor r7 (-1), and r7 (c ((x + 2) % 5)), xor r7 (c x), st64 r1 (lane (x + 5 * y)) r7]) ++
    [ld64 r7 r1 0, ld64 r8 r1 440, xor r7 r8, st64 r1 0 r7]

/-- The permutation, from the round's function. -/
def permuteF (round : Nat) : Stm := .all <| rounds12.map fun c => put roundAt (.lit c) ++ .call round

/-! ## One block -/

/-- Lanes from `i` on to zero. -/
def clearFrom (i : Nat) : Stm := .all <| (List.range (25 - i)).map fun j => .st .b8 (lit lanes) (8 * (i + j)) 0

/-- `out := compress(a, b)`, two digests of 32 bytes. `out` may be either. -/
def compress (permute : Nat) (out a b : E) (oo oa ob : Nat := 0) : Stm := .all [
  clearFrom 8, copy 32 (lit lanes) a 0 oa, copy 32 (lit lanes) b 32 ob,
  .st .b8 (lit lanes) 64 0x1F, .st .b8 (lit lanes) 128 (.lit 0x8000000000000000),
  .call permute, copy 32 out (lit lanes) oo 0]

/-! ## Many -/

def rate : Nat := 136
/-- Where in the block the next byte goes, and what is left to take in: from where and how many. -/
def sPos := shared + 448
def sFrom := shared + 456
def sLeft := shared + 464

/-- Take in the `sLeft` bytes at `sFrom`. Whole words at the start of a word of the block are taken as such. -/
def absorbF (permute : Nat) : Stm :=
  .unless (eq (at_ sLeft) 0) <| .loop (.all [
      -- Take a word, or else a byte.
      put sStep 1,
      .unless (ne (.bin .and (at_ sPos) 7) 0) <| .unless (lt (at_ sLeft) 8) <| put sStep 8,
      .unless (ne (at_ sStep) 8) <|
        .st .b8 (lit lanes + at_ sPos) 0 (.bin .xor (w8 (lit lanes + at_ sPos)) (w8 (at_ sFrom))),
      .unless (eq (at_ sStep) 8) <|
        .st .b1 (lit lanes + at_ sPos) 0 (.bin .xor (w1 (lit lanes + at_ sPos)) (w1 (at_ sFrom))),
      put sFrom (at_ sFrom + at_ sStep), put sLeft (at_ sLeft - at_ sStep), put sPos (at_ sPos + at_ sStep),
      .unless (ne (at_ sPos) (lit rate)) <| .call permute ++ put sPos 0])
    (ne (at_ sLeft) 0)
where sStep := shared + 472

def absorb (absorbFn : Nat) (a n : E) : Stm := put sFrom a ++ put sLeft n ++ .call absorbFn

/-- A word to take in. -/
def sWord := shared + 480
def absorbWord (absorbFn : Nat) (v : E) : Stm := put sWord v ++ absorb absorbFn (lit sWord) 8

/-- A constant string to take in, at most 32 bytes of it. -/
def sText := shared + 488
def putText (at_ : Nat) (s : String) : Stm :=
  let b := s.toUTF8.data.toList
  .all <| (List.range ((b.length + 7) / 8)).map fun i =>
    .st .b8 (lit at_) (8 * i) (.lit (((b.drop (8 * i)).take 8).zipIdx.foldl (fun w (x, j) => w ||| x.toUInt64 <<< (.ofNat (8 * j))) 0))

/-- A hash begins with its name, framed. -/
def begin (absorbFn : Nat) (label : String) : Stm := .all [
  clearFrom 0, put sPos 0, absorbWord absorbFn (lit label.utf8ByteSize), putText sText label, absorb absorbFn (lit sText) (lit label.utf8ByteSize)]
def part (absorbFn : Nat) (a n : E) : Stm := absorbWord absorbFn n ++ absorb absorbFn a n
/-- The first 32 bytes of the digest are at `lanes`. -/
def finish (permute : Nat) : Stm := .all [
  .st .b1 (lit lanes + at_ sPos) 0 (.bin .xor (w1 (lit lanes + at_ sPos)) 0x1F),
  .st .b1 (lit lanes) (rate - 1) (.bin .xor (w1 (lit lanes) (rate - 1)) 0x80),
  .call permute]

end SolanaLift.Vault
