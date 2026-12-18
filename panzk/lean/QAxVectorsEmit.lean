-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAxCert

/-!
# qAx test vectors from `Solana.QAx.sign` and `Solana.QAx.verify`

`qax-vectors-emit OUT [HEIGHT]` writes, for each parameter set below, the epoch key
`seed ++ rootOf`, every signature `sign` makes for each kind at three slots, and `verify`'s
answer on each signature and on variants of it (another payload, another slot, a changed byte at
several offsets, a truncated signature, another key). The Rust verifier and signer of
`dsig_agg::qax` are checked line by line against this file.

The presets `ax192`, `q160` and `q128` are taken at a small tree (`HEIGHT`, default 3, with two slots of
`2 ^ HEIGHT / 2` keys) so that signing in Lean builds the whole tree: the tree height is a
parameter of the scheme, and every other parameter (`n`, `w`, `v`, `target`, the hash) is the
preset's.

Lines:
* `P name hash n logW v target height epochSlots keysPerSlot zeroBitMask`: a parameter set; kind
  `k` is zero-bit when bit `k` of `zeroBitMask` is set;
* `K key`: the epoch key of the secret `sk = [0, 1, ...]` and seed `[100, 101, ...]` (`n` bytes);
* `S kind slot payload sig`: `sign` at grinding bound `2 ^ 22`;
* `L hash`: after each `S`, `Keccak-256` of `encodeCalls` of `Solana.QAx.qaxCalls` for that vote
  at base 0 with its hint (the message digest of a full vote), `-` if there is no layout;
* `V ok key msg sig`: `verify` answers `ok` (`0` or `1`).
All byte strings are lowercase hex (`-` for empty).
-/

open Solana.QAx

def hexDigit (x : Nat) : Char := "0123456789abcdef".toList.getD x '0'

def hexOf (b : Bytes) : String :=
  if b.isEmpty then "-" else String.ofList (b.foldr (fun x acc => hexDigit (x.toNat / 16) :: hexDigit (x.toNat % 16) :: acc) [])

def maskKinds (mask : Nat) : Kinds := ⟨fun k => mask.testBit k⟩

def hashName : Hash → String
  | .keccak256 => "keccak256"
  | .turboShake256 => "turboshake256"

def payloadOf (kind slot : Nat) : Bytes := (List.range 32).map fun i => (i * 7 + kind * 31 + slot * 13).toUInt8

def flipBit (b : Bytes) (i : Nat) : Bytes := b.set i ((b.getD i 0) ^^^ 1)

def emitSet (h : IO.FS.Handle) (name : String) (p : Params) (mask : Nat) : IO Unit := do
  let ks := maskKinds mask
  let sk : Bytes := (List.range p.n).map (·.toUInt8)
  let seed : Bytes := (List.range p.n).map (fun i => (i + 100).toUInt8)
  let key := seed ++ rootOf p ks sk seed
  let otherKey := flipBit key 0
  h.putStrLn s!"P {name} {hashName p.hash} {p.n} {p.logW} {p.v} {p.target} {p.height} {p.epochSlots} {p.keysPerSlot} {mask}"
  h.putStrLn s!"K {hexOf key}"
  let v (ok : Bool) (k msg sig : Bytes) : IO Unit :=
    h.putStrLn s!"V {if ok then 1 else 0} {hexOf k} {hexOf msg} {hexOf sig}"
  for slot in [1, 0, p.epochSlots + 1] do
    for kind in List.range p.keysPerSlot do
      let payload := if ks.zeroBit kind then [] else payloadOf kind slot
      match sign p ks sk seed kind slot payload (2 ^ 22) with
      | none => h.putStrLn s!"# no counter below 2^22 for kind {kind} slot {slot}"
      | some sig =>
        h.putStrLn s!"S {kind} {slot} {hexOf payload} {hexOf sig}"
        let msg := message kind slot payload
        let counter := readLe ((sig.drop 4).take 4)
        let hint := if ks.zeroBit kind then none else some (digest p seed (key.drop p.n) msg counter)
        match qaxCalls p ks msg key hint 0 with
        | none => h.putStrLn "L -"
        | some cs => h.putStrLn s!"L {hexOf (Dsig.Emit.keccak256 (encodeCalls cs))}"
        v (verify p ks msg key sig) key msg sig
        v (verify p ks msg otherKey sig) otherKey msg sig
        let other := message kind slot (if ks.zeroBit kind then [0] else payloadOf kind (slot + 1))
        v (verify p ks other key sig) key other sig
        let otherSlot := message kind (slot + 1) payload
        v (verify p ks otherSlot key sig) key otherSlot sig
        for i in [0, 4, 8, 8 + p.n - 1, 8 + p.n, sig.length - p.n, sig.length - 1] do
          let s' := flipBit sig i
          v (verify p ks msg key s') key msg s'
        let short := sig.take (sig.length - 1)
        v (verify p ks msg key short) key msg short
  h.flush

def main (args : List String) : IO UInt32 := do
  let some out := args.head? | do
    IO.eprintln "usage: qax-vectors-emit OUT [HEIGHT]"
    return 2
  let height := (args.drop 1).head?.bind String.toNat? |>.getD 3
  let half := 2 ^ height / 2
  let small (p : Params) : Params := { p with height, epochSlots := 2, keysPerSlot := half }
  -- the upper half of each slot's keys are zero-bit commitments
  let mask := (2 ^ half - 1) - (2 ^ (half / 2) - 1)
  IO.FS.withFile out .write fun h => do
    emitSet h "tiny" tiny 2
    emitSet h "tiny-turboshake" { tiny with hash := .turboShake256 } 2
    emitSet h "ax192-keccak" (small (ax192 .keccak256)) mask
    emitSet h "q160-keccak" (small (q160 .keccak256)) mask
    emitSet h "q128-keccak" (small (q128 .keccak256)) mask
    emitSet h "ax192-turboshake" (small (ax192 .turboShake256)) mask
  return 0
