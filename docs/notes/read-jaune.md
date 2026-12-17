# Vault mapping reads in Jaune

[ReadJaune.lean](../../dreggference/lean/Dreggference/Evm/ReadJaune.lean) proves
what Jaune returns from the mapping hash through the end of the frame. It also
proves that two such observations can be replaced by an interval test on one
storage word. The proof uses the Jaune revision pinned in the Lean project,
`90038ce5e8a40a8ae3d27226c4ea46b0ddb43737`.

## What the checker found

`Lift.checkedRead code selector base membership` runs [the lifter](../../dreggference/lean/Dreggference/Evm/Lift.lean),
checks the expression against the requested view, and uses its reported
`RETURN` to locate and check the suffix. The result is the byte offset of
`KECCAK256`. No offset is supplied to the checker.

The 24,193-byte `dreggference/evm/artifacts/DreggFiVault.bin` gave the following
results. Its manifest lists Keccak-256
`0xbf5e497e402f96a79f8cfda9afba2bfbfc68854d37ccf8d848ea6d307c36f9dd`.

| View | Selector | Base | Expected expression | Hash PC | Return PC |
|---|---|---:|---|---:|---:|
| `knownRoots(bytes32)` | `0x4e73da7d` | 100 | `presentAt 100` | 15697 | 15710 |
| `rootTimestamp(bytes32)` | `0xf63f7d8b` | 100 | `readAt 100` | 15862 | 15873 |
| `targetChainFilled(bytes32)` | `0xed5944f2` | 103 | `readAt 103` | 16351 | 16362 |

The raw-word suffix is `20 54 61 0c 00 52 60 20 61 0c 00 f3`. Membership adds
`14 15` (EQ, ISZERO) immediately after SLOAD. Moving both return-buffer
immediates in the timestamp suffix from `0xc00` to `0xe00` preserved the lifted
expression. The checker rejected that variant because this return proof uses
the specific buffer at `0xc00`.

## What the theorems require

* `checkedRead_sound` derives the actual lifted expression, its return PC,
  and the static code conditions. The table above is an executable check
  on a local artifact. The theorem quantifies over any bytes the checker accepts.
* `read_checked` also requires `ReadInput` at the hash. The stack, top first, is
  `0xf00 :: 64 :: tail` for raw words. Membership places a zero between the
  length and the tail. Both require `tail.length + 1 < 1024`. The 64 bytes read
  at `0xf00` are exactly the big-endian key followed by the big-endian base.
* `read_return` proves successful `Jaune.Frame.run` with the exact 32 output
  bytes, unchanged world and exact gas deduction. The frame must have enough
  gas for hashing the 64 bytes (including expansion), Jaune's fork- and
  warmth-dependent SLOAD price, and 12 more gas for the raw return or 18
  for membership. The proof uses `ctx.recipient` for storage and preserves
  Jaune's access accounting. Gas, access records, memory and stack can change.
* `fuse_jaune` equates the observation “membership returns 1 and the timestamp
  is neither future nor older than the allowed age” with
  `max 1 (now - age) ≤ stamp ∧ stamp ≤ now` on natural numbers. The two reads
  use the same key and base and must agree at that recipient storage slot.
  The rest of the worlds may differ.
* `fuse_checked` composes the executable checks with Jaune paths from PC zero.
  It takes two `Frame.Run.Prefix` witnesses, both `ReadInput` proofs and
  agreement with one value at the computed slot. Nothing in the repository
  constructs those witnesses. The checker alone does not prove dispatch,
  argument decoding, memory preparation, gas before the hash, or a storage
  opening against an authenticated state root.
* For `DreggFiVault` the premises are discharged differently.
  [VaultViewCall](../../dreggference/lean/Dreggference/Evm/VaultViewCall.lean)
  evaluates dispatch, decoding and the view body of the compiled program and
  transfers the result to the bytes from PC zero. `knownRoots_call` and
  `rootTimestamp_call` say that each call either halts exceptionally or
  returns the stored word with the world unchanged; `fresh_of_returns` gives
  the interval test whenever both calls returned. They do not bound the gas a
  call needs, and they do not open storage against a state root.

## Reproduce

From `dreggference/lean` with `Dreggference.Evm.Lift` built, the following
checks the proofs and runs the positive and negative cases in memory.

```sh
{
  cat Dreggference/Evm/ReadJaune.lean
  cat <<'LEAN'
open Dreggference.Evm
#print axioms Lift.read_checked
#print axioms Lift.fuse_checked
#eval do
  let code ← IO.FS.readBinFile "../evm/artifacts/DreggFiVault.bin"
  for (name, base, flag, expected) in [("knownRoots(bytes32)", (100 : Word), true, 15697),
      ("rootTimestamp(bytes32)", 100, false, 15862), ("targetChainFilled(bytes32)", 103, false, 16351)] do
    let pc := Lift.checkedRead code (abiSelector32 name) base flag
    IO.println s!"{name} {pc}"
    unless pc == some expected do throw (IO.userError "unexpected suffix")
  let edited := (code.set! 15865 0x0e).set! 15871 0x0e
  let sel := abiSelector32 "rootTimestamp(bytes32)"
  let residual := (Lift.lift edited sel).toOption.map Lift.Result.value
  unless residual == some (Lift.readAt 100) && (Lift.checkedRead edited sel 100 false).isNone do
    throw (IO.userError "mutation test failed")
LEAN
} | lake env lean -j2 --stdin
```
