# From vault bytecode to the question a wallet asks

15 December 2026 · [Lift](../../dreggference/lean/Dreggference/Evm/Lift.lean) · [Jaune checks](read-jaune.md) · [Verified lift](../../dreggference/lean/Dreggference/Evm/VaultLift.lean)

Suppose the caller requires a published root no older than a specified age.
This is a consumer policy. The vault exposes two separate views. What
does the consumer actually need to check?

## Recover the relation

The frontend takes the 18,306 runtime bytes and a selector. It fixes
zero call value and a 36-byte calldata shape, then follows execution
from PC 0 with one arbitrary ABI word and symbolic persistent storage.
It folds dispatch and constant branches, tracks aligned memory writes,
and preserves data dependencies through Keccak and storage reads. It
refuses unresolved control, unsupported instructions and writes.

The two relevant expressions were recovered after 281 and 286 steps.
For the same recipient storage at one pinned block and the same key,

```text
location             = Keccak256(root[32] || uint256be(100))
t                    = storage[location]
knownRoots(root)     = uint256(t ≠ 0)
rootTimestamp(root)  = t

knownRoots(root) = 1  ∧  t ≤ now  ∧  now ≤ t + age
                  ↔  max(1, now − age) ≤ t ≤ now
```

The last line uses natural numbers and saturating subtraction. The
compiler discovers the common mapping base. A pair reading different
slots is refused. The lifted `targetChainFilled` view uses base 103. It
cannot establish who was paid by reading a one-bit marker.

`specialize_iff` and `opened_iff` establish the rewrite on recovered
expressions. [ReadJaune](../../dreggference/lean/Dreggference/Evm/ReadJaune.lean)
connects the recognized suffix starting at the mapping hash to Jaune's
actual return bytes, unchanged world and gas under its entry conditions.
`fuse_checked` still needs both prefix witnesses and the stack, memory,
gas and storage premises. [VaultLift](../../dreggference/lean/Dreggference/Evm/VaultLift.lean)
lifts all five views from the 18,306 emitted bytes with the verified
symbolic executor of `Sym.lean` and proves, from `pc = 0` on every fork
with shifts and `PUSH0`, that Jaune's run is the lifted two-path relation.
[VaultViewCall](../../dreggference/lean/Dreggference/Evm/VaultViewCall.lean)
proves the `knownRoots` and `rootTimestamp` calls of the compiled vault
from `pc = 0` for every key, world, memory and gas: each call halts
exceptionally or returns the stored word with the world unchanged.
`fresh_of_returns` then gives the interval test for any two calls that
returned. Gas sufficiency is not proved there. Other views and other
contracts still go through `fuse_checked`.

## Where to put the computation

* A reader who already has public authenticated storage can test the
  interval locally. In [one Osaka capture](placement-effects.md), the
  existing fill bundle allowed reconstructing the final trie leaf with
  **zero additional witness bytes**. The reconstructed leaf must still
  verify against the authenticated branch. A different tree may need more data.
* A guest can check the two projections separately or combine them into
  one proof. The SemVM comparison (a panzk-zkvm example over four
  hand-written books, removed on 17 December with those books; the
  table below is its record) used a single reader-chosen context and the same expected result for all
  four books. The reader chooses the book and supplies the bounds. For
  the last book the reader also derives the storage address.
* A [direct compiler experiment](evm-read-slab.md) lowers the interval to
  a 334-AND-row slab with a separate commitment scheme. Its satisfiability
  theorem makes the obligation to exclude a second opening explicit.

Five hbox runs used Everyday80 with two threads and warm debug libraries.
The table reports medians. The separate figures sum two proofs per run.
Timing excludes the original storage proof, loading the books and setup.
The first book ran first in every process, so timing is sensitive to
startup effects. Wire sizes vary with the hiding proof.

| Placement | Proof bytes | Opening bytes | Prove ms | Decode and verify ms |
|---|---:|---:|---:|---:|
| Separate membership and range proofs | 297,040 | 247,376 | 102.72 | 12.09 |
| Joint interval, derive address inside | 148,800 | 123,968 | 42.43 | 5.92 |
| Joint interval, receiver supplies opened address | 148,368 | 123,856 | 42.14 | 6.16 |

The last two size ranges overlapped. The robust gain here is eliminating
one sealing operation. This comparison cannot price a full zkEVM.

## Pin the question before accepting an answer

The local capture fixed its block directly from a private Anvil, plus
address, code, requested root, time, age and derived base. A separate
reader reopened the supplied account and storage paths and reconstructed
the statement after Anvil exited. The reader needs its own trusted policy and books.
Never take the pin, runtime or policy from a candidate proof.

The reader checks the full storage word before narrowing to 64 bits.
The private arena contains the key (or opened location), the context,
the timestamp and a zero word. The public result is
`H(context || H(location || LE64(t) || zero24))`, using Ethereum Keccak.
The verifier pins the entry, both bounds, fuel, return pointer and
success, and reconstructs that result. An unchanged fallback root did not
prevent valid proofs over other heaps. The expected result rejected them.
These experiments neither establish Ethereum finality nor prove storage
membership inside SemVM. The local reader sees the timestamp.

Independent GLM and Kimi reviews prompted three controls. At `now = 20`
and `age = 30`, a range-only request accepts zero. A real proof of
that weak interval fails against the joint request with lower bound one.
Substituting a raw key for the already opened address also fails. A fresh
process reconstructs `expected.bin` without using the prover's `request.bin`.
The range and joint books deliberately share arithmetic. The reader
determines which question the proof answered.

## Reproduce

The lifted views are checked in Lean, from `dreggference/lean`:

```sh
lake env lean -M 8000 Dreggference/Evm/VaultLift.lean
```

## Beyond reads

The [write experiment](evm-write.md) specializes the native fill, including
two late rollback paths. The [carry theorem](carry-fusion.md) and [quad
slab](evm-quad.md) share a single path across insertion, publication and
receipt checking. These experiments have different assumptions. Joining
them requires the same authenticated prestate, poststate, code identity,
transaction order and successful committed effect. [Term joins](term-joins.md)
and [durable effects](DurableEffect.lean) explain why even byte-identical
markers can be insufficient for a returning participant.
