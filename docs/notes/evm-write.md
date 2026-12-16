# The native fill as a Lean transition

For the repository's Solana order, a solver who declares 99 and pays 100
credits **100**. The note and fill event also use 100. A failed call can
execute two persistent writes before reverting, so the transition has to
distinguish attempted writes from committed effects.

Run from the repository root with Python 3.10+, Foundry, the project's Lean
toolchain and the emitted `DreggFiVault{,.init}.bin` artifacts available.
The check starts a private loopback Osaka Anvil and runs single-threaded Lean.

```sh
python3 -B dreggference/research/evm-write/check.py
```

## What the proof consumer needs

[Fill.lean](../../dreggference/research/evm-write/Fill.lean) contains the recovered
decision tree, its simplified transition and two proofs. The specialization
fixes a fresh top-level call, selector `c79b6b83`, the 516-byte ABI layout,
the fixture's order terms, initialization and matching pool scope. The buy
asset is native ETH and the order has no required proceeds commitment.

For **prestate liability below 2^128**, `optimize` proves that the following
seven comparisons give exactly the committed result of the ten ordered guards.

```text
payout ≠ 0                  now ≤ 1797339501      replay = 0
90 ≤ declared               declared ≤ paid
liability + paid < 2^128    nextIndex < 2^32
```

The inequalities imply the two uint128 input bounds and the separate minimum
test on actual payment. The liability hypothesis prevents 256-bit wraparound
from making an invalid sum appear small. This simplification discards the
revert reason. The ordered `extracted` function retains the exact selector,
arguments and attempted writes for callers that need those diagnostics.

On success, let `K` be the fill key, `C` the proceeds note hash and `i` the
old leaf index. The committed effects in order are

1. Set `keccak256(K || word(103))` to 1.
2. Set `keccak256(word(0) || word(102))` to old liability plus paid.
3. Carry `C` up one quaternary frontier row per trailing base-four digit 3
   of `i`, hashing the three stored siblings before the new right child.
   Write the resulting node once, in slots 30 through 78.
4. Set slot 8 to `i + 1`. Root publication is a separate call.
5. Log the inserted index and note, then the intent, key, origin scope,
   full 32-byte Solana payout address, paid amount, note and timestamp.
   Return the intent, key and note.

The payout address is event data for the origin chain. The vault receives
the ETH. The address has no influence on the replay key. `observe` proves
that applying the ordered writes gives precisely the new replay, liability
and index values and that all three retain their old values on rejection.
Its proof bounds the frontier destination to exclude collisions.

## Where the evidence comes from

[The partial evaluator](../../dreggference/research/evm-write/lift.py) starts
at byte zero of the runtime. It retains symbolic payment, declaration, payout,
time, replay, liability, next index and 48 frontier words. It follows both
edges of symbolic jumps, tracks byte slices through overlapping packed hash
inputs and records return data, events and writes. The index guard supplies
the bound that stops symbolic loop expansion after 16 carries.
[The renderer](../../dreggference/research/evm-write/render.py) checks all 17
success branches against the same recurrence and checks the commitment
preimage before replacing hashes with functions. The proof holds for all
such functions. The Python frontend and this recognition step remain trusted.

[The regression](../../dreggference/research/evm-write/check.py) checks deployed
code against the emitted runtime and regenerates the marked Lean definition.
It compares the complete PC sequence and each attempted SSTORE with
`debug_traceCall` on the transaction prestate at the designated time. It
mines each case separately and checks status, return or revert bytes, logs,
vault balance, touched slots, root and publication count, and the three
public getters. It also evaluates both Lean formulations on the resulting
vectors, supplying Keccak answers computed from the order and frontier.

The checked runtime was 24,193 bytes with Keccak-256
`bf5e497e402f96a79f8cfda9afba2bfbfc68854d37ccf8d848ea6d307c36f9dd`.
The 28 mined transactions cover all carry depths, the expiry boundary,
dirty declaration padding, different payouts, shortfalls and replay.
Selected observations follow.

| Case | Opcodes | Attempted stores | Committed stores |
| --- | ---: | ---: | ---: |
| Fixture success | 686 | 4 | 4 |
| Success after 15 ordinary deposits | 796 | 4 | 4 |
| Last available leaf | 1,566 | 4 | 4 |
| Replay with new payout | 394 | 0 | 0 |
| Liability overflow | 550 | 1 | 0 |
| Full tree | 585 | 2 | 0 |

The overflow and full-tree cases use injected storage, as do the nonzero
carry depths except the two-level case. They test frame behavior without
asserting those prestates are reachable. A payment of 2^128 has an additional
call-only trace because Anvil's transaction pool refused the synthetic value.

The bytecode comparison is differential evidence. The Lean theorems start
at the recovered definition. Gas exhaustion, nested calls, token transfers,
other orders, chain finality and actual origin-side settlement are outside
this result.
