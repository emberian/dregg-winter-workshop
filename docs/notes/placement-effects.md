# Recover the timestamp from an existing fill

**No extra witness bytes** were needed to check freshness on the local
Osaka publication. The 4,356-byte DRGFEV04 bundle already authenticates
a different slot of the same vault. Its storage branch points directly
to a missing leaf whose bytes the reader can reconstruct from the
publication. The reader still checks the storage proof.

Run the [experiment](placement-effects.py) from the workshop root with
uv, Anvil, cast and the Lean vault artifacts. Optionally append the
`base.txt` emitted by [the lifter](../../dreggference/research/evm-read/Emit.lean).
The default is the observed mapping base 100. The Osaka experiment
creates and stops a private node. A separate Rust test reads a frozen
Agave bank offline.

```sh
PYTHONDONTWRITEBYTECODE=1 uv run --python 3.13 docs/notes/placement-effects.py
swarm-build cargo test --manifest-path consensus/Cargo.toml --locked -j2 --lib delta::tests::placement_effects -- --nocapture
```

## Minimize what crosses the boundary

The two queries ask whether the published root is fresh and whether
another key is absent from that mapping. The second is a control, unrelated
to the fill slot used to authorize refunds. Each row assumes one reader
with the indicated cache and counts additional raw RLP trie node bytes.

| Already available | Fresh | Absent only | Both |
|---|---:|---:|---:|
| Publication header | 1,006 | 1,035 | 1,075 |
| Fill including header and scope path | 40 | 69 | 109 |
| Fill plus local leaf reconstruction | 0 | 69 | 69 |

A cold reader with only the accepted hash also needs the 613-byte header.
The 1,619-byte direct route wins for freshness alone. When the fill is
independently required, sending it once suffices. The observed minima
are exact within the supplied raw-node dictionary and fixed reconstruction
rule. Each deterministic trie lookup reads nodes by hash. Removing nodes
cannot enable it. The script removes redundant nodes, reruns the checks,
then drops each survivor individually with all other nodes restored.
Prices omit framing, the pinned runtime, query inputs, CPU and consensus.
No exchange rate between work and bytes is assumed.

1. Pin chain, header hash, vault, runtime hash, selectors and layout.
   Open the account and scope under the header state root. Open the
   successful publication receipt under its receipts root. Check the
   emitting vault, event, root and time. The script compares to the
   local node for a differential control. The existing fill verifier
   remains responsible for delivery, including the [note path](evm-read-pricing.md).
2. For published root `r`, walk the storage trie at
   `Keccak(Keccak(r || BE256(100)))`. At the first missing child take
   the unconsumed key nibbles and hex-prefix encode them as a leaf.
   Try `RLP([encodedSuffix, RLP(publicationTime)])`. Require its Keccak
   to equal the missing child hash and reopen from the authenticated
   root. The candidate exactly matched the 40-byte RPC leaf. Subtracting
   one second still satisfies the age bound but fails the hash check.
3. Reject out-of-profile words before narrowing. Apply
   `max(1, now − age) ≤ stamp ≤ now` with saturating subtraction.
   This run uses the publication header clock and a 30-second window,
   so it establishes freshness there. A later decision needs its own
   approved clock and snapshot policy.

A missing branch or extension can defeat reconstruction on a different
tree. Fetch the missing nodes or return unknown. The absence control
still needs 69 bytes. A retained root alone cannot regenerate those
bytes. The same-height timeout fork has the same order prefix and vault.
Its header fails the pinned hash and its account proof fails under the
published state root. A common order or height cannot join histories.
For different heights require [checked ancestry](history-queries.md).

## Where a proof helps

For a public reader with native trie verification, the
[lifted equality](../../dreggference/lean/Dreggference/Evm/Lift.lean)
reduces two projections to the one interval. Neither an interpreter proof
nor a SemVM proof of that arithmetic removes the opening. The equality
concerns recovered expressions. Bytecode refinement remains an assumption.
An execution claim covering gas, rollback or effects is a different goal.

For a restricted reader, first determine who may see the key and value.
The current read books bind a digest. Someone must authenticate that
digest against the selected state, derive the domain and bounds, pin the
book and check success. If even the reader must learn only the predicate,
the public opening is inadmissible. A low-entropy timestamp in a digest
can be guessed. Require a hiding proof including the opening or a separately
accepted binding from a permitted reader. Neither is demonstrated here.
Produce it while the witness is available. Separate existential proofs need
a binding to the same history or a [joint relation](authority-plans.md).

## A bank where the same shortcut fails

The [slot 5 fixture](../../panzk/research/bank/fixtures/fill.policy.json)
uses a separate local test pin. The [Rust test](../../consensus/src/delta.rs)
extracts the footer, recomputes
the [bank delta](solana-bank-binding.md) and derives the 197-byte fill
record from the approved route. All 11 single-change omissions failed.
The 20 live images consumed 326,111 hash input bytes and 640 BLAKE3 XOF
output blocks. These count hashing work, independent of archive compression.
The [bank receiver](../../panzk/research/bank/receive.py) also needs the
changes when checking its arithmetic proof. Saving that proof alone cannot
replace the archive. Recheck an independently authenticated later credit
if policy permits, otherwise leave the claim pending.

This test assumes accepted blocks, deployment policy and the bounded
signed-difference assumption. It verifies neither finality nor a link
between the two chains. Reusable facts authorize no additional spend.
