# What the receiver can conclude

15 December · [Named order](../solana-exit.md) · [Worker exits](../solana-short-close.md) · [Local Agave](../solana-agave-wallet.md)

**An acceptance claim needs a named verifier, its exact inputs, and the
authority for each input.** A successful local payment establishes the
behavior of that particular run. Each table row below gives the point
where stronger reasoning stops and the consumer that needs it.

## Checked now

| Question | Evidence and conclusion | Premises still needed |
|---|---|---|
| Does the public lease receipt preserve the split and both locations? | [ShortReceipt.lean](../ShortReceipt.lean) proves canonical 7-byte decoding, exact admission, no u64 overflow, conservation, zero suppression, position bounds, timeout eligibility and constructive `DurableEffect.Adequate`. Covers every admitted price, tick, lease length, funding index and successful D12 append. | The funded lease, deployed program, PDA and 145-byte prefix are fixed and authenticated. No hash theorem or compiled-ELF equivalence is assumed proved. |
| Can the owner withdraw again from a previously located output? | `spendable_iff` requires the exact position and an explicit absent-marker result. The SDK checks owner, inclusion and spend status. The signed test reopens each note after withdrawal. Inclusion still holds and the spendability check fails. | Correct output-nullifier derivation and same-bank authenticated lookup. A new transaction can win a race after the read. |
| Can the historical reader prune processed pages? | [CursorReplay.lean](../CursorReplay.lean) proves split and resume equivalence, policy preservation, bounded links, exact distance and final edge order. `query_after_resume` gives the same queried header as [HistoryQuery.walk](../HistoryQuery.lean) under binding of submitted hashes. | Retained tip, prior confirmed step, exact authenticated cursor and remaining archive. The theorem begins after decoding. No claim of Keccak, RLP, packed-delta decoder or SBF refinement. |
| Can a failed root publication leave the solver out of pocket on this route? | [Atomic generator](../../../dreggference/scripts/solana_fill_evidence.py) runs a forced second-call failure on a local fork. Logs, vault storage root and ETH balance show rollback. The successful V5 receipt authenticates all three vault events together. | Gas is still spent. The existing separate fill ABI remains usable. Its interrupted calls have no such atomic guarantee. The experiment does not prove a Jaune-to-runtime simulation. |

## Reproduce the implementation comparisons

The [recovery check](../check-recovery.sh) includes both new Lean modules.
For the focused checks, use a warm workshop build and the pinned Lean,
Rust and Foundry tools. From the workshop root run

```sh
docs/notes/check-short-receipt.sh
# Choose a current dreggference_wire build with alloc or fill-evidence.
WIRE_RLIB=/absolute/path/to/libdreggference_wire-HASH.rlib \
  python3 -B docs/notes/check-cursor-replay.py
```

The lease check generates **30,464** observations from the executable
definitions used by Lean and compares the [actual Rust writer and SDK
reader](../../../dreggference/crates/dreggference-sdk/tests/short_receipt.rs).
9,408 were admitted. The rest include early timeout, ticks beyond the
particular lease and insufficient tree space. The two prices for each
length are 1,000 and the maximum integral price that fits u64 total.
Funding indices 0 and 2 test placement before, at and after the input.
With first output at 3, 6,912 checks compare Lean to actual wallet calls
on a depth-12 tree with absent, spent and unknown markers. The
`entitlement` theorem links the observed index to ownership, positive
amount, conservation and unspentness given the authenticated record,
owner/path correspondence and a sound negative spent lookup.
The [cursor comparison](../check-cursor-replay.py) uses a real Osaka V5
receipt and 64 synthetic descendants, compares every byte of all 64 Rust
states and checks resumption after each step. These finite comparisons
are regression tests. The quantified proofs are about the Lean functions.

## Can a restart reverse an economic decision?

[ResumedSettlement.lean](../ResumedSettlement.lean) derives the parent
path from the decoded resumed cursor. It composes this path with
[FinalityCut](../FinalityCut.lean) for a fixed order. Folding committed
transactions over a single fill key establishes persistence even in the
presence of reverted calls. A timely atomic V5 fill and a strict gap
after expiry cannot both be accepted under one retained tip and the
same admitted history. The two control histories differ at the deadline.
One commits and the other rolls back. The clock, causal bank transition,
binding lookup and projection of actual EVM receipts into committed
actions are explicit premises. The theorem does not validate a tip,
establish a signature's meaning, or convert event bytes into an action.
Both the cursor and payment lemmas run under the standard axiom gate.

## Decisions still taken on trust

| Paying consumer | Current deciding input | Evidence needed to remove that trust |
|---|---|---|
| Solana forward adapter | Read-only DRGXCP01 owned by the configured local checkpoint program. Lair separately checks a local ML-DSA signature on that same tip and the bank acknowledgement. | The checkpoint writer must verify a pinned consensus succession and payload argument. A correct historical walk cannot turn an arbitrary tip into a finalized one. Measure acceptance on SBF and require rejection of the same valid receipt under another policy. |
| Reverse ETH escrow | [ReverseOrigin.publish](../../../dreggference/scripts/ReverseOrigin.sol.in) admits a root from its authority. The browser validator run reads a locally finalized marker by RPC. [Agave replay](../frozen-bank.md) and [PanZK bank proofs](../panzk-bank.md) are separate routes. | Replace the signer admission with an actual on-EVM decision binding network, validator history, deployment, bank, outcome PDA and exact leaf. Change each public input while preserving the others. A later credit can re-expose a marker but cannot spend an escrow twice. |
| Cold Lair and wallet | The controller consumes a pinned, nonforking archive. The wallet trusts the bank for its reservation read and uses a simulated key. | Demonstrate independent guard custody and verify replay against an authenticated bank. Prove the committed program's marker and opening writes imply the intended deposit, including late rollback, upgrades and the exact Clock supplied to execution. |
| Worker and buyer | An independently accepted live tree plus a spent-state read. One slot left cannot hold two nonzero outputs, as `last_slot` proves. | Reserve sufficient capacity or implement a different exit before promising unconditional collection. Prove actual host enablement under CU, rent and scheduling conditions. |

An unresolved row is a constraint on the claim a consumer can make.
For example, a verified bank proof in a native process does not let the
EVM escrow call a signer-published root trustless. Benchmark the actual
acceptance instruction and retain the rejected alternatives alongside
the successful receipt.
