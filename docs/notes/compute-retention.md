# Which encrypted payout records can an operator retire?

16 December 2026 · hbox · local R1 Everyday80 · D12 Pool5 · market path at 0ae3102f2

**Keep the complete attempt until the ordered host resolves it.** If
the host confirms the original settlement, receipt recovery can proceed
from the operator's baseline records, pinned provider and the matching
2,420-byte signature. A different valid signature over the same earned
payment can describe a different effect.

## Independent wallet follow-up

With `DREGG_TEST_OPERATOR_WALLETS=1` at purchase, the same probe reads
the operator's private wallet directly on the test host. It additionally
checks that omitting that key fails. The credential file is 41 bytes in
addition to the original baseline. Both completed and interrupted orders
passed 23 checks per role, 92 across four roles. The combined randomized
attempts ranged from 529,595 to 536,641 bytes **per operator**. These are
receipt-only retention tests. They do not include the active seat,
admission journal or any copies required to resolve disputes.
See [the compact host run](compute-host-compact.md).

## Paired decisions

Consider losing a signature while keeping both proof files. A crash
immediately before submission and a lost reply after commitment can leave
the same operator files. Ask which result the operator can reconstruct
in each case before looking at the host.

| Observed authority | Retained evidence above baseline | Fresh encrypted-payout process |
|---|---|---|
| Open, no signed final decision | Original proofs | Refused, even with the valid PayWord |
| Open, agreed final tick | Original proofs and keyed claim tag | Recreated the exact signed intent before submission |
| Open, agreed final tick | Claim and tag only | Proved a new spend and signed a different effect |
| Open, agreed final tick | No proofs | Rebuilt both proofs and signed a different effect |
| Committed | Original proofs and keyed claim tag only | Refused to attest the terminal |
| Committed | Original intent only | Recovered the exact 32-byte terminal, no new debit |
| Committed | Original proofs plus a regenerated valid signature under the original filename | Refused, then recovered when the original signature was restored |

The difference comes from [compact collection](../../dreggference/crates/dreggference-node/src/market/compact.rs).
An active witness lets the operator build a candidate. Its signed intent
binds the predecessor, reservation, channel, payment and specific new
effect. Randomized outputs can change that effect. The spent path instead
checks the host's accepted effect against an already retained signature.
It cannot manufacture evidence of a prior decision from a later signing
operation. These observations refine the [frozen predictions](compute-exit-model.md)
and extend the [registered-service retention study](receipt-retention.md)
to an encrypted handoff.

## Exercise the same authorities

Use the [compact order setup](market-node.md), a private, unused test
directory for each command, and an otherwise idle, completed order.
Keep the operator and ledger files private. A completed
`scripts/check-compact-order` fixture has moved each attempt to
`43.attempt` or `45.attempt`. That layout is required.

```sh
umask 077
swarm-build taskset -c 6,7 scripts/check-compact-order trial finish
swarm-build taskset -c 6,7 scripts/compute-retention trial retention
```

[The probe](../../scripts/compute-retention) consumes real retained
records. It launches a new private loopback payout host and a fresh
operator process per decision. It checks every ordered snapshot pin,
takes the actual terminal from the cold recovery, and replays the
historical prefix ending immediately before that terminal on another
isolated copy. An active attempt exits 76 after writing the intent,
before submission. All refusals must exit 1 with empty stdout. Both the
copied and original ledger heads must remain unchanged. Temporary
branches are removed after the run. Only aggregate data goes into the
report. Never use this test to roll an authoritative ledger backward.

## Measured retention

On a completed order with one paid group on 43 and three on 45, the
44 cold-process checks took 13.03 s with 63,992 KiB peak process RSS.
Each provider recovered its original terminal without buyer files.
The first terminal was before the other operator's later withdrawal.

| Worker | Channel outputs | Operator baseline | Pinned route | Signed intent | Proof and tag bytes omitted |
|---|---|---:|---:|---:|---:|
| 43 | Proceeds and refund | 6,943 | 88 | 2,420 | 532,953 |
| 45 | Exhausted, proceeds only | 6,943 | 88 | 2,420 | 532,291 |

The route size depends on the endpoint. Counts omit filesystem metadata,
directory names and the separately supplied leaf and expected tick. The
baseline includes master, key, reservation, acceptance, capacity, channel
opening, earned frame and credit. Removing each file separately prevented
this command from recovering a committed terminal. This is the direct
reader's dependency set. For example, a signer may regenerate its derived
key from its retained master. The test does not prove a minimum storage
bound.

Removing the host's grant, signed final decision or predecessor snapshot
also stopped recovery. The probe provisions a fresh trusted host identity
for each isolated branch. That does not authorize repinning a live provider.
The fixtures still rely on the ordered host, protected checkpoints, static
clock and test wallets. In this run DREGG_LOCAL_WORKER selects the
hardcoded PRF for 43 or 45. No independent wallet secret or backup is
included in the byte counts. Successful terminal recovery says nothing about
future admission, proof challenges, audit requirements or delivery of the
buyer's result. Never discard records needed by those consumers on the
strength of this test alone.
