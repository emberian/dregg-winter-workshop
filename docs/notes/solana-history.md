# Spending from an earlier execution block

Run `scripts/check-solana-intents --forward` for one fresh funded order.
The default `SOLANA_HISTORY_LINKS=64` selects a retained head 64 blocks
after publication. Set it to zero for the direct checkpoint control.
These are alternative histories on local Osaka Anvil and signed LiteSVM.
The maker reserves funds once before the fork. The bank in each branch
can reach only one terminal state.

## Authority

The [reader](../../dreggference/web/scripts/solana-exit.mjs) reads the
paid head directly from the running private node, pins the chain and vault
from the approved order, checks its deployed runtime and derives its code
hash from the local artifact. It ignores the generator's publication pin.
For the discarded timeout fork the capture process retains the head before
reverting. Both use test administration to populate the 132-byte DRGXCP01
account owned by the configured checkpoint program. There is no Ethereum
consensus verifier in this test. The checkpoint provider is trusted for
chain selection, execution validity, policy binding and finality. A
dishonest provider can break settlement. A missing archive can stall it.

The [wire cursor](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence/history.rs)
starts from the retained hash. DRGXCP01 has no height or clock fields.
The first Keccak-checked Osaka RLP header commits to both. Each next
header must hash to the previous parent, have height exactly one lower
and an earlier timestamp. The same checks cover the final edge into
the header embedded in the proof. The existing receipt verifier still
checks the fill in that block or its direct parent, the immediate note
publication, the vault account, runtime, scope and insertion path.
The refund verifier requires actual absence of the order's fill key
after expiry. Neither elapsed local time nor an older header alone pays.
The origin binds the adapter's singleton result to its own reservation.

## Relay and restart

The [SDK](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/adapter/history.rs)
checks the link budget before archive lookup. The paying host checks the
entire response and order before submitting the first page. Opcode 7
creates the first cursor state from the checkpoint. Opcode 8 advances it.
A page is either raw RLP lists or a zero marker followed by byte deltas.
Each delta carries a big-endian u16 header length, a u8 count and sorted
non-overlapping patches (big-endian u16 start and length, then bytes).
The page starts from zero. Newly exposed bytes are zero. The adapter
reconstructs and hashes the complete original RLP at every step. Packet
boundaries reset compression and never reset the 64-link budget.

Only the ephemeral cursor key can advance or close it. After a lost reply
the sender compares the complete adapter-owned account to the expected
states from the regenerated plan. An observer can use the cursor read-only
for evidence at the current height. The cursor does not authorize an
outbox payment and cannot initialize another walk. A replacement can
start fresh from a retained tip. Losing the cursor key strands its rent.
The witness upload uses a separate key. A failed final close rolls back
the payment. A fresh terminal bank read recovers the opening even after
both temporary accounts have closed.

The SDK caps raw headers at 3,600 bytes, delta headers at 1,024 bytes
and sends at most 32 headers per packet. The wire walker accepts up to
4,096 bytes per header. There is no arbitrary-length history support.
The retention policy must leave a suitable tip available until a walk
can start. Two unrelated proofs under one cursor can share a prefix if
the relay stops at both heights. The two alternative branches below
have different tips and share no verification work.

## Persvati measurements

Two independent fresh Everyday80 orders used 64 descendants per branch,
each with one unrelated successful ETH transfer. These modest blocks
change the state and transaction roots. They are not a sample of mainnet
traffic. Busy blocks with changing bloom filters can reduce compression.
Below are the second run's successful signed v1 messages plus signatures.
The raw control uses a clone of the funded bank and the same header bytes.

| Operation | Packets | Signed bytes | Total CU | Peak CU | Base fee in lamports |
|---|---:|---:|---:|---:|---:|
| Paid walk, raw | 13 | 42,752 | 149,796 | 11,915 | 130,000 |
| Paid walk, delta | 4 | 12,090 | 168,418 | 57,679 | 40,000 |
| Absence walk, raw | 13 | 42,883 | 149,963 | 11,945 | 130,000 |
| Absence walk, delta | 4 | 12,200 | 168,717 | 55,407 | 40,000 |
| Reserve through payout, delta | 8 | 18,658 | 248,915 | 73,075 | 75,000 |
| Reserve through refund, delta | 7 | 16,833 | 217,234 | 55,407 | 65,000 |

The largest signed packet was 4,001 bytes. Whole rows include reserve,
four archive pages, one witness upload for payout, the terminal packet
and cursor close. A refund fit inline. The first run cost 247,558 and
215,877 CU respectively. With `SOLANA_HISTORY_EMPTY=1`, empty descendants
took three delta packets per walk. Fees exclude failed controls, priority
bids, checkpoint authentication, and all ETH costs.

The 149-byte cursor locked 1,407,160 lamports and the 4,576-byte paid
stage locked 23,896,320. Closing both returned that rent. The terminal
PDA retained 3,723,640 for payout including 345,440 for growth, or
3,378,200 for refund. The selected solver gained exactly 5 test SOL on
the paid branch. A fresh process read the opening from that reservation.
Chrome withdrew 100 wei at position 5 on the original vault using nine
local transactions and 101,632,542 gas. On the other branch the maker
recovered the full principal.

The tests reject a missing response, too small a budget, a changed
header, wrong owner, wrong scope, wrong final height or time and stale
page retries. They exercise abort and rent recovery, resume after each
lost page reply, failed-close rollback and replay with fresh signatures
including the complete re-upload. Reproduce the wire checks with
`cargo test --offline --locked -j2 -p dreggference-wire --features row-lab --lib solana_fill::evidence::`.
