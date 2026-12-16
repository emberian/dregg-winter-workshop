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

The SDK measures the signed v1 capacity for the creation packet and
the continuation packets separately, caps delta headers at 1,024 bytes
and sends at most 32 headers per packet. The wire walker accepts up to
4,096 bytes per header. There is no arbitrary-length history support.
The retention policy must leave a suitable tip available until a walk
can start. Two unrelated proofs under one cursor can share a prefix if
the relay stops at both heights. The two alternative branches below
have different tips and share no verification work.

## Resuming when the archive has pruned the prefix

Before submission retain the predicted 149-byte state for the pending
page as well as the last confirmed state. Keep these with the original
intent, chain and deployment pins, target height, remaining budget and
cursor key in the relay's durable journal. The SDK leaves persistence and
bank authentication to the caller. A missing account can mean that the
transaction already settled and closed it. Read the reservation first.

Use `Walk::remaining` with the original plan when available. To regenerate
a suffix use `Walk::resume` with the predicted cursor matching the
confirmed account. The address, owner and full bytes have to match.
The caller must obtain its prediction independently of the account
read. Only the remaining headers and target evidence are needed. A
completed cursor triggers zero header fetches. The transport can change
at a confirmed page boundary. Recheck the exact order before submission.

The signed test withholds every consumed header from the restart
callback, regenerates each subsequent page, and on another fork switches
transport after page one. It compares all reached cursor bytes. This
simulates loss of the reply and access to the prefix within the test.
It does not simulate losing both durable predictions or the signing key.

## Terminal handoff and rent

Use `Walk::settlement` to get the verified target pin and a relay that
uses the history account as its checkpoint. The payer, history cursor
and result must be distinct. Use the usual claim or refund planner
before signing. For the final local packet `Walk::reclaim` returns
`Reclaim::Combined` with a new packet and three required signers or
`Reclaim::Separate` with the follow-up close and two required signers.
It leaves the input unchanged and refuses an oversized base settlement. The signer grants this transaction writable
access to its own cursor. The initial checkpoint stays read-only.
A successful combined close pays both temporary balances to the fee
payer, who may differ from the original sponsor. Check the recipient
before co-signing. To keep serving other facts at this height, leave
the cursor open and use the ordinary terminal packet.

If the third signature and close will not fit, confirm settlement before
signing the separate close.
Use the new adapter binary for combined closes. The older binary expects
a read-only history account and can only use separate closes.

### Current local run with 64 nonempty descendants

| Operation | Packets | Signed bytes | Total CU | Peak CU | Base fee in lamports |
|---|---:|---:|---:|---:|---:|
| Paid walk, raw | 11 | 42,190 | 148,787 | 14,143 | 110,000 |
| Paid walk, delta | 3 | 11,650 | 167,946 | 57,791 | 30,000 |
| Absence walk, raw | 11 | 42,321 | 148,954 | 14,179 | 110,000 |
| Absence walk, delta | 3 | 11,760 | 168,245 | 57,683 | 30,000 |
| Reserve through payout, delta | 6 | 17,860 | 249,233 | 72,520 | 60,000 |
| Reserve through refund, delta | 5 | 16,021 | 216,361 | 57,683 | 50,000 |

Combined settlement saves one fee payer signature and one packet
compared with separate cleanup. Temporary rent at the paid step was
24,551,640 lamports across the two accounts. The cursor alone used
1,407,160. Recording the opening in the permanent PDA cost another
345,440. The tests fail the last instruction after the first close,
check rollback of both accounts and the reservation, retry successfully,
then recreate the entire history and evidence upload on a fork and
confirm that the principal cannot move again. Direct and one-link
controls also passed. No remote finality, checkpoint fees, failed
control transactions or priority bids enter this measurement.

## Independent review checks

Kimi identified the manual cursor-to-checkpoint handoff and the gap
between principal movement and rent recovery. GLM recommended explicit
signer sets, suffix-only planning and exact packet limits. The signed
tests compare a separate close on a fork with a combined close, serialize
a padded shape at exactly 4,096 bytes, switch to separate cleanup one
byte later, and refuse an oversized base packet. Only genuine unpadded
terminal evidence is executed. The 64-block run's largest signed packet
was 4,063 bytes.

Two review predictions failed inspection. The adapter recognizes its
own cursor as historical through program ownership. Writable promotion
with its signature succeeded on both branches. Also, `Cursor::check_target`
hashes the target header and checks its height and time before the ordinary
evidence verifier runs. The wire regression covers mismatched final edges.

Still open are measurements on dense archived blocks, a compute-aware
transport choice and durable relay key recovery. The current byte budget
and 32-header SDK cap are not a proof of peak CU for every possible page.
The experiment uses a 1.4M CU limit. Retain raw transport and reprice
when many header fields change. An unavailable archive suffix still
blocks this route.

## Earlier measurements with packet sizing and separate cleanup

With one unrelated transfer in each of 64 blocks, the last page in the
earlier four-packet delta plans carried one header. Measuring actual
v1 overhead yielded 3,693 bytes after the creation opcode and 3,815
after the continuation opcode. Both include room for two signatures
in the 4,096-byte transaction. A signed continuation hit 4,096 exactly.

| Operation | Packets | Signed bytes | Total CU | Peak CU | Base fee in lamports |
|---|---:|---:|---:|---:|---:|
| Paid walk, raw | 11 | 42,190 | 148,812 | 14,148 | 110,000 |
| Paid walk, delta | 3 | 11,652 | 167,955 | 57,793 | 30,000 |
| Absence walk, raw | 11 | 42,321 | 148,979 | 14,184 | 110,000 |
| Absence walk, delta | 3 | 11,761 | 168,254 | 60,286 | 30,000 |
| Reserve through payout, delta | 7 | 18,104 | 246,261 | 70,884 | 65,000 |
| Reserve through refund, delta | 6 | 16,197 | 213,254 | 60,286 | 55,000 |

These are successful packets from a fresh order. Payer and cursor
co-sign history pages. The close returned the 1,407,160 lamports of
cursor rent. The paid stage locked and returned 23,307,040 lamports.
The recipient recovered and withdrew 100 test wei in a new browser
context. Different headers and receipt trie shapes affect the totals.
Adversarial and alternate fork controls are excluded from prices.

## Earlier fixed 3,600-byte page measurements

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
