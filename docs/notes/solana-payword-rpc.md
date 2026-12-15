# Recover a Pool5 inference payment after restart

A worker can collect with the latest cumulative tick. A payer can recover
an abandoned channel from its opening and payer credentials once its
expiry slot arrives. Both produce a proof about **the same input note**.
They compete for one nullifier. Ticks remain admissible after expiry until
someone consumes that note. This is a race, with no guarantee that a
payment submitted before expiry wins.

The [native funding observer](../../dreggference/crates/dreggference-node/src/inference_funding.rs)
checks the live opening and backing. The worker retains its tick frame
and the payer retains its own opening. Market's
[settlement package](../../dreggference/crates/dreggference-node/src/paid_service/job.rs)
couples the proof with encrypted deliveries. Save it with
`SettlementPackage::save_new` before signing. Keep this file and the
journal in a private directory. The sponsor can operate on the saved
package without the note witness. The pool stores output commitments,
so retain the delivery bytes and arrange delivery separately. A memo
digest alone cannot recover a note. A single-output discovery hint may
need refreshing if the expected append index moves.

## Key registration

For a depth-12, 16-tick deployment use
`dreggference_sdk::pool_tab::payword::sbf_key_digest()` for the pool
and observer, and `prove_sbf` for the corresponding transcript.
`Route.vk` is the address of a frozen key account at the pinned verifier.
The VK payload is 2,810,064 bytes. Above 2,790,000 bytes the program
hashes the two ordered halves separately. The ordinary host PayWord
helper hashes all bytes in one shot. This changes proof challenges.
A host proof under that digest can self-verify while being unusable
on SBF. The signed test compares the actual frozen account to the SDK
pin. The host test rejects the alternate digest and a changed recipient.

## Driver

The [separate command](../../dreggference/crates/dreggference-node/src/bin/payword-settlement.rs)
has an offline mode. It checks the saved envelopes against the memo
digest and verifies the full proof locally. It cannot establish the
current slot, funding or absence of a competing spend.

```sh
payword-settlement verify PACKAGE
```

Initialize **one private sponsor journal per payer**, shared by all jobs.
Supply the payer's base58 public address. Only the local operator with
write access to the journal should set its limit. Both limits below are
absolute totals in lamports. Repeating a limit increase is idempotent.
Initialization refuses to overwrite existing history.

```text
payword-settlement init JOURNAL PAYER_ADDRESS SIGNATURE_FEE_LIMIT_LAMPORTS
payword-settlement status JOURNAL
payword-settlement raise-limit JOURNAL PAYER_ADDRESS SIGNATURE_FEE_LIMIT_LAMPORTS
payword-settlement observe PACKAGE JOURNAL RPC PROGRAM VERIFIER
```

Status reports aggregate exposure offline. Observe reads the matching
attempt and queries the trusted RPC. It needs no payer key, makes no
changes and never sends a transaction. Keep the full journal local even
during observation. It can contain signed packets for unrelated jobs.
Delegate monitoring with [ServiceWatch](../../dreggference/crates/dreggference-sdk/src/service_watch.rs)
instead of sharing this file. A late claim now records submission across
encrypted watcher handoffs. Rechecking a changed cursor can suggest a
retry but confers no spending authority.

The two explicit signing operations have the following arguments.

```text
payword-settlement settle PACKAGE JOURNAL RPC KEYPAIR PROGRAM VERIFIER POLLS [PREFIX_PROOF]
payword-settlement close-stage PACKAGE JOURNAL RPC KEYPAIR PROGRAM VERIFIER POLLS
```

Use a trusted RPC, a local fee payer, and independent base58 deployment
pins. The client refuses mainnet. The cluster must support the 4 KiB
v1 wire, inline compute limits, and the installed verifier and pool
programs. This local exercise made no live submission and establishes
no devnet feature availability. The driver uses one signature and a
1.4M CU limit per packet without a priority bid. The poll budget bounds
iterations. A pending packet may require multiple polls. A nonterminal
exit leaves the same journal usable on restart.

* **Settle** drives either collection or timeout according to the proof.
  It verifies the package before signing, checks genesis and pool scope,
  the frozen VK, nullifier, pool root and proof profile, and waits for
  refund eligibility. It builds stage writes, selects cranks from the
  confirmed stage header and invokes opcode 102 after verification.
* **Close-stage** reclaims the writer's temporary stage balance. Channel
  recovery requires its own timeout proof. An unresolved spend is checked
  before closing. Cancellation does not rebroadcast it. A packet already
  sent can still land.
* A successful consumption closes the stage by CPI. A failed attempt
  leaves the stage intact.

### Recover an evicted root

Keep the same package, sponsor journal and stage. The offline `verify`
command prints the proven pool root in base58. A public mirror can look
up its old leaf count N in the pool’s append history, then write the raw
1,192 bytes returned by `SparsePool5Tree::prefix_proof(N, &root)` to a
file. To compile it offline from scratch, provide a file of concatenated
32-byte commitments in append order starting at leaf zero. This builds
an in-memory mirror. The command locates N automatically and writes a new file.

```sh
payword-settlement prefix POOL_ROOT COMMITMENTS PREFIX_PROOF
```

Pass that path as the final `PREFIX_PROOF` argument on each
`settle` invocation. This requires a program with
[public prefix verification](pool5-path-refresh.md#recover-a-spend-after-eviction).
No opening, note credentials or new proof from the wallet are needed.

The driver reconciles pending signatures first. Before signing a fresh
packet it checks the suffix against the live pool. The suffix travels
in the ordinary consumer packet, including when that packet also runs
the final verifier crank. If the selected checkpoint also expires, replace only the
suffix. A spent nullifier still stops collection. The recovery depends
on access to public append history and does not deliver output notes.

### Exposure and recovery

The [sponsor book](../../dreggference/crates/dreggference-node/src/chain/payword/risk.rs)
groups attempts by deployment, scope, pool and channel-derived nullifier.
A regenerated proof has its own stage under the same obligation. Another
attempt must wait for the previous one to close. Different payers see the
same obligation ID in `verify` but maintain separate budgets. There is no
cross-device lock or guarantee of a unique sponsor. This assumes trusted
local storage with no rollback, one book per payer and a trusted RPC.

Under the local one-signature schedule a fresh ticket consumes 5,000
lamports. The driver also sets aside one 5,000-lamport cleanup packet per
active stage. In the compact run below the 108-packet collection
needed a limit of at least 545,000 lamports. It charged 540,000 and
released the remaining 5,000 on confirmation. The 109-packet timeout
required 550,000 including cleanup. The older 159-packet run needed
800,000. These are sample budgets. Recheck the arithmetic with
`python3 -B scripts/check-evidence-costs.py`. A failed close spends its reservation. A retry
may need an explicit limit increase. **This bounds modeled signature
fees only.** Budget separately for temporary stage rent, permanent spend
markers, other account costs and any changes to the local fee schedule.
A limit does not fund the account or establish compensation.

The [driver](../../dreggference/crates/dreggference-node/src/chain/payword.rs)
locks the book and persists the ticket serial, signed bytes, validity
window and fee exposure in one atomic replacement before broadcast.
While the blockhash is valid, a lost reply can replay identical bytes
without an additional ticket. A missing status past finalized expiry
raises an error and retains the charge. Resume from the exact confirmed
write offset. A later history result can still recover a receipt.

An occupied nullifier cannot tell which proof won. Confirmation requires
this attempt's successful consumer signature and the expected program's
spend marker at the derived address, with matching pool, nullifier, slot,
bump and record shape. Resuming a confirmed attempt checks both again.
An unchanged read-only observation leaves the book untouched. Run
`settle` with the same package to record a recovered payment. RPC
confirmation can roll back. It does not establish remote finality.

## Local measurements

After 208 unrelated deposits evicted the original root, the same
collection proof settled with the refreshed suffix in a 1,823-byte
packet at 591,882 CU. The final crank and opcode 102 stayed together.
The ordinary packet in that run took 631 bytes and 449,719 CU. The
208 deposits were a separate stress control.

### Current D12 packet schedule

A fresh Everyday80 D12 job uses the 8,192-byte shared prefix in
[`CompactPlan`](../../dreggference/crates/dreggference-sdk/src/pool_tab/compact.rs).
The prefix lets verification begin before the remaining proof arrives.
Each confirmed header tells the next writer how much scratch the verifier
has retired. The driver appends proof bytes there, sharing a packet with
the next crank where possible. The tree opening requires the entire
suffix. A restart derives the stage address again from the same proof,
route, statement and payer, and resumes from the observed byte cursor.
A direct stage or the larger shared prefix can also resume. Standard128
retains a separate full-upload schedule.

The last Everyday80 crank and opcode 102 share a packet. The SDK uses
the stage header and nine bytes of the saved proof to predict that step.
The verifier checks the staged bytes and the application checks the
receipt by CPI. If the consumer fails, the final crank rolls back too.
The sponsor can retry or close the incomplete stage with its original
writer. The scheduler never infers a payment from its prediction.

### Signed D12 results

One local run with the [compact verifier](solana-factorings.md)
used the following single-signature packets, including every crank
and fused terminal action. The active small head locks 3,520,033,600
temporary lamports in a 692,792-byte account. Peak signed size was
4,096 bytes. The 5,000-lamport signature price assumes no priority bid.

| Path | Proof B | Packets | Total CU | Peak CU | Signature fees |
|---|---:|---:|---:|---:|---:|
| Collect | 261,466 | 108 | 89,802,334 | 1,163,719 | 540,000 |
| Timeout | 264,490 | 109 | 89,774,115 | 1,163,719 | 545,000 |

Collection used four setup packets, 89 further crank calls and 15
write-only packets. The last crank shared opcode 102. The charged
terminal packet was 631 bytes and 428,171 CU. Timeout added one more
write-only packet and used 598 bytes and 359,933 CU for its terminal.
Keep one more 5,000-lamport cleanup ticket available. The closure
control used 217 bytes and 137 CU.

For the identical collection proof the full upload took 157 packets
and 89,613,283 CU through verification alone. The larger 128 KiB head
took 94 and 89,637,611 CU, with 67 writes sharing a crank. It reserved
4,144,264,000 lamports. This is a transport saving. Weight computation
and equality expansion still cost 55,330,751 and 22,266,362 CU in
the full-upload control. The separate VK registration took 737 packets,
2,980,501 signed bytes, 5,653,602 CU and 702,993 peak CU. None of the
warm costs includes registration, deposits, competing proofs or retries.

### Driver timing and calls

The [session](../../dreggference/crates/dreggference-node/src/chain/payword/session.rs)
pins the endpoint's genesis and pool scope once per `run`. It caches the
job digest and upload plan for that invocation. Restarting, calling
`step` directly or switching to `close` repeats the cluster check. Every
new packet still reads the confirmed bank at or beyond the previous
confirmation slot. A strictly increasing stage write may share a recent
blockhash for fewer than eight slots after acquisition. Pure cranks
request a blockhash every time because identical instructions on the
same hash would produce a duplicate signature.

The [transport tests](../../dreggference/crates/dreggference-node/src/chain/payword/session_tests.rs)
exercise two consecutive signed uploads through loopback RPC. One initial
status miss and two confirmations take ten RPC calls, two submissions
and 100 ms of requested sleep. A fast run probes immediately. Repeated
pending results back off from 100 ms to 800 ms. A run learns the last
missed probe time, capped at 700 ms, as a delay before the next packet's
first probe. It halves that delay on first-hit confirmations and drops
it below 100 ms. With a simulated 400 ms confirmation delay this takes
four, three, then two status calls per packet. Each first hit on a fast
bank reduces the delay again. An early miss cannot trigger a second
broadcast. A restart still checks the recorded signature before retrying
the saved bytes.

For a fresh uninterrupted settlement with `N` packets, `H` blockhash
requests and immediate confirmations, the driver uses `3N + H + 3`
RPC calls. Each packet requires a bank read, broadcast and status.
The remaining calls check genesis, the frozen key and the final spend
marker. On the historical 159-packet schedule below, assuming one slot
per packet, 69 consecutive writes require nine blockhash requests.
The resulting model gives 579 calls including the spend marker, down
from 955 without that check. The deterministic scheduler test eliminates
the old 71.55 seconds of mandatory sleeps over 318 ideal polls. These are
call and timer counts. Network latency, confirmation delays, disk sync,
RPC backoff and root turnover can still dominate real completion time.

### Split-terminal reference

One Everyday80 run of the signed [LiteSVM exercise](../../dreggference/crates/dreggference-sdk/tests/pool5_payword102_and_relayer_litesvm.rs)
used real Token-2022 deposits and the compiled verifier and Pool5 programs.
At slot 501, one slot after expiry, the payee collected 5,000 and the payer got a
7,000 change commitment. A second abandoned channel returned 8,000.
The test compares the reconstructed roots, checks the nullifier, and
rejects a premature refund, recipient substitution and refund after
collection. The sponsor closed the losing refund stage for one 217-byte
packet and 135 CU. Its balance rose by the full stage reserve less the
signature fee. Both successful stages closed atomically. These are private outputs. The separate depth-two exercise
also covers a subsequent token withdrawal.

| Operation | Proof bytes | Signed bytes | Signed v1 packets | CU | Peak CU |
|---|---:|---:|---:|---:|---:|
| Reusable key registration | — | 2,980,501 | 737 | 5,649,769 | 702,994 |
| Collect including opcode 102 | 263,818 | 302,739 | 159 | 89,783,575 | 1,162,544 |
| Refund including opcode 102 | 258,130 | 296,928 | 157 | 89,573,551 | 1,162,544 |

The largest signed packet was 4,096 bytes. Totals exclude pool setup,
deposits, failed controls and retries. The 260-row schedule applies only
to the exact profiled Everyday80 digest. It took 89 cranks after upload,
down from 177. Weight evaluation alone fell from 64,489,118 CU to
59,434,446 CU with the larger crank and then to 55,294,682 CU with
the [five-product GF192 kernel](solana-row-compiler.md). Proof lengths vary. The collection upload included the
first crank in packet 69. A separate packet consumed the receipt.
The temporary stage reserved 653,328 scratch tail bytes in addition to
the proof and verifier state. This is a different circuit from the
[private browser transfer](solana-terminal.md).

With both compiled program paths supplied via `DREGG_PROGRAM_SO` and
`DSIG_SOLANA_SBF_SO`, the scoped checks are

```sh
export DSIG_THREADS=2
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm -- --include-ignored --test-threads=1 --nocapture payword_d12_sbf_collection_and_timeout litesvm_sbfv3_opcode102
cargo test --locked -j2 -p dreggference-node --lib -- chain::payword --include-ignored --test-threads=1
cargo test --locked -j2 -p dreggference-node --bin payword-settlement -- --include-ignored --test-threads=1
```

The node tests use loopback JSON-RPC with scripted account data and real
signatures. The ledger test runs compiled SBF separately. Neither check
establishes that a public validator will accept or land a packet.
