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

The two explicit signing operations have the following arguments.

```text
payword-settlement settle PACKAGE JOURNAL RPC KEYPAIR PROGRAM VERIFIER POLLS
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
  leaves the stage intact. With an aged-out root, close the old stage,
  refresh membership, and prepare a fresh job if the input is unspent.
  Use a fresh journal for the new proof.

The [journal](../../dreggference/crates/dreggference-node/src/chain/payword.rs)
locks concurrent writers and binds the job and payer. It persists signed
bytes and the last valid block height before sending. A lost reply first
triggers signature history lookup. While the blockhash is valid, retries
reuse identical bytes. A missing result past the validity window at
finalized height surfaces an error. Resuming checks the confirmed bank
and follows its exact next write offset. An occupied nullifier by itself
cannot determine who won. Only successful confirmation of this job's
consumer signature produces a payment receipt. A subsequent invocation
checks that receipt again and fails if it disappeared. Confirmation can
roll back. This adapter confers no remote finality.

## Local measurements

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
