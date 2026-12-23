# What makes a payment expensive on SBF?

A payment has at least three separate costs. The verifier key is registered
once per program and key. Every fresh proof needs its own bytes and cranks.
The application then consumes a receipt and moves funds. Temporary stage
rent can be recovered, while signatures and completed verification work
are sunk even when the intended payment later fails.

## The opening is most of the bytes

Run the
[SDK exercise](../../dreggference/crates/dreggference-sdk/tests/pool5_payword102_and_relayer_litesvm.rs)
for the measured proof census. With q uniform draws into 2^h leaves the
expected number of unique positions is

    D(h) = 2^h (1 - (1 - 2^-h)^q).

At one binary level the number of missing children is twice the number
of occupied parents minus the number of occupied children. Sum that
quantity up a tree to price its multiproof. The next committed codeword
uses the previous positions shifted down two bits. Its missing field
elements cost 4 D(h-2) - D(h) elements. Repeated draws and common paths
are already coalesced within each tree. The roots belong to different
codewords and their siblings cannot be interchanged.

For Everyday80 at depth 12, 195 draws across seven trees predict 15,594 B
of initial leaves, 65,499 B of missing inner field values and 176,998 B
of siblings alone. The first tree starts at height 18. The total 258,091 B
excludes the transcript prefix. This is a model of the current schedule,
not a lower bound for private payments. At Standard128 the same shape
uses 307 draws, 48-byte digests and 40-byte extension elements.

The flat depth-12 VK is 2,820,984 B. One roughly half-CU-per-byte hash
exceeds a 1.4M CU transaction before dispatch. Solana now hashes two
ordered immutable halves with length and side domains for keys above
2,790,000 B. Pools must pin the Solana digest from
`pool5_joinsplit_sbf_vk`. Use `prove_pool5_joinsplit_sbf` and
`verify_pool5_joinsplit_sbf` with that policy. The ordinary host and
EVM key domains are unchanged. The banked key instead costs 640,777 B.
Its SBF checker compares a bounded number of source and lowered blocks
per freeze step, reuses rotation correlations, and transposes overlapping
stride-336 address windows. This makes the circuit cheaper while leaving
the opening dimensions intact.

## What can be shared

The following are local signed v1 measurements. Sizes vary with proof
randomness. The stage totals exclude separate key uploads. Do not add
a finalization packet twice when it shares a crank.

| zkLean word + 16 Shout reads | Proof bytes | Upload through first | Cranks including first | Warm packets incl close | CU |
| --- | ---: | ---: | ---: | ---: | ---: |
| One statement | 103,860 | 27 | 6 | 32 | 6,053,151 |
| Four | 131,980 | 35 | 7 | 41 | 6,850,608 |
| Eight | 161,996 | 42 | 8 | 49 | 7,542,173 |

Eight cranks for eight statements sounds like one transaction each.
The actual average is 6.125 signed packets per statement. The shared
[packet planner](../../dsig-v2/crates/dsig-solana-wire/src/packets.rs)
counts init, growth, writes and freeze, including the inline CU limit
and all account keys. The SDK's `zk_batch_packets_v1` checks the ordered
public blocks against the caller's expectations before funding a stage.

## Other workloads

* [ML-DSA-44](solana-mldsa.md) has a public, reusable key expansion.
  Its prepared path pays for itself in CU on the second verification.
  It supplies one half of the dispute check. It does not prove a payment.
* The [CoReceipt test](../../dreggference/crates/dreggference-sdk/tests/pool5_coreceipt_cancel_litesvm.rs)
  funds shielded orders, then exercises cancellation and post-expiry
  reclaim. The public-terms flash fill it also covered was removed. A two-active-input, eight-slot
  consolidation is a separate proof check. The withdrawal spends the
  recovered notes directly.
* The [Spine test](../../dreggference/crates/dreggference-sdk/tests/svm_spine_vault.rs)
  exercises both outbox rails. The 14,848-byte header-fold evidence fits
  four packets. The payout checks the recipient, amount and root again
  at consumption. A failed last packet rolls back its verification step.
* [JSP2](solana-rows.md) uses a different, experimental proof and a
  separately funded native SOL pool. Its smaller opening cannot be
  substituted for the existing Token-2022 spend receipt.

## Applying two payments or exiting alone

The [funded pair test](../../dreggference/crates/dreggference-sdk/tests/support/funded_pair.rs)
branches from a failed Token-2022 transfer. It uses a common root, asset,
decimal scale and relayer. The program consumes one proof with two ordered
statements, recomputes each recipient binding, and applies both using the
ordinary debit code. The receipt count must match. Four distinct
nullifiers are mandatory, shared with the single-payment path.

On the successful branch the recipients got 80 and 130 and the relayer
got 20 + 30. Reversing order, changing the second recipient, reusing a
nullifier or redistributing fees to 21 + 29 all failed. A frozen second
token account failed after the first leg's transfers. Both balances,
the four markers, the tree, liability and the verified stage rolled back.

* With the sponsor present, a different live token account owned by the
  same recipient sufficed. One 1,355-byte packet and 170,950 CU settled
  the unchanged proof.
* With the sponsor gone, the first sender could prove a single spend
  while the second account remained frozen. A later batch attempt failed
  on the spent nullifiers. The second sender could also reprove separately.
  Both solo transactions used fresh fee payers and redirected their own
  relayer fees to themselves. The final pool and vault bytes matched the
  atomic result. Liability was 2,040 from 2,300. The old sponsor's stage
  remains until that writer reclaims it.

| Successful depth-two execution, warm key | Signed packets | CU |
| --- | ---: | ---: |
| Ordered pair including settlement | 121 | 47,714,492 |
| First solo including settlement | 112 | 46,836,471 |
| Second solo including settlement | 110 | 46,625,214 |
| Both solo | 222 | 93,461,685 |

These compare alternatives, excluding negative probes and initial
funding. A pair abandoned after verification **already spent 120
packets**. Two solo retries bring that to 342 packets before the failed
settlement and rent recovery. Neither party should give up an independent
opening, path source or fee budget merely because the aggregate is cheaper.
The test uses a still-known root. If it expires, the wallet needs a new
path. No signature, attempt or timeout reserves the old root.

**Trust and price.** The joint prover has both private traces including
spend keys. This is usable for one wallet or a setting explicitly trusting
the prover. It is unsuitable for an ordinary untrusted relayer. The
per-leg quotes are binding but the program does not choose a fair price.
For these similar legs I would quote each independently before joining,
give each half the savings in the same fee unit, and put abandonment cost
on the party choosing to wait. That pricing rule is a recommendation,
not an enforced fee conversion. The 20 and 30 in the test are token
amounts, not prices in lamports. The [Osaka experiment](row-accumulation.md)
shares work over independent public proofs instead, with its own costs
and verification assumptions.

### Depth 12

A depth-12 banked trace uses 13,410 words and already occupies all 14
word variables. A second trace needs another variable. The current
profile cannot use the above pair at depth 12. No opening parameters
were weakened to get these results.

| Single JoinSplit | VK packets | Proof bytes | Stage packets | Stage CU | Token payout CU |
| --- | ---: | ---: | ---: | ---: | ---: |
| Flat | 740 | 265,370 | 159 | 90,394,574 | 203,120 |
| Banked | 174 | 268,890 | 145 | 39,229,704 | 200,564 |

Both paid 80 + 20 and retained 1,100. Each payout is one additional
918-byte packet. On the banked proof, the verifier cursors counted
5,706 B before the opening, 15,600 B in initial leaves, 66,624 B in inner
field values and **180,960 B in authentication siblings**. The extra
proof bytes relative to flat are within sampling variation. The principal
saving is verification work. The banked key uses fewer packets, although
checking its lowering took 7.56M CU versus 5.67M for the flat key.

## Reproduce locally

Run from the workspace root. These checks use local SBF artifacts only.
The SDK tests expect the latest origin, court and verifier builds.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2
(cd dsig-v2/crates/dsig-solana-sbf && cargo-build-sbf --arch v3 -j2)
(cd dreggference/crates/dreggference-program && cargo-build-sbf --arch v3 -j2)
(cd dreggference/crates/dreggference-col-dispute && cargo-build-sbf --arch v3 -j2)
export DSIG_SOLANA_SBF_SO="$PWD/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"
export DREGG_PROGRAM_SO="$PWD/dreggference/crates/dreggference-program/target/deploy/dreggference_program.so"
export DISPUTE58_SO="$PWD/dreggference/crates/dreggference-col-dispute/target/deploy/dreggference_col_dispute.so"
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm --test pool5_coreceipt_cancel_litesvm --test svm_spine_vault --test row_packets -- --include-ignored --test-threads=1 --nocapture
(cd dsig-v2/crates/dsig-solana-sbf && cargo test --locked -j2 --test svm_pq_zk_verifier -- --include-ignored --test-threads=1 --nocapture)
```
