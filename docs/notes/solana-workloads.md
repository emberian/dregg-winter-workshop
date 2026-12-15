# What makes a payment expensive on SBF?

A payment has at least three separate costs. The verifier key is registered
once per program and key. Every fresh proof needs its own bytes and cranks.
The application then consumes a receipt and moves funds. Temporary stage
rent can be recovered, while signatures and completed verification work
are sunk even when the intended payment later fails.

## The opening is most of the bytes

Run `scripts/solana-opening-costs` for an occupancy model and the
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
* The [CoReceipt flash test](../../dreggference/crates/dreggference-sdk/tests/pool5_coreceipt_flash_litesvm.rs)
  checks a maker-committed two-lot predicate and the exact public context.
  It exercises a Token-2022 swap, partial fill and closeout, then
  cancellation and post-expiry reclaim. A two-active-input, eight-slot
  consolidation is a separate proof check. The withdrawal spends the
  recovered notes directly.
* The [Spine test](../../dreggference/crates/dreggference-sdk/tests/svm_spine_vault.rs)
  exercises both outbox rails. The 14,848-byte header-fold evidence fits
  four packets. The payout checks the recipient, amount and root again
  at consumption. A failed last packet rolls back its verification step.
* [JSP2](solana-rows.md) uses a different, experimental proof and a
  separately funded native SOL pool. Its smaller opening cannot be
  substituted for the existing Token-2022 spend receipt.

### Lattice checks

These [LiteSVM tests](../../dsig-v2/crates/dsig-solana-sbf/tests/svm_pq_zk_verifier.rs)
use the same signed v1 geometry. PikkuFold cranks update the accumulator
only at the last step after rechecking the snapshot. The fresh commitment
in the dense test is computed from the actual ternary input. The test
checks the entire resulting accumulator against the host, including
after checkpoint and restart. The authority can check an opening by
reading the clear accumulated witness. **SBF still trusts the checkpoint
signer.** This is not a succinct on-chain decider.

| Dense PikkuFold epoch 1, 262,144 weights | Payload B | Cranks | Packets through append and inclusion | CU |
| --- | ---: | ---: | ---: | ---: |
| Everyday80 TTRP | 11,384 | 2 | 5 | 2,132,050 |
| Standard128 LRP | 12,954 | 3 | 7 | 3,244,277 |
| Standard128 TTRP | 12,954 | 3 | 7 | 3,242,109 |

These exclude one-time accumulator and MMR setup. The first crank shares
the last write. The final crank shares the append. A separate 2^28-weight
capacity case used a **zero** periodic witness and took three or five
cranks through verification. It does not measure dense host proving.

Ring71 OuterLab now keeps bounded progress through folds and Golomb
decoding, delays CRT normalization across rows and computes the high
product limb directly on SBF. Here the totals include MMR setup, append
and an inclusion read. These are proof exercises with generated inputs.

| OuterLab | Proof B | Cranks | Total packets | Total CU |
| --- | ---: | ---: | ---: | ---: |
| Everyday80 n=16, one round | 7,598 | 18 | 24 | 14,704,068 |
| Standard128 n=16, one round | 9,075 | 27 | 33 | 23,272,261 |
| Everyday80 n=32, two rounds with outer commitments | 25,350 | 120 | 130 | 109,126,426 |
| Standard128 n=32, same shape | 33,313 | 206 | 218 | 199,692,176 |
| Standard128 n=128, arity 16 | 127,361 | 180 | 217 | 162,669,906 |

For the two-round n=32 Everyday80 case, verification alone fell from
about 167.34M CU over 193 cranks to 109.11M over 120. A small proof can
still be an expensive computation.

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

## When a proof is unnecessary

In the CoReceipt example the two allowed commitments and the context are
public in the maker's policy. Sending a general proof for a one-bit
choice consumed 100,286 proof bytes and 39 signed packets plus an MMR
append. The alternative [public evaluator](../../dsig-v2/crates/dsig-solana-wire/src/public_policy.rs)
checks the full WPRG and any public lookups, computes the exact ordered
input commitment, and appends to the signer's pinned MMR. It emits no
private proof receipt. The pin binds the public mode, tier and program.
A private-policy MMR refused a correct public evaluation.

The first direct lot took 99 private verification packets and a
1,992-byte, 119,728 CU packet containing the public evaluation, append,
flash borrow, swap and repayment. The proof-backed first lot used 101
private verification packets, 39 predicate packets, one append and one
application packet. Sampling accounts for the two-packet difference
between the private proofs. The direct version has **no predicate proof**
or separate predicate key registration. Failed repayment rolled back
the append. Never use this policy for a secret trace. Its entire witness
is published, and the public mode is a separate choice at order creation.

| First Token-2022 fill, warm keys | Signed v1 packets | Total CU | Peak CU |
|---|---:|---:|---:|
| Everyday80 public choice | 100 | 36,379,159 | 1,161,451 |
| Everyday80 proved choice | 142 | 41,217,858 | 1,161,451 |
| Standard128 proved choice | 323 | 100,791,262 | 1,057,717 |

These costs include the predicate, MMR append, private fill verification
and atomic swap. They exclude order creation, registration, failed probes
and subsequent fills. The [field update](solana-row-compiler.md) applies
to all three. The historical deployed swap used another program build.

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
cargo test --locked -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm --test pool5_coreceipt_flash_litesvm --test svm_spine_vault --test row_packets -- --include-ignored --test-threads=1 --nocapture
(cd dsig-v2/crates/dsig-solana-sbf && cargo test --locked -j2 --test svm_pq_zk_verifier -- --include-ignored --test-threads=1 --nocapture)
```
