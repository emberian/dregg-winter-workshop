# Hash signature batches and the native wallet port

## What the two receivers verify

`dsig_agg::symphony_tick::TickMember::Jorts` checks Std128Jorts, including a
signature released by a CutTheHash quorum. The verifier reconstructs the
Keccak-256 calls for message binding, the grind, each chain, the compression
of its tips and the Merkle path. A repeated leaf of one public key is
refused even across members. The signature has the same wire format for a
quorum as for an individual.

`solana_squared_node::ops::hash_tick::Batch` uses the twelve-round
TurboSHAKE tick in `dsig_agg::step_tick`. It takes exact-slot Step leg
claims and PayWord advances. The receiver supplies its own ledger instance,
claims, channels and current meter states. Check backing, price, expiry,
the association between each channel and account, and ledger nonce freshness
separately. Commit the returned meter states and consumed nonces with the
ledger transition. The instance alone does not prevent replay.

Both check the call wiring together with the bit-sliced GKR proof. They
cannot be submitted directly to ClosingBook. That verifier consumes a
descriptor and transparent proof of a state book. The three-device wallet
port verifies its Step signatures inside that book.

## Measurements

The tests below used the optimized Cargo test profile on shared burst
hosts. Times are single observations, sensitive to other jobs. Committed
bits count the input and output boundary tables, padded to powers of two
at 2,048 bits per state. Byte counts include the proof components and
public hints or salts, excluding the statement and transport framing.

| Test input | Active permutations | Padded | Committed bits | Proof bytes | Proving time |
|---|---:|---:|---:|---:|---:|
| One Std128Jorts signature | 429 | 512 | 2,097,152 | 224,781 | 353 ms |
| Two Std128Jorts signatures together | 858 | 1,024 | 4,194,304 | 273,418 | 471 ms |
| Seven Step signatures separately | 2,023 | 3,584 | 14,680,064 | 1,273,608 | 1,185 ms |
| The same seven together | 2,023 | 2,048 | 8,388,608 | 259,840 | 360 ms |

The two Jorts batches use the same number of committed bits per
signature. Seven Step signatures together save 6,291,456 bits over seven
one-signature ticks. Each signature takes 289 permutations, comprising
one salted message, 150 chain steps, 128 tip folds and ten path levels.
Seven signatures fill 2,023 of 2,048 positions. A different batch size
changes the padding cost.

An inline Step signature uses 32 signature-region activations. The 279
hashes before the Merkle path at 3,200 bits each account for 892,800 bits
per signature. The seven-signature tick uses about 1,198,373 boundary bits
per signature. These numbers exclude different work. No reduction in the
custody room or its prover time follows from this benchmark.

The gate filters are `jorts_tick::tests::` and `step_payword_tick` in
`dsig-agg`, and `ops::hash_tick::` in `solana-squared-node`. The last also
compares a real Step signature and a seven-tick PayWord advance with
`sig_ok` and `Meter::take`.

## Matched Step batches

`ops::hash_tick::compare_inline_step_and_tick` signs seven successive
one-lamport exits. It runs the same initial ledger, deposits, accounts,
transactions, nonces and exits in both paths. It verifies both Standard128
hiding Step proofs, checks equality of their post-roots, then verifies one
Qrom128 tick on precisely the seven claims from the second proof.

| Work | Step signature lanes | Step hashes | Counted bits | Prover time |
|---|---:|---:|---:|---:|
| Inline Step | 224 | 3,335 | 134,217,728 | 1,254.725 ms |
| Step leaving the claims | 0 | 1,249 | 67,108,864 | 676.847 ms |
| Separate tick | | | 8,388,608 | 131.285 ms |
| Step and tick combined | 0 | 1,249 | 75,497,472 | 808.132 ms |

Each claim adds one hash to the claim chain, so removing 299 signature
hashes saves 298 Step hashes per leg. Counted bits are the Step hiding
table (`zk_trace_bits`) plus the tick boundary table. The difference is
58,720,256 bits, exactly 8,388,608 per signature in this batch, or 43.75%.
On this shared burst-2 run the combined proving time was 446.593 ms less,
about 64 ms per signature. The timers include Step execution inside
`Batch::prove` and tick construction inside `Batch::prove` of the node
adapter. They exclude signing, setup and verification.

The tick here is transparent. Its boundary table and the Step hiding
table have different padding and disclosure properties. The comparison
excludes any recursive proof for the tick and uses adaptive Step sizes.
A fixed custody room still reserves its signature capacity.

## Running the bound port

```sh
scripts/emit-all panzk/verifier-wallet-authority panzk/solana-squared-root
cargo run --locked --profile test -p panzk-zkvm --example wallet_authority_closing -- --root
```

The example creates and funds a Step account, then proves the next batch
and the two-of-three payment. It runs both proofs through ClosingBook,
checks the post-root and exits, and requires an empty claim digest. It also
requires rejection with a changed nonce. The opening batch runs locally.
The keys are deterministic test fixtures.

With `--root` the example also proves the closing, verifies its proof and
empty claim list, then proves and verifies the Common128 root for L1.
The run on burst-2 produced 37,308 words (298,464 bytes). It checks the
proof in the native verifier. It does not submit a transaction to Solana.

The emitted wallet program had three regions. In a hot payment its
activation counts were 1, 11 and 32 with 688 arena words and 328 hashes.
With all three devices they were 1, 33 and 96 with 1,824 arena words and
926 hashes. Each extra signature added 32 signature activations, 11 tree
activations and 299 hashes. The general Step climb computes two
paths on the same siblings, which accounts for 20 of the hashes. The fixed proof room reserves all three.

The wallet descriptor had 96,784 words and 742 calls. The closing
used lane 18 once. On burst-2 the payment example used the small room
with a fresh closing book. The older burst checkout's open-room sizing
fixture refused even though the combined Step execution succeeded.

## Outstanding proof work

* A receiver for the wired tick must derive the public statements from
  the actual ledger claims before those claims can leave the inline path.
* The native port signs commitments to private Charter state. A party
  validating only the book does not learn whether the payload decoder,
  witnesses, quoted drawdown floor and PQTR16 transition accepted.
* The existing frozen proof path checks `claim_run::book_vk` and
  `wind_out::exit_leg`. A bound key and a normal payment transaction
  have different encodings. A frozen exit needs a receiver that checks
  the registered descriptor, frozen state, recipient, amount, nonce,
  vault and slot together, plus a LiteSVM payment and replay test.
