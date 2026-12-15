# From a target fill to a Solana credit

The [SDK rehearsal](../../dreggference/crates/dreggference-sdk/tests/solana_origin.rs)
replays an 852-byte local Chrome and Osaka Anvil export. It runs the compiled
origin in LiteSVM. A maker funds five native SOL. A separate relayer submits
the answer. The winning account need never sign on Solana. In the no-fill
branch the maker and solver may both stay offline after funding.

## What the origin checks

* An open Powercall reserves lamports in a PDA derived from `DRGXCS01` and
  the intent ID. The maker signs the full terms, adapter program, Spine
  scope and refund rule. The program checks the origin and target domains and
  open-order nonce. The SDK reads that account against independent policy
  before constructing the target calldata. A solver needs a finalized
  origin read and enough remaining time for inclusion.
* The destination adapter must authenticate the intended chain, emitter,
  code and finalized inclusion. The [event decoder](../../dreggference/crates/dreggference-wire/src/solana_fill.rs)
  checks topics, actual delivery, proceeds commitment, timestamp and payout
  key. Its candidate leaf commits to the zero-transfer Spine claim and
  all 32 payout bytes. Delivery and note correctness rely on the adapter
  enforcing this derivation. Those fields are absent from the leaf itself.
* The response Anchorcall checks the adapter account owner, Spine
  and exact record type. The program reconstructs the leaf from the
  funded terms, payee and timestamp. The leaf commits to target scope.
  For a generic outbox it checks that scope separately and folds up to
  64 ordered siblings. For the native first-insertion adapter it requires
  a singleton path, a positive actual amount at least as large as the
  minimum and the exact expected leaf. Only the principal moves.

## Who bears the risk of missing evidence

The maker and solver must agree on the [refund rule](../../dreggference/crates/dreggference-wire/src/solana_fill/origin.rs)
before anyone pays on the destination. The pinned policy is checked on
every restart. The reservation address still derives from the intent,
so the same intent cannot be opened twice under two rules.

* **Challenge** stores positive grace seconds in the funding word.
  With grace 10 the first request is at expiry + 11. A request at t
  permits a refund to the original signer starting at t + 11. A timely
  fill can win until the refund actually executes. An unavailable
  adapter cannot block the maker forever, but a delayed solver can lose.
* **ProvenEmpty** uses the previously invalid zero funding word.
  This experiment admits native ETH orders. Both times must be strictly
  past expiry for recovery, the Solana clock and the pinned destination
  header. A single refund consumes the adapter's authenticated storage
  gap for that Spine and exact intent. A timer alone cannot make either
  a request or a refund. A solver can present the timely first-fill
  receipt long after expiry. The tests resume one day late on both forks.

**A strict order can get stuck.** The adapter only recognizes first
insertion and same-block publication in the tested vault. An occupied
key from another payout format, another leaf position or unavailable
receipt path can preclude both outcomes. A stalled target or unavailable
checkpoint can also block refund. The typed choice makes this tradeoff
explicit. It does not prove universal progress. A general target would
need persistent, format-bound outcomes that a later block can attest.

The two default tests **inject the adapter account** with a one- or two-leaf root.
These local runs do not establish remote finality. A live
system still needs a trustworthy finality adapter and relay availability
through the challenge window. Suppression past refund can leave a solver
unpaid. This is native SOL escrow, separate from a private Pool5 debit.

## Checking the target witness in SBF

The [optional signed rehearsal](../../dreggference/crates/dreggference-sdk/tests/support/origin_adapter.rs)
injects only the checkpoint for destination authentication. Its 132 bytes
contain a tag, a locally pinned Spine and the [92-byte Osaka pin](solana-fill-evidence.md).
The [SDK relay](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/adapter.rs)
puts four instructions into a single v1 packet. It creates a temporary
104-byte result, supplies the entire witness to the SBF adapter, executes
the origin response and closes the result. The fee payer and temporary
key sign. The adapter validates the target proof and writes the outbox
root. The origin reads it directly from the new adapter-owned account.
The relayer recovers all 1,178,560 lamports of temporary rent before
the packet commits. The challenge account retains 3,296,920 lamports
for 521 bytes. The strict account retains 3,378,200 for 537 bytes.
The extra 16 bytes store the actual delivered amount on a successful
first fill, otherwise zero.

| Signed v1 packet | Bytes | CU | Fee in lamports |
| --- | ---: | ---: | ---: |
| Strict reserve | 854 | 8,355 | 5,000 |
| Strict payout | 3,962 | 53,699 | 10,000 |
| Strict refund with absence | 2,977 | 29,865 | 10,000 |
| Challenge reserve | 854 | 8,359 | 5,000 |
| Challenge payout | 3,962 | 53,672 | 10,000 |
| Voluntary gap with request | 2,943 | 29,131 | 10,000 |
| Voluntary gap with refund | 2,976 | 29,221 | 10,000 |

With the strict rule, funding through payout costs **two packets,
4,816 bytes, 62,054 CU and 15,000 lamports**. The corresponding refund
costs two packets, 3,831 bytes, 38,220 CU and 15,000 lamports. In the
challenge control the relay voluntarily proves absence twice. Funding
through refund then takes three packets, 6,773 bytes, 66,711 CU and
25,000 lamports. Each packet rejected altered witness bytes and a
conflicting pinned Spine. The strict control also rejects treating a
positive record as an absence and redirecting the maker refund. Failed
attempts are excluded. PDA derivation costs vary with the address.

These are local LiteSVM figures with no priority bid, excluding checkpoint
publication, finality and the two [destination transactions](solana-fill-evidence.md).
Both forks inject an authenticated checkpoint account. No running
consensus mechanism chooses the canonical destination history.

## Recovering the destination note

The strict test reconstructs the buyer's first-opening witness from an
authenticated terminal PDA and independently retained policy without a
saved event or amount. The vault actually credited 100 wei. Knowing only
the declared amount of 99 would produce the wrong commitment.
`Snapshot::destination_opening` derives the salt and note from funded
terms and actual amount, then uses the shared EVM tree implementation to
recover all 48 empty siblings. The reconstructed commitment and depth-16
root match those verified at payout. Neither a refund nor a generic
outbox claim authorizes this recovery method.

The destination wallet still needs the spending secret and fresh checks
of root acceptance and unspentness. The test verifies the path. It does
not execute an EVM withdrawal. An immediate insertion root narrows the
anonymity set. Prefer a later shared root if the history is available.

## Recovering a pending reservation

The [origin watcher](../../dreggference/crates/dreggference-sdk/src/spine_vault/origin/recovery.rs)
uses public data. A replacement relayer can follow the same plan.

1. Persist the expected genesis, program, maker, intent and adapter policy
   independently of the relay. Keep the chosen lane and order salt.
2. Obtain an authenticated bank view of the escrow. Call `resume` with
   the observed genesis, address, owner, bytes and last retained bytes.
   Reject noncanonical records, rollbacks, moved request deadlines and
   conflicting outcomes. Keep the new checkpoint before dispatch.
3. At a pinned target block, `checked_fill` verifies the first native ETH
   fill and publication and matches the full 596-byte order prefix,
   including the locally selected Spine. The positive rehearsal uses a
   3,432-byte witness. Wait for a valid adapter record. Pass that observation
   to `plan` to prepare a permissionless claim. The committed target note
   root and the adapter's outbox root serve different purposes.
4. A challenge-mode relay can use `plan_if_empty` to require a post-expiry gap
   under the vault's fill key before preparing either timer instruction.
   The 2,463-byte absence witness comes from an alternate local execution
   with the same order. The test rejects an already-filled key, a block
   exactly at expiry, missing evidence and an unrelated pin. For challenge orders this
   constrains only that relay. Any other relayer may still use `plan(now,
   None)` and the existing on-chain timer. The caller independently chooses
   each 92-byte checkpoint including block and code hash.
   For strict orders `plan` returns `RequireAbsence` after expiry.
   `Relay::recover` includes the proof and references its result in
   the money-moving instruction. Use the generic Lair view for status,
   and the rule-aware snapshot planner for authorization.
5. After every uncertain submission, re-read the escrow. Re-arm Lair from
   `view()` as needed. The [restart test](../../dreggference/crates/dreggference-sdk/tests/support/origin_restart.rs)
   starts two fresh observer processes per outcome with only public
   configuration, the prior checkpoint and the current bank read. Both
   deliver a callback. A surviving consumer deduplicates by `OriginWatch::id`.
   A production consumer needs durable atomic deduplication with its own
   effect. A local Lair handle alone cannot provide this across restarts.

In the challenge control at expiry + 22 the test signs both actions before dispatch and forks one
pending LiteSVM bank. The winner gets the full principal. The other payee
gets nothing. Each losing relayer pays 5,000 lamports. Withholding the
claim until after refund can therefore leave the solver unpaid even with
a valid target fill. No bounded inclusion or fairness is assumed.

| First result | Applied CU | Rejected CU | Total CU including reserve and request |
| --- | ---: | ---: | ---: |
| Solver paid | 6,383 | 4,207 | 23,334 |
| Maker refunded | 4,475 | 4,245 | 21,464 |

Both schedules use four signed packets totaling 1,617 bytes, including
a 298-byte singleton claim. Peak CU is 8,359. Block witnesses are
checked off-chain and their publication and consensus costs are excluded.

## Reproduce locally

```sh
export DSIG_THREADS=2
(cd dreggference/crates/dreggference-program && cargo-build-sbf --arch v3 -j2)
cargo test -j2 -p dreggference-sdk --test solana_origin -- --nocapture
(cd dreggference/crates/dreggference-fill-adapter && cargo-build-sbf --arch v3 -j2)
cargo test -j2 -p dreggference-sdk --test solana_origin -- --ignored --nocapture
(cd dsig-v2/crates/dsig-solana-sbf && cargo-build-sbf --arch v3 -j2)
cargo test -j2 -p dreggference-sdk --test pool5_payword102_and_relayer_litesvm -- --test-threads=1 --nocapture
```

To replay a fresh local export, set `SOLANA_FILL_OUT` to an unused path
during the settlement browser rehearsal and pass that path as
`SOLANA_FILL_BIN` to the origin test. The fixture concatenates the lane
(program, genesis, origin pool, big-endian chain ID, vault, target pool,
Spine scope), order salt, packed terms, four topics and event data.

`competing_at_deadline` uses the separate [pinned fixtures](../../dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence).
To replace the positive checkpoint and its witness for the same order, set
both `SOLANA_FILL_PIN` and `SOLANA_FILL_EVIDENCE`. Set `DREGG_PROGRAM_SO`
to load a matching warm origin binary. The optional signed rehearsal also
honors `DREGG_FILL_ADAPTER_SO` and `SOLANA_EVIDENCE_DIR` for a warm adapter
and fresh evidence directory respectively.

## Pool5 verifier

For each five-row Keccak chi cycle the verifier checks the frozen term
bytes for A[i] = B[i−1] = tail(C[i+1]) with indices modulo five. The
remaining C term must be an identity. A shared term now gets coefficient
e[i] + γ(e[i−1] + γe[i+1]) before multiplication by its word equality.
Output terms still use the C bucket. Split cycles and unmatched rows use
the ordinary evaluator. The transcript, frozen keys and proof stay intact.

Equality expansion starts at the high bit. With k bits left, only
ceil(n / 2^k) prefixes can reach live indices. Expanding parents backwards
avoids overwriting unread values. Scratch retains at least 512 entries
per table for other phases. This changes the stage layout and cursor.
Use matching SDK and verifier builds and start fresh stages.

## Local costs on 15 December

Signed v1 transactions in LiteSVM, with inline compute limits. The origin
claim has one sibling. Reserve and claim cost two packets, 1,184 bytes
and 26,816 CU in total. The no-fill path costs three packets, 1,319 bytes
and 29,029 CU. A contested payout costs three packets and 31,151 CU.
These exclude the destination transaction and root publication.

| Origin instruction | Signed bytes | CU |
| --- | ---: | ---: |
| Reserve | 854 | 20,308 |
| Claim | 330 | 6,508 |
| Claim during challenge | 330 | 6,523 |
| Request refund | 216 | 4,320 |
| Finalize refund | 249 | 4,401 |

Everyday80 depth-two Pool5 is a separate workload. One run below includes
every signed stage packet through verification, excluding the later business
instruction. The first crank shares the final upload packet. Each subsequent
crank uses one packet. Peak signed size was 4,096 bytes in every row.
Proof lengths vary with prover randomness.

| Proof | Proof bytes | Through first | Later cranks | Total packets | Signed bytes | Total CU | Peak CU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| PayWord refund 1 | 265,186 | 69 | 99 | 168 | 306,094 | 100,073,093 | 1,265,038 |
| PayWord settle | 261,194 | 68 | 99 | 167 | 301,859 | 100,011,520 | 1,265,038 |
| PayWord refund 2 | 266,226 | 69 | 99 | 168 | 307,321 | 100,110,548 | 1,265,038 |
| Spend | 223,624 | 58 | 62 | 120 | 252,788 | 58,442,860 | 1,264,836 |
| JoinSplit, each of two stages | 230,442 | 60 | 70 | 130 | 261,928 | 67,867,647 | 1,265,025 |

| Reusable key | Upload and freeze packets | Signed bytes | Total CU | Peak CU |
| --- | ---: | ---: | ---: | ---: |
| PayWord | 541 | 2,188,766 | 4,148,791 | 1,032,269 |
| Spend | 291 | 1,175,348 | 2,230,665 | 601,088 |
| JoinSplit | 348 | 1,409,193 | 2,675,461 | 664,619 |

Phase controls compare the previous 120-row SBF run to the new 170-row
schedule. Both use the same registered keys. Only those three Everyday80
digests get the larger chunks. The phase figures exclude other stages.

| Key | Weights CU before → after | Equality CU before → after | Scratch bytes before → after |
| --- | ---: | ---: | ---: |
| PayWord | 91,583,155 → 65,139,482 | 35,918,369 → 21,022,935 | 823,296 → 486,360 |
| Spend | 49,362,087 → 35,179,104 | 17,964,431 → 11,399,081 | 430,080 → 280,464 |
| JoinSplit | 59,155,903 → 41,948,388 | 17,964,431 → 13,632,646 | 430,080 → 328,368 |

The independent Standard128 small round trip used 87 warm packets,
18 cranks including the fused one, 17,558,684 CU and 1,287,085 peak CU.
The dense 3,793-row control took 72 cranks, 60,777,762 verification CU
and 1,153,131 peak CU. Neither control measures a Standard128 Pool5 spend.
