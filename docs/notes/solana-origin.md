# From a target fill to a Solana credit

The [SDK rehearsal](../../dreggference/crates/dreggference-sdk/tests/solana_origin.rs)
replays an 852-byte local Chrome and Osaka Anvil export. It runs the compiled
origin in LiteSVM. A maker funds five native SOL. A separate relayer submits
the answer. The winning account need never sign on Solana. In the no-fill
branch no adapter, solver, or maker signature is needed after funding.

## What the origin checks

* An open Powercall reserves lamports in a PDA derived from `DRGXCS01` and
  the intent ID. The maker signs the full terms, adapter program, Spine
  scope and grace. The program checks the origin and target domains and
  open-order nonce. The SDK reads that account against independent policy
  before constructing the target calldata. A solver needs a finalized
  origin read and enough remaining time for inclusion.
* The destination adapter must authenticate the intended chain, emitter,
  code and finalized inclusion. The [event decoder](../../dreggference/crates/dreggference-wire/src/solana_fill.rs)
  checks topics, actual delivery, proceeds commitment, timestamp and payout
  key. Its candidate leaf commits to the zero-transfer Spine claim and
  all 32 payout bytes. Delivery and note correctness rely on the adapter
  enforcing this derivation. Those fields are absent from the leaf itself.
* The response Anchorcall accepts only a record owned by the pinned
  adapter with exactly `DRGXCR01 || spine_scope || target_scope || root`.
  The program reconstructs the leaf from stored terms, the writable payee
  and claimed timestamp, folds at most 64 ordered siblings, rejects
  unconsumed index bits and compares the root. A successful credit leaves
  a 521-byte rent-bearing record to prevent reopening and let Lair observe
  the result after restart. Only the principal moves.
* With grace 10 the first request is at expiry + 11. A request at t permits
  refund to the original signer starting at t + 11. A timely fill can win
  until the refund actually executes. Solana serializes both writes to the
  same PDA. No timer or Lair observation establishes absence.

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
the packet commits. The 3,296,920-lamport escrow tombstone remains.

| Signed v1 packet | Bytes | CU | Fee in lamports |
| --- | ---: | ---: | ---: |
| Reserve | 854 | 20,308 | 5,000 |
| Positive evidence and payout | 3,962 | 53,496 | 10,000 |
| Negative evidence and refund request | 2,943 | 29,082 | 10,000 |
| Negative evidence and refund | 2,976 | 29,163 | 10,000 |

The complete payout uses **two packets, 4,816 bytes, 73,804 CU and 15,000
lamports in fees**. It peaks at 53,496 CU, with 134 bytes free in the
largest packet. The voluntary absence policy verifies the gap twice,
once on each timeout action. Including funding it takes three packets,
6,773 bytes, 78,553 CU, 29,163 peak CU and 25,000 lamports in fees.
Each action also ran with altered witness bytes and with a conflicting
checkpoint Spine. All six failed attempts rolled back account creation
and left principal untouched. Each charged 10,000 lamports separately.

These are local LiteSVM figures with no priority bid, excluding checkpoint
publication, finality and the two [destination transactions](solana-fill-evidence.md).
The adapter accepts a narrow first-fill witness under a pinned block.
It does not decide which block is final. The negative proof gates this
relay's packet only. The origin still permits timer-only exits. Withheld
evidence can still leave a solver unpaid.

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
4. A stricter relay can use `plan_if_empty` to require a post-expiry gap
   under the vault's fill key before preparing either timer instruction.
   The 2,463-byte absence witness comes from an alternate local execution
   with the same order. The test rejects an already-filled key, a block
   exactly at expiry, missing evidence and an unrelated pin. This rule
   constrains only that relay. Any other relayer may still use `plan(now,
   None)` and the existing on-chain timer. The caller independently chooses
   each 92-byte checkpoint including block and code hash.
5. After every uncertain submission, re-read the escrow. Re-arm Lair from
   `view()` as needed. The [restart test](../../dreggference/crates/dreggference-sdk/tests/support/origin_restart.rs)
   starts two fresh observer processes per outcome with only public
   configuration, the prior checkpoint and the current bank read. Both
   deliver a callback. A surviving consumer deduplicates by `OriginWatch::id`.
   A production consumer needs durable atomic deduplication with its own
   effect. A local Lair handle alone cannot provide this across restarts.

At expiry + 22 the test signs both actions before dispatch and forks one
pending LiteSVM bank. The winner gets the full principal. The other payee
gets nothing. Each losing relayer pays 5,000 lamports. Withholding the
claim until after refund can therefore leave the solver unpaid even with
a valid target fill. No bounded inclusion or fairness is assumed.

| First result | Applied CU | Rejected CU | Total CU including reserve and request |
| --- | ---: | ---: | ---: |
| Solver paid | 6,302 | 4,147 | 35,077 |
| Maker refunded | 4,401 | 4,201 | 33,230 |

Both schedules use four signed packets totaling 1,617 bytes, including
a 298-byte singleton claim. Peak CU is 20,308. Block witnesses are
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
