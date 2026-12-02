# dreggference

Solana programs for bonded inference jobs, sealed-batch auction clearing, and adjudication of a disputed PTQ1 matrix cell. The Rust node includes an owner client, three-party private custody, and a permissionless masked-matrix worker.

## Jobs and custody

A user escrows SOL or SPL tokens against a registered model. Submission freezes the active reputation-weight snapshot. A second transaction draws three distinct custodians from the first produced slot at or after `submit_slot + 2`, using the canonical SlotHashes history. Only the recorded committee can attest the response. All three sign the job and model, input and output hashes, payout address, custody root, realm and episode.

The private custody mesh uses three independent plastic-memory engines, each with OS entropy and an authenticated Noise channel to its peers. Public HTTP relays carry signed commitments and votes. A member can answer an erasure challenge independently and protect its bond if another member goes offline. Before signing a response, every member verifies the owner's worker assignment, the public result and the private engine's retirement certificate. An optimistic response advances each operator’s signed checkpoint. A complete receipt or three independently posted constituents resolve the job’s erasure challenge. An unanswered expired job refunds the full escrow. [Security model](docs/SECURITY_MODEL.md)

The PTQ1 worker multiplies masked signed-i40 rows by registered weight tiles. Each custodian recomputes the public product and checks the published values before signing. The owner can prepare the one-time pad and its product offline. With a private hint, online recovery checks the output root and subtracts the correction without reading any weights. The worker and three custodians each multiply the public masked rows. A challenger can open a case against the agreed matrix without obtaining another signature from the responder. The column court checks 40 tile openings, a row, an output cell and the exact integer dot product. Filing a bonded case pauses settlement and locks all three signers. A matching fraud verdict slashes their bonds once.

To prepare one private hint per request, run `dreggference-node prepare-matrix-hint WEIGHTS M N HINT` on a trusted machine. Pass `--masked-matrix-hint HINT PUBLIC_DIR OUTPUT` to `user submit`. The client consumes the hint file before publishing. Keep each hint private and use it once, including across backups. The existing `--masked-matrix WEIGHTS PUBLIC_DIR OUTPUT` option prepares fresh material in the owner process.

The diagnostic text worker operates on a blinded commitment. The separate owner-side llama frontend accepts a prompt on stdin and requires Dark-PoUW hook settlement. The Ring71/OuterLab fixture verifies a proof primitive. Eager submissions accept zero escrow only. Paid jobs use the optimistic flow.

## Programs

| Crate | Responsibilities |
| --- | --- |
| `dreggference-program` | Deployment-authority configuration, bond vaults, weighted assignment, escrow, response and erasure attestations, dispute consumption and refunds |
| `dreggference-darkfba` | Frozen order book, maximum volume, uniform payment at the first crossing tick, FIFO marginal fills and rent recovery |
| `dreggference-col-dispute` | PTJ1 matrix statements, reusable PTC1 column caches, signed-i40 versus packed-ternary adjudication and rent recovery |
| `dreggference-batch-sumcheck` | Independent SBF verifier for dense batched matrix IO and a static Ring71 weight opening. Its separate Cargo workspace isolates the SBF allocator. [Verified dimensions](docs/BATCHED_VFHE_SUMCHECK.md) |
| `dreggference-wire` and `dreggference-sdk` | Canonical bytes, account layouts, PDAs and transaction builders |
| `dreggference-node` | Owner, custodian and worker processes, registered-weight execution, private transport and chain clients |

## Run locally

```bash
./scripts/localnet_validator_smoke.sh
cargo test -p dreggference-wire --features std
cargo test -p dreggference-sdk -p dreggference-node
cargo test --manifest-path crates/dreggference-batch-sumcheck/Cargo.toml
(cd lean && lake build)
```

The validator script builds all four programs, runs real custody and settlement, and stops its own processes. The standalone auction and column suites exercise the compiled binaries with Python and LiteSVM. [Validator smoke](docs/VALIDATOR_SMOKE.md) · [CU benchmarks](docs/CU_BENCHMARKS.md) · [Auction and column test commands](docs/DARKFBA_AND_DISPUTE_CU.md)

GitHub Pages serves `docs/`. The explorer includes a recorded LiteSVM SBF trace, an auction checker, and a byte-level TurboSHAKE256 and Ed25519 verifier for the 1,072-byte erasure fixture. [Browser explorer](https://emberian.github.io/dreggference/) · [Lean coverage](docs/FORMAL_VERIFICATION.md) · [License](LICENSE-APACHE)
