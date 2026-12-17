# Browser D12 payment on a private Agave validator

The [Rust integration test](../../dreggference/crates/dreggference-node/tests/pool5_agave.rs)
submitted a 262,634-byte Everyday80 Flat proof from the browser through
a local Agave 4.0.2 validator. The [finalized observation](pool5-agave.json)
records the exact discovery event, both spent markers and account root.
Opcode 103 advanced the tree from one to three commitments. Backing and
liability both remained 25,000,000 synthetic Token-2022 base units.

| One signed send, excluding setup | Measured |
|---|---:|
| Stage init, growth, 280 proof writes and freeze | 284 transactions |
| Verifier cranks | 91 transactions |
| Execution | 1 transaction |
| Total | 376 transactions |
| Signed bytes / largest packet | 364,078 / 1,201 |
| Compute units / peak | 90,751,465 / 1,163,424 |
| Final instruction transaction | 186,163 CU |
| Fees including test priority prices | 1,979,377 lamports |

The harness sets a different nominal compute-unit price per packet to
distinguish otherwise identical cranks. The fees are local observations.
They exclude rent, startup and host proving. Agave uses ordinary legacy
packets here. LiteSVM's 4,096-byte v1 packet counts do not transfer.

The [runner](../../scripts/check-pool5-agave) starts a fresh Linux
validator using the existing loopback bind shim, 16 ticks per slot and
RPC port 18844. Keep 18845–18846, 21300–21399 and 21446 free too. The
validator genesis includes both program images, token mint and balance,
and the full 2,820,984-byte verification key in its **unverified writing**
phase. Setup runs signed configuration, depth-12 initialization and the
exact browser deposit, then ten signed validation and freeze calls.
The resulting key digest must match the host's Flat D12 key. Program
upload, key transport, real token issuance and multi-validator consensus
are outside the result. The pool uses the browser's fixed test deployment
identifiers and scope domain on a private ledger with a different actual
genesis. No public RPC or chain is contacted.

The Rust test consumes the browser capture after host policy admission.
The SBF programs verify the JoinSplit receipt and apply both burns and
outputs. The association proof is still a separate host decision. The
result is a local RPC observation, not a separately authenticated bank
certificate. The test waits for finalized status, reads finalized
accounts and receipts and checks the exact event fields, spent slots,
vault and Token-2022 backing before atomically writing `agave.json`.

## Run

Use the same platform as the test binary, with gcc, curl, jq and
`solana-test-validator` on PATH. Build the Rust integration test with
`cargo test --offline --locked -j2 -p dreggference-node --test pool5_agave --no-run`
or use a matching warm binary. This run used the existing workshop Rust
1.99.1 Linux libraries. Set absolute paths for `POOL5_AGAVE_TEST`,
`DREGG_PROGRAM_SO`, `DSIG_SOLANA_SBF_SO` and `DREGG_PAIR_CAPTURE`.
Supply a fresh synthetic direct D12 capture containing `deposit.note`,
`fixture-leaves`, `fixture-pins`, `request.pair` and `committed-root`.
Run `scripts/check-pool5-agave` from the repository root.

With `DREGG_PAIR_FOLLOW=1`, the runner keeps the same bank and signing
authority after the first finalization. It waits up to 150 seconds for
`next/ready`. Put the second request, pins and expected root there before
creating the marker. The second leg uses a separate stage and starts
with three leaves. Its result goes to `next/agave.json`.

The tested images have SHA-256 digests

* Pool program `8654e72b301c40d68bf4ccea5d63441e3813f2169cf1afe6dc693e131c03450c`
* Verifier `9ba6096c6d62187f3947a7e2e899561ed73f33cf1f31d4c5e59192e895c2bca3`

The pool program differs from the one in the earlier
[public-image experiment](fi-private-exchange.json). An older local
verifier image failed during key freeze at 1.4M CU. Check the actual
images before treating the result as evidence for another deployment.
