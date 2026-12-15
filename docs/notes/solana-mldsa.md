# One-packet ML-DSA-44 operator attestations

The same receipt digest can use a first-use packet, a prepared public key,
or the original incremental job. All paths produce the same decision for
the same key and envelope. Signature acceptance only supplies the PQ half
of the receipt or fraud check. The dispute still requires its own evidence
and checks the operator, deployment, job kind, original digest and key set.

## Prepare only when the key recurs

Pass an SDK receipt or fraud OPEN instruction to `ix_verify_mldsa_job`.
Sign the single instruction with the owner as payer via `build_zk_tx_v1`
and an inline 1,400,000 CU limit. A deployment-bound version 2 envelope
fits with 17 bytes to spare. Extra signers or a separate compute-budget
instruction will not fit. The staged OPEN, WRITE and STEP path remains
available for small transports and interrupted uploads.

For repeated use, any sponsor can submit the two instructions returned by
`ixs_prepare_mldsa_key` in separate signed v1 packets. The verifier derives
all sixteen SHAKE128 matrix polynomials, the four shifted NTT key rows and
SHAKE256(pk) on SBF. It stores only their public values. The two immutable
PDAs bind the sponsor, SHA-256 key pin and row group. Both are below the
10,240-byte creation limit. The SDK's `ix_verify_mldsa_prepared` sends only
the signature alongside OPEN and names both PDAs. The verifier checks the
pair and the operator's current or still-slashable pin on each use. It
performs the signature-specific encoding checks, challenge, NTT products,
inverse transforms, hint decoding and final digest. No sponsor signature is
required. If the sponsor closes the pair, verification can use the first-use
path again. A sponsor can reclaim both accounts with `ixs_close_mldsa_key`.

The atomic verdict PDA is 170 bytes, comprising the normal 138-byte job
header and the 32-byte verified key pin needed to disambiguate rotations.
Only terminal states accept this compact layout. The staged 4,072-byte PDA
retains its cursor and payload until consumption or closure.

## Reproduce in LiteSVM

From the repository root, build both programs so the Dispute58 account
layout matches the current wire version.

```sh
export DSIG_THREADS=2
(cd dreggference/crates/dreggference-program && cargo-build-sbf --arch v3 -j2)
(cd dreggference/crates/dreggference-col-dispute && cargo-build-sbf --arch v3 -j2)
export DISPUTE58_SO="$PWD/dreggference/crates/dreggference-col-dispute/target/deploy/dreggference_col_dispute.so"
export DREGG_PROGRAM_SO="$PWD/dreggference/crates/dreggference-program/target/deploy/dreggference_program.so"
cargo test --offline -j2 -p dreggference-sdk --test svm_e2e -- mldsa --test-threads=1 --nocapture
```

One local run of the deployment-bound receipt and fraud scenarios
measured the following. These are signed packet sizes with one signer.
PDA search costs and therefore CU can vary across keys.

| Action | Bytes | CU |
| --- | ---: | ---: |
| Verify one receipt without preparation | 4,079 | 1,256,116 |
| Prepare first two key rows | 1,563 | 546,400 |
| Prepare last two key rows | 1,563 | 455,872 |
| Verify the same receipt with preparation | 2,833 | 351,244 |
| Close both cached accounts | 258 | 9,646 |

Including preparation and closure, reuse pays for itself in compute
on the second receipt and in total signed bytes on the third. It still
takes three extra transactions across the cache lifetime. The two
7,832-byte accounts held 80,873,600 refundable lamports in this VM. The
terminal job held 1,513,840 lamports. The test checked byte-equal verdicts
for seven jobs including wrong deployments, then consumed the prepared
jobs in the dispute and fraud paths. The node's legacy transport still
uses the staged fallback.

## Compare measured routes offline

Run `python3 -B scripts/check-evidence-costs.py --mldsa-receipts 2 --v1`
from the workspace root for a single key used twice. The [sample
calculator](../../scripts/check-evidence-costs.py) reports 2,512,232 CU
and 8,158 bytes over two first-use packets, or 1,714,406 CU and
9,050 bytes over five packets with preparation and closure. Set
`--packet-limit`, `--cu-limit` and `--extra-bytes` per packet. Omitting
`--v1` excludes both routes. The staged job requires its own estimate.

The first-use sample left 143,884 CU. That margin describes this key.
The tool checks each measured transaction, including the two preparation
packets. It makes no RPC calls and cannot establish feature activation,
landing or a worst-case CU limit across keys.
