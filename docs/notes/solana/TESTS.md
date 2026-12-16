# Repeatable Solana and bank checks

Run [scripts/check-solana](../../../scripts/check-solana) on a private
Linux checkout. It runs the offline runner controls, the funded LiteSVM
journeys and the local Osaka bank suite in sequence. No wallet account,
remote RPC or public deployment is needed. This is an explicit local
test command. There is no scheduled CI job for these resources.

## Quick start

```sh
python3 -B scripts/test_solana_regressions.py
scripts/check-solana bank
```

The first command only needs Python 3 and the checked-in bank report.
The second uses the [bank toolchain and local fixture](../solana-bank-keccak.md#reproduce).
Keep its separate, locked Cargo workspace warm. The runner uses two
threads and private temporary directories. It checks the standard Lean
axioms for both Joint and Sampling, including the byte-order proof of the
grinding mask. It runs the bank unit tests, generates fresh proofs, reopens
the packets in a separate reader directory and submits signed local Osaka
calls for both bank orders.

For the funded Solana suite, supply a matching local build of the three
SBF v3 images. The verifier needs the row-verifier feature. These commands
show how to prepare them from the workshop root when absent.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 CARGO_BUILD_JOBS=2
images=$(mktemp -d)
(cd dreggference/crates/dreggference-program &&
  cargo-build-sbf --offline --arch v3 -j2 --sbf-out-dir "$images")
(cd dreggference/crates/dreggference-fill-adapter &&
  cargo-build-sbf --offline --arch v3 -j2 --sbf-out-dir "$images")
(cd dsig-v2/crates/dsig-solana-sbf &&
  cargo-build-sbf --offline --arch v3 -j2 --features row-verifier --sbf-out-dir "$images")
export DREGG_PROGRAM_SO="$images/dreggference_program.so"
export DREGG_FILL_ADAPTER_SO="$images/dreggference_fill_adapter.so"
export DSIG_SOLANA_SBF_SO="$images/dsig_solana_sbf.so"
runs=$(mktemp -d)
scripts/check-solana --report "$runs/both.json"
scripts/check-solana lite --same-artifacts "$runs/both.json" --report "$runs/repeat.json"
```

By default one offline Cargo invocation locates the SDK tests using
compiler messages. To share a completed build, set SOLANA_ORIGIN_TEST_BINARY,
ROW_STAGE_TEST_BINARY and POOL5_TEST_BINARY to the corresponding executable
paths from that build. The runner records SHA-256 for those binaries and
all three images. Use --same-artifacts for comparisons within a build.
This detects replacement relative to the supplied report. It cannot
certify that the initial binaries came from any particular source version.
Build affected artifacts again after changing their sources.

## What a pass covers

| Local exercise | Required behavior |
|---|---|
| Solana origin | Solver payout or timeout, competing submissions at expiry, signed checkpoint settlement and proven absence under the fixture pin |
| Wallet and sponsor | Competing solvers under one approval, both partially allocated stages closed under all four rival sweep combinations, sponsor fee cap at most 15,000 lamports |
| Pool5 D12 | Public collection and timeout each in one signed packet, both split withdrawals, full timeout withdrawal, private PayWord collection and timeout, bilateral RFQ and independent exits |
| Joint bank | Original and Keccak packet hashes, shape controls, same three decisions, both bank orders, exact rejection cases, statement and final frame, body and deployment gas ceilings |
| Runner | Empty and ambiguous test results, mismatched binaries, hangs, lost coverage, omitted exits, packet limits and altered bank evidence fail the check |

The named Rust cases run individually with exact filters, including the
expensive ignored cases. A successful process that ran zero cases fails.
The JSON report is created only after all selected checks pass. The
LiteSVM report separates the worker split from the timeout fork. It sums
packets, bytes, CU and fees for each close and its actual private exits.
Peak CU and maximum signed bytes use maxima. These are randomized proofs,
so packet counts vary. The upper bounds are 4,096 signed bytes and
1,400,000 CU per packet. RFQ metrics describe the two preparation legs.
Registration, rejected controls, initial funding and the subsequent RFQ
exits do not belong in those two costs.

The bank suite compares each proof to its own recorded digest. The
native and Keccak transcripts intentionally differ. Direct comparisons
across suites cover manifests, child vectors and returned records.
The [baseline](../solana-bank-keccak.json) fixes the packet hashes,
replay sizes, refusal list, order set and gas floors. Body gas and deployment
can improve without editing it. Inspect the semantic and cost delta before
updating a fixture. Do not regenerate an expected result as part of the test.

## Separate tests with additional dependencies

* [Browser intents](../../../scripts/check-solana-intents) runs both
  directions with local browser and vault artifacts. [Browser rows](../../../scripts/check-solana-rows)
  exercises real Chrome proof production.
* [Agave wallet](../solana-agave-wallet.md) starts a local validator.
  [Direct bank gate](../../../dreggference/scripts/bank_gate/check.sh)
  exercises actual local EVM funding, payout and refunds over Run10.
  The separate PanZK packet checks leave field arithmetic in Rust.
* [Short receipt](../check-short-receipt.sh) compares Lean and Rust
  observations. [Recovery](../check-recovery.sh) checks the wider
  continuation laws. [Service](../../../scripts/check-solana-service)
  checks economic reasoning and Rust vectors.

The [forelog](FORELOG.md) lists journeys which still need a combined test.
For each new journey, keep the successful run, a false input, an interruption,
recovery by a fresh participant and the relevant cost measurements together.
Record who supplies every retained root. A local pin never establishes
remote finality.

## First use on Persvati

The audit caught a dependency on a native bv_decide axiom in grind_mask.
The bytewise proof now passes the standard-axiom check. Independent review
also prompted explicit checks for empty test runs, missing race cases,
artifact drift, extra refusals, timeouts and cost regressions. The normal
launcher limits each test step to 15 minutes and SDK compilation to 30.

Two runs with the same three prebuilt host executables and three SBF images
exercised all eight named SDK tests. The split took 149 and 150 packets.
The timeout took 74 and 75, including withdrawal. The full run also
regenerated all twelve bank proofs. Both packet orders reproduced their
recorded receipt gas. These are local regressions with fixture checkpoints.
