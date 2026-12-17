# Repeatable Solana and bank checks

The funded local Solana journeys are named cargo tests in
`dreggference-sdk`. They are `#[ignore]`d because they need three built
SBF v3 images. No wallet account, remote RPC or public deployment is
needed. There is no scheduled CI job for these resources.

## Funded LiteSVM journeys

Build the three SBF v3 images when absent. The verifier needs the
row-verifier feature.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
images=$(mktemp -d)
(cd dreggference/crates/dreggference-program &&
  cargo-build-sbf --arch v3 -j2 --sbf-out-dir "$images")
(cd dreggference/crates/dreggference-fill-adapter &&
  cargo-build-sbf --arch v3 -j2 --sbf-out-dir "$images")
(cd dsig-v2/crates/dsig-solana-sbf &&
  cargo-build-sbf --arch v3 -j2 --features row-verifier --sbf-out-dir "$images")
export DREGG_PROGRAM_SO="$images/dreggference_program.so"
export DREGG_FILL_ADAPTER_SO="$images/dreggference_fill_adapter.so"
export DSIG_SOLANA_SBF_SO="$images/dsig_solana_sbf.so"
```

Then run each case by exact name, one thread each:

```sh
t='cargo test --locked -j4 -p dreggference-sdk'
$t --test solana_origin -- --include-ignored --exact --test-threads=1 \
  open_solver_or_timeout competing_at_deadline origin_adapter::signed_checkpoint_settlement
$t --test row_stage -- --include-ignored --exact --test-threads=1 \
  row_reverse_order::intent_fixture::one_approval_under_competing_solvers sponsor_exit_turns
$t --test pool5_payword102_and_relayer_litesvm -- --include-ignored --exact --test-threads=1 \
  short_close_d12 payword_d12_sbf_collection_and_timeout independent_rfq_d12
```

Check that libtest reports eight passed tests in total: an exact filter
that matches nothing still exits successfully.

## What a pass covers

| Local exercise | Required behavior |
|---|---|
| Solana origin | Solver payout or timeout, competing submissions at expiry, signed checkpoint settlement and proven absence under the fixture pin |
| Wallet and sponsor | Competing solvers under one approval, both partially allocated stages closed under all four rival sweep combinations, sponsor exit budget of exactly 15,000 lamports and the exact returned balance |
| Pool5 D12 | Public collection and timeout each in one signed packet, both split withdrawals, full timeout withdrawal, private PayWord collection and timeout, bilateral RFQ and independent exits |

Every signed packet is sent through the tests' `Cost` helper
([support/v1.rs](../../../dreggference/crates/dreggference-sdk/tests/support/v1.rs)),
which asserts at most 4,096 signed bytes and sets a 1,400,000 CU limit,
so a packet over either limit fails the test. The tests print packets,
bytes, CU and fees for each close and its private exits. These are
randomized proofs, so packet counts vary. RFQ metrics describe the two
preparation legs. Registration, rejected controls, initial funding and
the subsequent RFQ exits do not belong in those two costs.

## Joint bank

The bank suite is its own locked Cargo workspace in
[panzk/research/bank](../../../panzk/research/bank). Its unit tests run with

```sh
cd panzk/research/bank && cargo test --release --locked -j4 --features evm-trace
```

Fresh proofs, separate-reader reopening and the signed local Osaka calls
for both bank orders come from that directory's own drivers. The
[baseline](../solana-bank-keccak.json) fixes the packet hashes,
replay sizes, refusal list, order set and gas floors. The native and
Keccak transcripts intentionally differ. Inspect the semantic and cost
delta before updating the fixture. Do not regenerate an expected result
as part of the test.

## Separate tests with additional dependencies

* [Browser intents](../../../scripts/check-solana-intents) runs the
  EVM-to-Solana reverse order with local browser and vault artifacts. [Browser rows](../../../scripts/check-solana-rows)
  exercises real Chrome proof production.
* [Agave wallet](../solana-agave-wallet.md) starts a local validator.
  The [direct bank gate](../solana-bank-gate.md) recorded actual local EVM
  funding, payout and refunds over Run10; its Lean builds with `lake build BankGate`.
  The separate PanZK packet checks leave field arithmetic in Rust.
* [Recovery](../check-recovery.sh) compares Lean and Rust short-receipt
  observations and checks the wider continuation laws. [Service](../../../scripts/check-solana-service)
  checks economic reasoning and Rust vectors.

The [forelog](FORELOG.md) lists journeys which still need a combined test.
For each new journey, keep the successful run, a false input, an interruption,
recovery by a fresh participant and the relevant cost measurements together.
Record who supplies every retained root. A local pin never establishes
remote finality.

## First use on Persvati

Two runs with the same three prebuilt host executables and three SBF images
exercised all eight named SDK tests. The split took 149 and 150 packets.
The timeout took 74 and 75, including withdrawal. The full run also
regenerated all twelve bank proofs. Both packet orders reproduced their
recorded receipt gas. These are local regressions with fixture checkpoints.
