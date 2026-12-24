# Alice pays Bob and Bob pays back from a reopened wallet

16 December 2026 · paired D12 · private Agave 4.0.2 · [observations](pool5-sbf-paid.json) · [acceptance plan](settlement-finish.md)

A single private validator finalized two consecutive opcode 103
transactions from two independent Chrome virtual passkeys. A Token-2022
deposit funded 25 test units. Alice paid Bob one, went offline, and
Bob opened a fresh wallet, found that unit and spent half back to
Alice. Alice recovered 24.5 units. Bob retained 0.5. Both wallets
discarded origin storage on departure. The two spends created four
distinct spent-marker accounts and advanced the count 1 → 3 → 5.
Both the vault liability and token backing stayed at 25,000,000 base
units. No public deployment or network transaction took place.

## Paid work

| Agave legacy packets | Alice | Bob | Both |
|---|---:|---:|---:|
| Browser request bytes | 459,563 | 456,803 | 916,366 |
| JoinSplit proof bytes | 264,218 | 257,978 | 522,196 |
| Upload, growth and freeze transactions | 286 | 279 | 565 |
| Verification transactions | 91 | 91 | 182 |
| Final executions | 1 | 1 | 2 |
| Signed transactions | 378 | 371 | 749 |
| Signed bytes | 366,183 | 358,117 | 724,300 |
| Compute units | 90,758,418 | 90,651,408 | 181,409,826 |
| Fees in test lamports | 1,990,435 | 1,951,757 | 3,942,192 |
| Finalized local slot | 397 | 828 | — |

The largest signed packet was 1,201 bytes. Peak compute was 1,163,424
per transaction. Fees include the test priority price. The operator
funded the stages. Table totals exclude the thirteen setup transactions,
temporary rent, persistent account funding and off-chain proof work.
Of 565 upload and staging calls, 557 carried proof chunks. The
association proof ends at the Rust host. Making it smaller does not
remove the 557 chunks sent to the program.

The same browser bytes also settled in an isolated LiteSVM bank through
signed v1 transactions. Including the final execution, Alice used 160
packets and Bob 158. Each spent about 90.5M CU. Each bank initialized
its own verifier. LiteSVM uploaded the entire verification key, whereas
the Agave rehearsal started with the unfrozen 2,820,984-byte key in
genesis and executed validation and freeze. See [the single-leg
setup](pool5-agave.md) for program hashes, test setup and timing limits.
An earlier verifier image failed key freeze at the compute cap.
The tested image cannot be inferred from the name of the deployment
directory.

## Decision path

1. The [real wallet UI](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts) made a
   direct D12 Flat Everyday80 proof and one two-member D6 Qrom148
   Uniform association proof. When the test removed the paired capability
   during proving, the page refused to post. A fresh opt-in was required.
2. [Test transport](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/web/scripts/paired-bank.mjs)
   forwarded the browser's original octet-stream body to the linked
   Rust daemon test. Public synthetic deposit arguments and the encrypted
   deposit memo were provided once. No transfer note opening was passed
   to the agent, signer or verifier. The relay rechecked its live
   association roots and both ordered links before any submission.
3. [The signed control](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/paired_sbf.rs)
   installed the programs and pushed the same proof through the SDK
   and LiteSVM. It checked the real deposit, both marker accounts,
   log, current root, closed stage, backing and liability.
4. [The Agave driver](../../dreggference/crates/dreggference-node/tests/pool5_agave.rs)
   uploaded, verified and paid on a separate loopback validator. It
   used the same validator for both legs. Only a finalized payment
   with the expected event, root, count, markers, program ownership,
   token balance and liability could produce the observation.
5. [The linked relay test](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/paired_session.rs)
   compared the validator observation with the signed control and
   passed the actual signature into the normal mirror commit. It
   reloaded the ledger from disk, rebuilt the note tree, association
   trees and spent set, refused replay and supplied the daemon sync
   page to the next browser. No JavaScript balance mutation or synthetic
   payment signature determined either transfer.

## What remains separate

The test intercepts browser HTTP and connects it to the linked Rust
test over a private pipe. The faucet and initial network description
are fixtures. The Agave driver uses real signed transactions and
loopback RPC. The running public daemon's listener, production
submission scheduler, deployment configuration and network consensus
are outside the test. The local validator has a different actual
genesis from the browser's configured domain. The test uses the
browser's fixed identifiers for the isolated payment pool.

The same mirror's durable encrypted history survived. The test does
not recover from total loss of that history. The association policy is
host enforced. Neither the program receipt nor the local RPC
observation proves compliance to an independent chain-only verifier.
An application payment, reserve-backed exit, direct Pool5 transfer
and Spine ledger entry carry different rights.

## Reproduce

Use [the private two-module Wasm build](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/wasm/PAIR.md)
and [Agave setup](pool5-agave.md) on a loopback-only Linux test host.
Set absolute paths for `DREGGFI_WASM_OUT`, `DREGG_PROGRAM_SO` and
`DSIG_SOLANA_SBF_SO`. For the validator run, set `POOL5_AGAVE_TEST`
to the compiled node integration test and `DREGG_PAIR_AGAVE_RUNNER`
to the absolute path of `scripts/check-pool5-agave`. Run
`scripts/check-pool5-preproduction wallet`. Omitting the Agave runner
selects signed LiteSVM only. The browser's ordinary non-paired
smoke test is a separate fixture.

The test requires the daemon test binary with both `pool5-pair-lab`
and `litesvm-harness`. The default command builds it with offline
Cargo. The measured run used warm workshop libraries on the private
build host with a prebuilt executable through `DREGG_PAIR_DAEMON_TEST`.
The adapter forwarded stdin and stdout to that host and supplied the
local program paths there. It never contacted a public RPC. The two
local signatures in the archive are not public Explorer receipts.
