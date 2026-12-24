# A received S03 note paid through both withdrawal routes

16 December 2026 · Loopback Osaka Anvil · one ETH note · separate gas payer

**ExitP withdrew the same 739 test wei for 8,475,228 gas, compared
with 11,101,677 gas on ordinary S03.** That saves 2,626,449 gas
(23.7%) for one recipient. Both transactions used the same 352-byte
statement, funded leaf, historical root, destination, ETH liability
and nullifier pair. A snapshot restored the state before each branch.
The recipient is paid once in any one history.

Both gas figures are of openings at Plonky3's own estimate of 104 bits, with challenges in a field of
192 bits. By our accounting no query count brings either to Everyday80 in that field
([parameters](hyperparameters.md)); a field of 256 bits would, at an estimated 13 to 17 million gas for
ExitP.

[Local receipts](pool5-exit-funded.json) · [Anvil test](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/scripts/p3-exit-private-fund.mjs)
· [Wallet control](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/web/scripts/p3-exit-private-control.mjs)
· [528-round layout](pool5-exit-private.md)

## What was funded

A test sender deposited 1,003 wei into the existing Lean-generated
standalone ETH vault. The regular S03 wallet sent 739 using encrypted
delivery without public routing hints, keeping 264 as change. A fresh
Node process opened the recipient's synthetic credential, downloaded
public history, decrypted the delivery and recovered the correct funded
position. It generated a conventional S03 withdrawal using the single
threaded browser Wasm library. The original atomic deployment accepted
it. Another fresh process saw no spendable recipient balance.

The harness used the same synthetic test input and salts to build the
[local native ExitP proof](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_private_exit.rs).
For the comparison a fresh Anvil deployed the
[dual router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
at the same nonce as the ordinary router. The constructor pins the new
router hash. The vault code, address, pool scope and original spend key
stayed the same. The harness checked every deployed runtime against
local artifacts and replayed the original encrypted send bytes. It then
published another deposit of seven wei. All three withdrawal packets
still referenced the preceding root.

| Alternate branch | Calldata | Calldata floor | Receipt gas |
|---|---:|---:|---:|
| Ordinary S03 | 64,164 B | 2,571,150 | 11,101,677 |
| ExitP with identical statement | 53,956 B | 2,158,390 | 8,475,228 |
| ExitP with fresh dummy salt | 53,732 B | 2,148,650 | 8,469,353 |

The third proof changes only the second burn in the public statement.
This distinguishes consumption of the funded input from refusal of
an identical dummy. Each packet paid independently in a fresh branch.
All nine ordered resubmissions, including cross-route resubmissions,
failed with no new logs or effects. A reverting destination rolled the
whole payment back. The harness also refused 23 changed calls covering
statement fields, proof sections and lengths. Every successful route
emitted the same compact event format. Fresh wallet discovery saw zero
remaining recipient notes in every branch. After the final payment the
vault held 271 wei, matching liability and the 264 + 7 still owed.
Neither the leaf count nor the current root advanced during withdrawal.

## What got cheaper

| Receipt attribution | S03 | ExitP |
|---|---:|---:|
| Intrinsic including calldata | 1,041,060 | 875,956 |
| Outer verification | 4,910,963 | 3,173,388 |
| Commitment opening | 5,007,771 | 4,288,304 |
| Router, vault and remainder | 141,883 | 137,580 |

The floor is already covered by the receipt. The raw call traces give
inclusive child costs. Inside the outer check, ordinary wiring fell
from 3,516,225 to 1,340,334 gas while regular wiring rose from 733,083
to 1,217,003. Inside the opening, ring work still cost 1,805,010 gas.
To reach 8M this particular exit needs a further 475,228 gas reduction.
Even removing the entire router and vault cost would be insufficient.

The ordinary deposit, send including root publication and one specialized
withdrawal cost **19,967,296 gas** together. Excluded are the unrelated
seven-wei deposit, deployment, control forks, failed calls and off-chain
work. Setup grew from 32,101,227 to 59,066,651 gas. Holding the measured
saving fixed, eleven one-note exits cover the additional setup gas.
The test deployment duplicates several verifier components and uses
the standard bootstrap constructor with its eleven dependency pins.
The harness separately checks the extra ten exit modules before funding.
This test arrangement is insufficient as a public deployment procedure.

An earlier prototype run with separate proofs, encrypted delivery and payout address
cost 11,095,869 gas for S03 and 8,463,474 gas for ExitP. Changing
the dummy salt gave 8,471,606 gas. The main table and receipt file
refer to the native replay only.

## Implementation boundaries

| Step | Implementation in the native replay |
|---|---|
| Circuit layout | The [static schedule](../../dreggference/lean/Dreggference/Evm/ExitP.json) comes from the earlier exploratory compiler. Rust and Lean consume the pinned artifact. Its derivation has yet to be formally verified. |
| Local deployment | [Lean](../../dreggference/lean/Dreggference/Evm/ExitP.lean) reads and pins the graph, links the module addresses and compiles EvmDsl to bytecode. The test uses a warm local S03 deployment plan and the existing Solidity constructor. |
| Ordinary payment and recovery | The TypeScript wallet and Rust Wasm module run under Node. Each process opens a test PRF and uses read-only loopback RPC. There is no real passkey in this experiment. |
| Witness | The wallet computes both public statements and returns the synthetic note salt, dummy salt, index and path to the local test. The [Rust fixture helper](https://github.com/emberian/dregg-winter-workshop/blob/00589ff27/dreggference/scripts/exit_private_plan.rs) derives the fixed test credential for that wallet. Real credentials must remain in custody. |
| New proof | The Rust [issuer and verifier](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_exit.rs) run the sumchecks and binary WHIR. The [Rust exporter](https://github.com/emberian/dregg-winter-workshop/blob/6def435f8/dreggference/crates/dreggference-p3/src/p3_exit_wire.rs) creates the proof body, including ring advice. |
| Actual acceptance | Lean-generated EVM runtimes compute the statement checks, transcript, wiring, opening and vault transition. No host verdict authorizes payment. |
| Raw tests | The Node harness drives the local fixture and ABI calls, compares the emitted outer reading against the native issuer, checks the opening, then verifies receipts, logs, balances and refusal paths. |

The original prototype used Python for offline graph generation and test
orchestration. The native replay uses the pinned graph and warm S03
plan directly. Neither replay used Python proof generation or Python
vault verification.

Move witness assembly and packet encoding inside Rust custody before
integrating the specialized route into the browser. Only a full payout
of one standard positive ETH note qualifies. The dedicated selector
reveals this shape. The experimental native issuer lacks S03's rank
screen. The exercise establishes neither general hiding nor
cryptographic soundness.

## Reproduce locally

Plan the [atomic S03](pool5-atomic.md) deployment and the same deployment
with ExitP for Anvil's first account on chain 31337 from nonce zero, with the
matching single-threaded Wasm library and warm native dependencies.

```sh
out=$(mktemp -d)
export DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
anvil0=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
scripts/build-pool5-private "$out/issuer"
scripts/emit-pool5 s03 31337 "$anvil0" 0 "$out/s03"
scripts/emit-pool5 exitp 31337 "$anvil0" 0 "$out/exitp"
cargo run --locked -p dreggference-p3 --bin eth-deploy -- payment "$out/s03" "$out/s03.json"
cargo run --locked -p dreggference-p3 --bin eth-deploy -- payment "$out/exitp" "$out/exitp.json"
cd dreggference/web
node scripts/p3-exit-private-fund.mjs "$out/s03.json" "$out/exitp.json" \
  "$DREGGFI_WASM_OUT/dreggfi_vault.wasm" "$out/issuer" "$out/results.json"
```

The whole deployment and an ExitP withdrawal, natively:
`cargo test -p dreggference-p3 --test sepolia_redeploy -- --ignored` (chain 11155111, with an
S03 transfer and the inference escrow).

The report contains public counters only. Fresh proofs and addresses
cause small differences.
