# Paying a named ETH recipient from Solana

The [local rehearsal](../../dreggference/web/scripts/solana-exit.mjs)
funds a fresh order before the solver pays ETH. The recipient closes the
browser before the fill. A new browser context withdraws the **actual**
proceeds with the wallet key, the 596-byte order and the opening from
the settled reservation. No EVM event or snapshot reader enters recovery.

1. Deploy the Lean vault and either the [staged JSP2 verifier](joined-row.md)
   or the [experimental direct verifier](../../dreggference/web/scripts/p3-settle.mjs)
   on loopback Osaka Anvil. A random deployer nonce varies the vault
   address. Read the actual pool ID, scope, chain ID and latest timestamp.
2. Chrome opens a new wallet. Its public descriptor goes to the
   [named intake](../../dreggference/crates/dreggference-sdk/tests/support/named_forward.rs).
   The [billing signer](../../dreggference/crates/dreggference-sdk/src/named_recipient/eth.rs)
   attests the order for the scoped contact. The payer
   opens the encrypted reply, checks the order against the contact and
   price limits, and approves it. Rotating the alias leaves that order intact.
3. The [Solana bank](../../dreggference/crates/dreggference-sdk/tests/support/origin_ipc.rs)
   announces the program, genesis and checkpoint adapter before the request,
   then reserves 5 SOL in LiteSVM. The harness checks the signed transaction
   against the deployment and order. It tests rejection of a corrupt signature,
   a different order salt and a mismatched adapter.
   Chrome checks the intended ETH note owner and
   closes. The [solver](../../dreggference/scripts/solana_fill_evidence.py)
   fills after five unrelated deposits of 1–5 wei. It declares 99 wei and
   pays 100. The default transaction calls the vault twice and checks
   both results. [Atomic publication](solana-fill-evidence.md) binds
   all three events in one receipt. The negative control forces the
   second call to fail and checks rollback of the first.
4. The harness reads a retained head and verifies the vault runtime on
   its Anvil instance. By default this is 64 blocks **after** publication.
   The [history cursor](solana-history.md) authenticates the walk back to
   publication from untrusted headers. A separate discarded fork supplies
   a post-expiry absence under its own retained head. The bank exercises [payout and refund](../../dreggference/crates/dreggference-sdk/tests/support/origin_adapter.rs)
   on separate forks. A fresh process recovers the opening from the strict paid
   reservation. Its 1,588 bytes contain a 32-byte root, 16-byte amount,
   4-byte index and 48 sibling hashes, ordered from the leaf up.
5. The [browser wallet helper](../../dreggference/web/src/solana-opening.ts)
   derives the proceeds note and checks ownership and path membership.
   The rehearsal rejects a truncated packet, a different owner and changes
   to the root, amount, index and siblings. Chrome generates a new proof
   of the sole real input and a full withdrawal. The verifier executes on
   the original vault. The recipient gains 100 wei and the vault retains
   the unrelated 15 wei. The [relayer](../../dreggference/web/scripts/row-settle.mjs)
   also checks rejection before verification and on replay.

The passkey PRF is simulated with 32 fresh random bytes held in memory.
The wallet, billing service, directory, bank and solver all run under
local test control. The harness trusts the bank for inclusion and injects
the destination checkpoint. These tests do not establish remote finality,
real-world timeliness, durable enrollment or human approval.

## One Powercall through actual withdrawal

[Public test summary](solana-order-run.json) · [Controller](../../dreggference/crates/dreggference-sdk/tests/support/origin_lair.rs) · [Proof obligations](solana/OBLIGATIONS.md)

The portal derives the real request port with the bus omitted from the
inputs. The billing signer reviews those terms. The owner signs the
same completed terms, reserves the callback and leaves before the maker
funds the order. The local bank attests the exact open PDA. Both test
forks copy the same pending directory. They are mutually exclusive
histories. Never fork an authority directory for a live order.

The original callback expires at era 13. At era 15 the controller
reconstructs it from the funded approval and attaches another observation.
It verifies the signed retained tip, complete descending chain and
receipt or absence. Only after confirming the actual balance changes
and exact predicted account does the test bank acknowledge the decision.
A second submission at era 16 yields the same decision. A new process
without signing keys replays the archive under the original policy and
terminal pin. The recipient independently reconstructs the opening
from the bank and its wallet checks and spends it. The Lair moves no SOL.

| One local order with 64 nonempty descendants | Paid | Alternative refund |
|---|---:|---:|
| Signed Solana v1 transactions | 5 | 5 |
| Signed bytes | 16,477 | 15,951 |
| CU including funding and cleanup | 237,068 | 215,373 |
| Peak CU | 60,715 | 57,683 |
| Fees in lamports | 50,000 | 50,000 |
| Permanent rent in lamports | 3,723,640 | 3,378,200 |

The 3,348-byte DRGFEV05 evidence fit alongside both closes in one final
transaction. A 3,497-byte fresh capture needed an additional upload.
The paid branch used 165,567 target gas for fill and publication and
101,647,094 gas for nine withdrawal transactions. The 77,648-byte
Everyday80 proof withdrew exactly 100 wei. A separate Standard128
run at index 15 with a direct checkpoint withdrew 177 wei under a
2,000,000,001-lamport order. Both were local JSP2 payments.

Run `SOLANA_RUN_SUMMARY=/new/path.json scripts/check-solana-intents --forward`
with a new file path. The optional summary contains public test counters,
intent and decision IDs, no signing material. It is an observation of a
test, not an independently verifiable certificate. Set `SOLANA_DELAYED=1`
for the adjacent-block control or `SOLANA_HISTORY_LINKS=0` for a direct
checkpoint. The Lair envelope currently admits 50,000 bytes of evidence
including the history and framing. Larger histories require a closer
checkpoint or another representation. The signed tip is administered
locally. The bank remains live during the two process restarts.

## Earlier local measurements

These earlier measurements use a direct pin (`SOLANA_HISTORY_LINKS=0`).
Each row used a different vault, wallet, order and solver. The default
order paid 100 wei. The index 15 run reserved 2,000,000,001 lamports,
requested at least 123 wei and paid 177. The two deep runs also checked
the program, genesis and adapter against the bank's deployment announcement.

| Index | DRGFEV04 bytes | Signed bytes | Solana CU | Additional rent in lamports |
|---:|---:|---:|---:|---:|
| 5 | 4,484 | 6,207 | 78,380 | 345,440 |
| 15 | 4,529 | 6,252 | 73,292 | 995,680 |
| 4,095 | 5,174 | 6,897 | 79,344 | 2,946,400 |
| 4,096 | 4,713 | 6,436 | 87,170 | 182,880 |

The witness excludes the 92-byte checkpoint. Funding through strict
payout took three signed packets and 25,000 lamports in fees each time.
The reservation retains **18 left siblings at index 4,095 and one at
4,096**. Each nonzero index adds four bytes plus 32 bytes per retained
sibling. For the deep runs, Anvil mined up to 32 real deposits in each
block and the harness checked every receipt in nonce order.

| Browser profile | Index | Proving seconds | Proof bytes | Withdrawal transactions | Calldata bytes | Total gas | Peak transaction gas |
|---|---:|---:|---:|---:|---:|---:|---:|
| JSP2 Everyday80 | 5 | 2.28 | 77,744 | 9 | 385,252 | 101,650,552 | 13,942,135 |
| JSP2 Standard128 | 4,095 | 2.32 | 86,912 | 9 | 394,980 | 102,671,790 | 13,941,739 |
| Direct P3, folded, log inverse rate 5 | 15 | 1.21 | 70,112 | 1 | 70,596 | 14,190,667 | 14,190,667 |
| Direct P3, folded, log inverse rate 8 | 4,096 | 6.18 | 59,488 | 1 | 59,972 | 12,847,832 | 12,847,832 |

Gas covers verification and withdrawal. It excludes deployment,
initialization, deposits, fill and publication. Fresh proof randomness,
different paths and compiler changes can affect the measurements.
Each [direct wallet](p3-native-browser.md) run included 19 rejected
calls covering missing or malformed proofs, altered statements and replay.
The rates identify distinct experimental programs. The [hiding analysis](p3-native-hiding.md)
leaves joint privacy under Fiat–Shamir and the quantum random-oracle
argument open. These receipts do not establish equivalence to either
JSP2 security profile.

## Replay

Use the [row verifier build instructions](joined-row.md#reproduce) and
the [origin and adapter SBF builds](solana-origin.md#reproduce-locally).
Run from the repository root with Chrome, Playwright and Foundry installed.

```sh
cd dreggference/web
export DSIG_THREADS=2
node scripts/evm-check.mjs --solana-exit
SOLANA_ETH_POSITION=4095 SOLANA_ETH_TTL=14400 node scripts/evm-check.mjs --solana-exit --standard128
```

To vary the local example, set `SOLANA_ETH_LAMPORTS` (source principal),
`SOLANA_ETH_WEI` (minimum), `SOLANA_ETH_DELIVERY` (actual payment, default
minimum plus one), `SOLANA_ETH_POSITION` (0–4096) or `SOLANA_ETH_TTL`
(seconds after the deployment block, default 3,600). Allow time for all
unrelated deposits before expiry.

The script prints the public evidence directory and intent ID. It talks to
`origin_ipc::signed_named_forward` over stdin and stdout. No shared filesystem
is needed between the bank and browser. For warm builds, `SOLANA_ORIGIN_TEST_BINARY` selects
the SDK's `solana_origin` test executable and `ROW_TEST_BINARY` selects the
wire crate's `row-lab` test executable. Both support absolute paths.
`DREGG_PROGRAM_SO` and `DREGG_FILL_ADAPTER_SO` select matching SBF artifacts.

For the direct experiment, use the [single-threaded direct wallet build](p3-native-browser.md)
with the same `--rate` and `--folded` settings as the verifier. From the
repository root, with `WALLET` pointing to the matching WASM file, run

```sh
python3 -B dreggference/scripts/p3_native.py --solana-exit --rate 5 --folded --wasm "$WALLET"
```

Use a separate rate 8 wallet for `--rate 8`. The direct launcher accepts
`--warm` for prebuilt opening modules and `--programs` for the two
wiring evaluators.

To exercise the index encoding without the browser, pass `--position N` to
the standalone evidence generator. Use `--legacy` to replay the original
same-block fixture format. At 15 the two lowest base-four digits both equal three, exercising
six left siblings and a carry into the next level. The standalone generator
uses placeholder verifier addresses and stops before any spend. Add
`--publish-each` to publish each prior root in a separate transaction.
