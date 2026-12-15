# Spending the ETH note after restarting from Solana

A recipient can withdraw the exact **100 wei** delivered at index 5 using
its retained order, its wallet key and the opening recovered from the
settled Solana reservation. The [local rehearsal](../../dreggference/web/scripts/solana-exit.mjs)
closes the original browser context before the fill. The next context has
no access to the harness's EVM snapshot reader while it recovers and proves.

1. Deploy the Lean vault and either the [staged JSP2 verifier](joined-row.md)
   or the [experimental direct verifier](../../dreggference/web/scripts/p3-settle.mjs)
   on loopback Osaka Anvil. Publish five unrelated ETH deposits of 1–5 wei.
2. Replay the public [order fixture](../../dreggference/crates/dreggference-sdk/tests/fixtures/solana-fill.bin).
   The fill declares 99 wei and pays 100. Transactions 0 and 1 insert the
   note and commit the root in the same block. The [evidence generator](../../dreggference/scripts/solana_fill_evidence.py)
   reads the two occupied left siblings from the pre-fill frontier.
   [Execution evidence](solana-fill-evidence.md) binds them to the new
   root. The test administrator supplies the checkpoint to LiteSVM.
3. The [signed Solana test](../../dreggference/crates/dreggference-sdk/tests/support/origin_adapter.rs)
   funds the order with 5 SOL and checks payout and refund on separate
   forks. A fresh process recovers the opening from the strict paid
   reservation. Its 1,588 bytes contain a 32-byte root, 16-byte amount,
   4-byte index and 48 sibling hashes, ordered from the leaf up.
4. The [browser wallet helper](../../dreggference/web/src/solana-opening.ts)
   derives the proceeds note and checks ownership and path membership.
   The rehearsal rejects a truncated packet, a different owner and changes
   to the root, amount, index and siblings. Chrome generates a new proof
   of the sole real input and a full withdrawal. The verifier executes on
   the original vault. The recipient gains 100 wei and the vault retains
   the unrelated 15 wei. The [relayer](../../dreggference/web/scripts/row-settle.mjs)
   also checks rejection before verification and on replay.

## Local measurements

The two fill transactions used 75,537 and 73,881 gas. The execution
witness used 3,690 bytes plus the independent 92-byte pin. The strict
Solana payout including funding used three signed packets, 5,413 bytes,
63,819 CU and 25,000 lamports in fees. The permanent reservation grew by
68 bytes, requiring a 345,440 lamport rent top-up.

| Browser profile | Proof bytes | Withdrawal transactions | Calldata bytes | Total gas | Peak transaction gas |
|---|---:|---:|---:|---:|---:|
| JSP2 Everyday80 | 77,408 | 9 | 384,900 | 101,639,533 | 13,941,847 |
| JSP2 Standard128 | 86,912 | 9 | 394,980 | 102,691,156 | 13,941,775 |
| Direct P3, folded, log inverse rate 5 | 69,760 | 1 | 70,244 | 14,380,412 | 14,380,412 |
| Direct P3, folded, log inverse rate 8 | 59,328 | 1 | 59,812 | 13,042,243 | 13,042,243 |

The [direct-only browser wallet](p3-native-browser.md) proved the opening
in 1.24 s at rate 5 and 6.31 s at rate 8. Both runs included 19 rejected
calls covering missing or malformed proofs, altered statements and replay.
The rates identify distinct experimental programs. The [hiding analysis](p3-native-hiding.md)
leaves joint privacy under Fiat–Shamir and the quantum random-oracle
argument open. These receipts do not establish equivalence to either
JSP2 security profile.

The table covers verification and withdrawal. It excludes deployment,
initialization, deposits, fill and publication. Fresh proof randomness
changes the proof size and gas. These are local executions with a public
test key. The two chain histories use a fixed order and synthetic clocks.
The rehearsal assumes a trusted checkpoint and models neither consensus
nor real-world ordering or timeliness across chains.

## Replay

Use the [row verifier build instructions](joined-row.md#reproduce) and
the [origin and adapter SBF builds](solana-origin.md#reproduce-locally).
Run from the repository root with Chrome, Playwright and Foundry installed.

```sh
cd dreggference/web
export DSIG_THREADS=2
node scripts/evm-check.mjs --solana-exit
node scripts/evm-check.mjs --solana-exit --standard128
```

The script prints a fresh evidence directory and supplies it to the signed
test as `SOLANA_EVIDENCE_DIR`. The strict opening returns through
`SOLANA_OPENING_BIN`. For warm builds, `SOLANA_ORIGIN_TEST_BINARY` selects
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
the standalone evidence generator. Zero keeps the original first-insertion
format. At 15 the two lowest base-four digits both equal three, exercising
six left siblings and a carry into the next level. The standalone generator
uses placeholder verifier addresses and stops before any spend.
