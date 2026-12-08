# Localnet Validator Smoke Test

`scripts/localnet_validator_smoke.sh` runs an end-to-end deployment and live `DRGBIN01` / HTTP/TCP verification against an isolated `solana-test-validator`:

1. Compiles (unless `--skip-build`) both zero-alloc SBF programs (`dreggference_program.so` and `dreggference_col_dispute.so`) and the release `dreggference-node` binary.
2. Starts a fresh `solana-test-validator --ticks-per-slot 8` on a private ledger and deploys both SBF programs via `solana program deploy`.
3. Creates a Token-2022 `$DREGG` mint (`6` decimals, `freeze_authority = None`), calls `init-config` and `register-model` (Bonsai `5120 x 128` `PTQ1_0` tiles), and bonds two operators (`worker-honest` and `worker-cheat`) with `50,000 $DREGG` each.
4. Registers each operator's Ed448 identity on chain with `register-node-id` (proof of possession verified in cranked steps). A `DRGTAB01` escrow can only be opened to an operator whose identity is verified.
5. Launches `dreggference-node serve` (`--security 80`, persistent `DRGBIN01`, wavefront `ksk` pre-staging, `--ed448-key`).
6. Opens a `$DREGG` `DRGTAB01` PayWord escrow with `open-tab` (`10` ticks of `0.1 $DREGG`), exports a signed `Everyday80` zero-weight `DRGSKT03` client bundle, and streams 3 queries as Tier M mobile (`--client-tier mobile --transport bin --spec-batch --sketch model.sketch`, no raw trunk weights on the client). Each answer is checked before decryption and then paid with one `DTIK0001` tick; `--claim` has the worker land its voucher with `CLAIM_PQ_TAB_TICKS`. The script verifies all `128` recovered integer `X * W` outputs and asserts `worker = 0.3 $DREGG` (`100%`) and `treasury = 0 $DREGG` (`0%`).
7. Launches an adversarial worker (`--cheat-cell 0:17`), opens a SOL escrow to it, queries it as Tier P browser, and confirms the pre-decrypt check rejects the answer with `0` secret-key reads and `0` ticks released.
8. Cleans up every child daemon strictly by PID file via the `EXIT` trap.

The script does not drive on-chain bond slashing of the false receipt (`OPEN_BOND_DISPUTE`, `Dispute58`, `SETTLE_BOND_SLASH`) and does not wait for the escrow expiry windows; the unspent deposits become refundable with `expire-tab` once `slot > expiry + grace`.

## Usage

```bash
# Full build + live validator smoke run
./scripts/localnet_validator_smoke.sh

# Reuse freshly built SBF .so files and release binary on a custom RPC port
./scripts/localnet_validator_smoke.sh --skip-build --rpc-port 18899

# Deploy both SBF programs and verify on-chain loader metadata only
./scripts/localnet_validator_smoke.sh --deploy-only
```

## Output

The compute-unit figures printed by each command are those of the run. No reference transcript is kept here: the escrow commands have not been run against a validator since they replaced the channel commands.
