# Localnet Validator Smoke Test

`scripts/localnet_validator_smoke.sh` runs an end-to-end deployment and live HTTP/TCP verification against an isolated `solana-test-validator`:

1. Compiles (unless `--skip-build`) both zero-alloc SBF programs (`dreggference_program.so` and `dreggference_col_dispute.so`) and the release `dreggference-node` binary.
2. Starts a fresh `solana-test-validator --ticks-per-slot 8` on a private ledger and deploys both SBF programs via `solana program deploy`.
3. Creates a Token-2022 `$DREGG` mint (`6` decimals, `freeze_authority = None`), calls `init-config` and `register-model` (Bonsai `5120 x 128` `PTQ1_0` tiles), and bonds two operators (`worker-honest` and `worker-cheat`) with `50,000 $DREGG` each.
4. Launches `dreggference-node serve` (`--security 80`, `Everyday80` `StreamReinsPIRe-PTQ1` default) and `dreggference-node watcher` over local HTTP/TCP.
5. Opens a `$DREGG` `DRGCHN01` channel (`tx #1`), streams 3 `Everyday80` `StreamReinsPIRe-PTQ1` HTTP queries (`55,296 B` KSK upload per prompt, `sk_reads = 1` strictly post-settlement), verifies all `128` recovered integer `X * W` outputs bit-for-bit, and settles & closes the channel (`tx #2`). Asserts `worker = 0.3 $DREGG` (`100%`) and `treasury = 0 $DREGG` (`0%`).
6. Launches an adversarial worker (`--cheat-cell 0:17`), queries it over HTTP, confirms pre-decrypt `Settled` rejects with `0` secret-key reads and `0` payment signed, and verifies the HTTP Bounty Watcher convicts column `17` on-chain via `PTJ1` (`132,111 CU`) and slashes `50/50` (`12,500 $DREGG` watcher bounty, `12,500 $DREGG` treasury).
7. Cleans up every child daemon strictly by PID file via the `EXIT` trap.

## Usage

```bash
# Full build + live validator smoke run
./scripts/localnet_validator_smoke.sh

# Reuse freshly built SBF .so files and release binary on a custom RPC port
./scripts/localnet_validator_smoke.sh --skip-build --rpc-port 18899

# Deploy both SBF programs and verify on-chain loader metadata only
./scripts/localnet_validator_smoke.sh --deploy-only
```

## Representative Output

```text
[smoke] Compiled SBF Binary Inventory (2 zero-alloc programs):
  dreggference_program.so           150600 B  sha256=2364653deeda3977d178044bbf725f20cd8415819cc7654d7d0813a5db6a0cc1
  dreggference_col_dispute.so        44464 B  sha256=d2b21c71a3c6ccceb12ba2972c822c099af4c5d39d9ce00b26ecdc92ca830d04
init-config OK | cu=11076
register-model OK | model_id=1 dims=5120x128 cu=6571
bond OK | amount=50000000000 cu=17245
open-channel OK | deposit=1000000 cu=31191
query OK [1/3] | mode=StreamReinsPIRe(Everyday80) seq=1 cum_fee=100000 upload=55296B sk_reads=1
query OK [2/3] | mode=StreamReinsPIRe(Everyday80) seq=2 cum_fee=200000 upload=55296B sk_reads=1
query OK [3/3] | mode=StreamReinsPIRe(Everyday80) seq=3 cum_fee=300000 upload=55296B sk_reads=1
channel settled & closed | seq=3 cum_fee=300000 cu=52546
[smoke] Verified all 128 exact integer X*W cells under Everyday80 StreamReinsPIRe!
[smoke] Post-channel balances: worker=0.3 $DREGG (expected 0.3), treasury=0 $DREGG (expected 0)
ALERT: pre-decrypt Settled REJECTED row=0 seq=1 (0 sk reads, 0 payment signed!)
watcher CONVICTED & SLASHED | row=0 col=17 resolve_cu=Some(132111) slash_cu=Some(29018)
[smoke] Post-slash $DREGG balances: watcher_bounty=12500 (expected 12500), treasury=12500 (expected 12500)
```
