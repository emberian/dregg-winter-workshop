# Localnet Validator Smoke Test

`scripts/localnet_validator_smoke.sh` runs an end-to-end deployment and live `DRGBIN01` / HTTP/TCP verification against an isolated `solana-test-validator`:

1. Compiles (unless `--skip-build`) both zero-alloc SBF programs (`dreggference_program.so` and `dreggference_col_dispute.so`) and the release `dreggference-node` binary.
2. Starts a fresh `solana-test-validator --ticks-per-slot 8` on a private ledger and deploys both SBF programs via `solana program deploy`.
3. Creates a Token-2022 `$DREGG` mint (`6` decimals, `freeze_authority = None`), calls `init-config` and `register-model` (Bonsai `5120 x 128` `PTQ1_0` tiles), and bonds two operators (`worker-honest` and `worker-cheat`) with `50,000 $DREGG` each.
4. Exports a signed `Everyday80` zero-weight `DRGSKT02` client bundle via `dreggference-node export-sketch`.
5. Launches `dreggference-node serve` (`--security 80`, `Everyday80` `StreamReinsPIRe-PTQ1` default with persistent `DRGBIN01` + wavefront `ksk` pre-staging) and `dreggference-node watcher`.
6. Opens a `$DREGG` `DRGCHN01` channel (`tx #1`), streams 3 `Everyday80` `DRGBIN01` **stream** (`b*` and `y_root`) queries as **Tier M mobile** (`--client-tier mobile --transport bin --spec-batch --sketch model.sketch`, **`0 B` raw trunk weights on client**, about `1.1 KB` downlink (`b*` of the live columns and the `y_root`), `tcp_conns = 1`, `sk_reads = 1` strictly post-settlement), exercises local `EdgeSovereignHead` + `SpecBatcher` (`T = 8`), verifies all `128` recovered integer `X * W` outputs bit-for-bit, and settles & closes the channel (`tx #2`). Asserts `worker = 0.3 $DREGG` (`100%`) and `treasury = 0 $DREGG` (`0%`).
7. Launches an adversarial worker (`--cheat-cell 0:17`), queries it as **Tier P browser** (`--client-tier browser --transport bin --sketch model.sketch`, **`0 B` raw weights on client**), confirms `b*`-only pre-decrypt verification rejects with `0` secret-key reads and `0` payment signed, automatically challenges `/evidence/row`, and verifies the HTTP Bounty Watcher convicts column `17` on-chain via `PTJ1` (`132,095 CU`) and slashes `50/50` (`12,500 $DREGG` watcher bounty, `12,500 $DREGG` treasury).
8. Cleans up every child daemon strictly by PID file via the `EXIT` trap.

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
  dreggference_program.so           158568 B  sha256=7670b6cbd46bcf43d5561ed93a04cef3355bdc69a0abfa32107566c444c23b87
  dreggference_col_dispute.so        45136 B  sha256=101a6ce354a947fef4aad306f8b4f56b2517ac1a06588774ed8298c0ff9dc3c3
init-config OK | cu=11076
register-model OK | model_id=1 num_layers=1 dims=5120x128 cu=6583
bond OK | amount=50000000000 cu=21745
open-channel OK | deposit=1000000 cu=35702
export-sketch OK | model_id=1 matrices=1 tier=Everyday80 signed=true bytes=1289747
query OK [1/3] | tier=mobile(Tier-M) transport=bin mode=StreamReinsPIRe(Everyday80) seq=1 cum_fee=100000 downlink=~1.1KB tcp_conns=1 sk_reads=1
query OK [2/3] | tier=mobile(Tier-M) transport=bin mode=StreamReinsPIRe(Everyday80) seq=2 cum_fee=200000 downlink=~1.1KB tcp_conns=1 sk_reads=1
query OK [3/3] | tier=mobile(Tier-M) transport=bin mode=StreamReinsPIRe(Everyday80) seq=3 cum_fee=300000 downlink=~1.1KB tcp_conns=1 sk_reads=1
mobile EdgeSovereignHead + SpecBatcher OK | T=8 vocab=64 hidden=1024
channel settled & closed | seq=3 cum_fee=300000 cu=49546
[smoke] Verified all 128 exact integer X*W cells under Everyday80 StreamReinsPIRe!
[smoke] Post-channel balances: worker=0.3 $DREGG (expected 0.3), treasury=0 $DREGG (expected 0)
ALERT: b*-only pre-decrypt check REJECTED row=0 seq=1 (0 sk reads, 0 payment signed!) -> challenging /evidence/row...
ALERT: pre-decrypt Settled REJECTED row=0 seq=1 (0 sk reads, 0 payment signed!)
watcher CONVICTED & SLASHED | row=0 col=17 resolve_cu=Some(132095) slash_cu=Some(36518)
[smoke] Post-slash $DREGG balances: watcher_bounty=12500 (expected 12500), treasury=12500 (expected 12500)
```
