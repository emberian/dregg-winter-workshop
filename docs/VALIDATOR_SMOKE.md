# Live `solana-test-validator` Multi-Program Smoke Verification

This document records the live localnet multi-process verification run of [`scripts/localnet_validator_smoke.sh`](../scripts/localnet_validator_smoke.sh) against a fresh local `solana-test-validator` (`http://127.0.0.1:8899`, faucet `9900`, PID tracked strictly in `/tmp/dreggference-smoke.pid` and stopped cleanly by PID file on exit).

---

## 1. Exact Command to Reproduce

```bash
# Builds all 4 Solana SBF .so binaries + dreggference-node --release,
# boots a fresh solana-test-validator, deploys and verifies all 4 programs,
# and executes a live 3-custodian + 1-worker HTTP/TCP confidential AI job:
./scripts/localnet_validator_smoke.sh
```

> [!NOTE]
> `scripts/localnet_validator_smoke.sh` is strictly localnet-only: it refuses any `mainnet` RPC URL and verifies `getGenesisHash != 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d` before deploying or sending transactions.

---

## 2. Compiled SBF Programs & Live Localnet Deployments

Toolchain: `cargo-build-sbf 4.0.0` (`platform-tools v1.53`, `rustc 1.89.0`), `solana-test-validator 4.0.2`.
Localnet validator genesis hash: `4WSmTzGQb5ysZM2Q1qksvWFr2PP85HceAiZqg9c5Q4mP`.
Deploy authority: `VSkRNPch7iXzHgfTTMMa9yXowSDGpPhWyL5u6EQfbuh`.

| Program Crate | `.so` Size (B) | Binary SHA-256 | Localnet Program ID | Deploy Slot | Rent Balance (SOL) | Deploy Tx Signature |
| --- | ---: | --- | --- | ---: | ---: | --- |
| `dreggference-program` | `532,216` (`520 KiB`) | `06d3b69b881cf20f…6f97c05b` | `3rCcxNMkDW9mchFmaF1PgBzi3gSXeJ4HTaapZcxCuMrf` | `19` | `3.70542744` | `4bKesfX6bdb7j5MToMsJLJLQ2j1TzZQYthb3DzjfHyxvuGW9cFmHXjMhtdpozmHZq6jhMeW7ggpCuoVoW5rh2xRF` |
| `dreggference-agent-vault` | `63,984` (`62.5 KiB`) | `9b5f35f976b73acc…41cf6b50` | `2BRoastjwXaHXy8Qdu8xFwZ4HSCin3Exo6ghGprdJri8` | `24` | `0.44653272` | `aaq4hisC2ExymUwJAyK8XPrTU8KasGCgfZmUWbdGtM99cJtYRdBaHHTE8REV7piNBntHND8NnQWkTTqswhHBUvc` |
| `dreggference-darkfba` | `18,432` (`18.0 KiB`) | `61fada148cbcf592…20b51f61` | `9pPu6wXpL655Quhs1rd7s7nkg74YBQS9UHFPG4PoiFkR` | `29` | `0.12949080` | `4moYfbo93ZC4PuSeVnBysgotSDCUEx6Rc1npyBRCSs1ZVwHB9WPTeJAzXHJsZWG6kwNwCtYJ5AgrYWAbaz3j8YqN` |
| `dreggference-col-dispute` | `32,968` (`32.2 KiB`) | `6b133f42f1755812…42a8641f` | `4Wwhszw12nV2LvziBtgSG1mnJoD2YqavjSx5eMhUc6KF` | `35` | `0.23066136` | `sENU9sNU1nwYKAWtRaVhpqER4sKpUvcwFXM1faCr1pCAJy1cxG8paCn435SBU8W5qw3VHDAcafja5xBjpP6fQ9z` |

Every deployed program was verified immediately via `solana program show <PROGRAM_ID>` under `BPFLoaderUpgradeab1e11111111111111111111111`.

---

## 3. Live Multi-Process Confidential Inference & Settlement Flow

Against deployed `dreggference-program` (`3rCcxNMkDW9mchFmaF1PgBzi3gSXeJ4HTaapZcxCuMrf`) and freshly minted localnet Token-2022 `$DREGG` (`3f5RY6i9YcfEBr2Q7Z5e366jzQUkRm92LxYyckWc1LQE`), three separate `dreggference-node custodian` processes (`127.0.0.1:19100..19102`) and one `dreggference-node worker` process (`127.0.0.1:19103`, `strict_models=true` pinned to verified `PTQ1_0` Merkle root `97656d65dd479137305d04a6b33059c37b1bf3c0fd9d544bee82370b54ccfce4`) communicated over the HTTP/TCP peer mesh (`PeerHttpServer` + `HttpPeerBus`) and settled a confidential `Optimistic` prompt (`1.000000 $DREGG` escrow):

| Step | Slot | Measured CU | Confirmed Localnet Signature |
| --- | ---: | ---: | --- |
| `init-config` (`70/15/15`, `50%` slash, `8/20/100` slot windows) | `56` | `23,825` | `4eDaGqZnTeXajr8133Sy7Zg77hhrEU9wdtRSVt4ofRnSr5FjWrzt13XLGUZVHmgGFL5h453rdixZuHqeGsHuyFY6` |
| `register-model` (`model_id = 1`, `ptq1_merkle_root = 97656d65…`) | `57` | `6,398` | `521YwJLSCgc62FbUJRmbpkVDo8VeXWaY97WJ33HmbiME46yoc8kpWn2GwMLRyeAoDndd7sjogUMCe2aDeGoTZMW9` |
| `bond` Custodian 0 (`50,000` `$DREGG` Token-2022) | `58` | `34,887` | `4qKrNVCEe6sTMfHfPyaay8PeU6Au23xd2J6iVxzEC4iR9NG2aiYM7ia37QuKRftAGy3dXGRr4G9ZwWePWmtKVPA5` |
| `bond` Custodian 1 (`50,000` `$DREGG` Token-2022) | `59` | `30,404` | `Nr2puv1dwy1Rx4dL4yiUBJ5TLTUgYSmE57JtZRbxsaprpQLNnHdYcveafvL69UR39F7i3hVwMsVWUfbk4AXqZdg` |
| `bond` Custodian 2 (`50,000` `$DREGG` Token-2022) | `60` | `28,909` | `3ELQxMYiHiVeRnCRkk5EuJmCqW6pVCiRrAPifac9DEa2DDFLXZWTXYp1RHmChSgNQBxVeDENNSg4asCzRiqNpmuo` |
| `submit-prompt` (`job_id = 0`, `Optimistic`, `1.000000 $DREGG`) | `63` | `44,057` | `62qJnguPykbMLY4775rEaGYBwicBWijJrY5bARrmwNgr9zGrY6A5aj7Ty6B5K58xVo4dogRXeJ7c99nFj2wkqPjx` |
| `post-response` (Custodian 2 via HTTP/TCP peer mesh) | `64` | `16,116` | `24UXKmtCyVqfVP9NmWp6MyWxkJuTbfbNCovyNuX3rDFZBce5AKqMPasWKEHXnUtBReo4Sg3vjDrECuq8jXRjEAf6` |
| `settle-job` (post 8-slot challenge window, `$DREGG` `0%` surcharge) | `73` | `19,748` | `5vLybLuwiWUae8FkopELTvaEM12dbaCETQCBg3MhAkbNrnngBGD1Mxsheaqa2UChEWcdQJU6C8QpCTEYLyD3irMU` |

### Verified Post-Run State & Cleanup
- **User AEAD Decryption (`DFRS`):** `response DECRYPTED | job_id=0 gpu_worker=6AB5X99MX9FTFtZnsRkFQxbNtcK73383ZjrsCJ7gwyY2` matched the exact prompt submitted.
- **Exact `$DREGG` Settlement Split (`1.000000 $DREGG` escrow):**
  - `worker_ata`: **`0.85`** (`85%`, `0%` Builder Treasury surcharge in `$DREGG`)
  - `treasury_ata`: **`0`**
  - 3 custodians: `0.15` total (`0.05` each), `epochs_clean` incremented from `0` to `1` on all 3 `OperatorBond` PDAs.
- **Live JSON-RPC `getProgramAccounts`:** Confirmed **`7`** program-owned PDAs on localhost (`ProtocolConfig`, `OperatorRegistry`, `ModelRecord`, `3 × OperatorBond`, `PromptJob` in `Settled` status).
- **Clean PID Shutdown:** All 4 `dreggference-node` daemons and `solana-test-validator` (`PID 26273`) terminated strictly via their PID files on `EXIT`, leaving zero stray processes and zero stale PID files.
