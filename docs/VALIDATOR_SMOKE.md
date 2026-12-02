# Live `solana-test-validator` 3-Program Smoke Verification

This document records the live localnet multi-process verification run of [`scripts/localnet_validator_smoke.sh`](../scripts/localnet_validator_smoke.sh) against a fresh local `solana-test-validator` (`http://127.0.0.1:8899`, faucet `9900`, PID tracked strictly in `/tmp/dreggference-smoke.pid` and stopped cleanly by PID file on exit).

---

## 1. Exact Command to Reproduce

```bash
# Builds all 3 Solana SBF .so binaries + dreggference-node --release,
# boots a fresh solana-test-validator, deploys and verifies all 3 programs,
# and executes a live 3-custodian + 1-worker HTTP/TCP confidential AI job:
./scripts/localnet_validator_smoke.sh
```

> [!NOTE]
> `scripts/localnet_validator_smoke.sh` is strictly localnet-only: it refuses any `mainnet` RPC URL and verifies `getGenesisHash != 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d` before deploying or sending transactions. When `DREGG_LLAMA_BIN` and `DREGG_LLAMA_MODEL` are unset, the smoke worker explicitly passes `--backend mock-echo --allow-mock-echo` (the non-LLM CI/localnet protocol test harness).

---

## 2. Compiled SBF Programs & Live Localnet Deployments

Toolchain: `cargo-build-sbf 4.0.0` (`platform-tools v1.53`, `rustc 1.89.0`), `solana-test-validator 4.0.2`.
Localnet validator genesis hash: `DLps1A5NyDMb2sz17He5kyvMmVJ1xvjkWnEq8uUMrtYF`.
Deploy authority: `HnNkiEKWGpcYz3H6e2fgPjRFtL3cfb5Jgxjfje61RXS8`.

| Program Crate | `.so` Size (B) | Binary SHA-256 | Localnet Program ID | Deploy Slot | Rent Balance (SOL) | Deploy Tx Signature |
| --- | ---: | --- | --- | ---: | ---: | --- |
| `dreggference-program` | `540,816` (`528 KiB`) | `3e5d70cb8b6ecc2b…168615` | `8fJXVxeFDh4Qk2JJLDfbk6raWS6ASeM4uZZFZ2RDPGwE` | `20` | `3.76528344` | `4zDNELZxmULrv7VKaMPYruJowJv7bSwusVrTTmaHjSYpraZtSHfn9xzyVNwqW8ctvdiN4PepLmo3Q7szV7VwwKWd` |
| `dreggference-darkfba` | `18,432` (`18.0 KiB`) | `61fada148cbcf592…20b51f61` | `FGYAXS7WYyPDDgFEKVC28z4AJbbGBLZeWJXRdpCz67Yb` | `25` | `0.12949080` | `ndDMwRHr9SZE5CVrPitVdgxM6hBj4catYmyd6UN4aGnUxMjnKN3CNbDHKH7mhgGNRpFv2vgYJANo23z8tKPofxe` |
| `dreggference-col-dispute` | `32,968` (`32.2 KiB`) | `6b133f42f1755812…42a8641f` | `5mtDSdDhYLytVis13XRDqF8XMpdCdhjicSjPN4bYEkdu` | `30` | `0.23066136` | `4AjyLnVgpMCK3xqfutiZ9oPGjFTD2n5cqRpAwPngUCfpT1e4brSFvoBVE6b7pQErn28LXTc4HskAZNWxMBQqvZZc` |

Every deployed program was verified immediately via `solana program show <PROGRAM_ID>` under `BPFLoaderUpgradeab1e11111111111111111111111`.

---

## 3. Live Multi-Process Confidential Inference & Settlement Flow

Against deployed `dreggference-program` (`8fJXVxeFDh4Qk2JJLDfbk6raWS6ASeM4uZZFZ2RDPGwE`) and freshly minted localnet Token-2022 `$DREGG` (`3vKdFp1TT1EKrCpR7wgex2SbCioUT8iBj79ytwEQWAjm`), three separate `dreggference-node custodian` processes (`127.0.0.1:19100..19102`) and one `dreggference-node worker` process (`127.0.0.1:19103`, `--backend mock-echo --allow-mock-echo`, `strict_models=true` pinned to verified `PTQ1_0` Merkle root `97656d65dd479137305d04a6b33059c37b1bf3c0fd9d544bee82370b54ccfce4`) communicated over the HTTP/TCP peer mesh (`PeerHttpServer` + `HttpPeerBus`) and settled a confidential `Optimistic` prompt (`1.000000 $DREGG` escrow):

| Step | Slot | Measured CU | Confirmed Localnet Signature |
| --- | ---: | ---: | --- |
| `init-config` (`70/15/15`, `50%` slash, `8/20/100` slot windows) | `50` | `22,442` | `MZaDP5bxJYVWpVcQtCSY33CHaVMKaeER7MrwKX6njgcyPBKQGhoPwXs2VNTKk7EEMQyjTfQ7AYt5WiZ6y6gA4r6` |
| `register-model` (`model_id = 1`, `ptq1_merkle_root = 97656d65…`) | `51` | `5,066` | `33M1KzZF2LRUu7Xb4KwRqkUKVBEdAUAvbTjKaN3EWDhgQHT8xQmCTQ837GMspMWc3k77ax1ycwVZHcQc1jbBDFDY` |
| `bond` Custodian 0 (`50,000` `$DREGG` Token-2022) | `52` | `33,888` | `4mvemn53PfpgJcmhs7kwFkKnfDNdFhci6JZ3n4BbrTGpkbhhTK8fJNZAY33RmeYiQszNbLVe4KVKV9Zy5n4XoEEJ` |
| `bond` Custodian 1 (`50,000` `$DREGG` Token-2022) | `53` | `35,405` | `67LUZrSK3etEGXSAsmfbR8Vz5ri56j1mScPkh4S6PXiR2xNuchCThU8sEnLRYcTaz6tagq35kLeeweSWnFJbP8XQ` |
| `bond` Custodian 2 (`50,000` `$DREGG` Token-2022) | `54` | `33,910` | `27q1Up5v4s4W2RhCjak12q4kkLAMBMz62NfkaaeLqraexow3ueZ6UVv7nWNco7jDxsdC3DTs2be4PiGe1WDztCUG` |
| `submit-prompt` (`job_id = 0`, `Optimistic`, `1.000000 $DREGG`) | `57` | `49,223` | `29kiJAXqryCLSXS4T9RpjA2JFcZKeavzu4CVuzfnH8N28EssXq83apMCyusx84BPBWHQerdpH8vP1ahdyp52dhim` |
| `post-response` (Custodian 0 via HTTP/TCP peer mesh) | `58` | `31,436` | `3bLjbUxH83QjQyMoEU3YKY4A6VZeC16TELpcGH4stFp6MwMWAuVkyHnevbAz5mcySU19jCckz9X3PZ9F1MNRN9Xy` |
| `settle-job` (post 8-slot challenge window, `$DREGG` `0%` surcharge) | `67` | `45,486` | `2HdgAKZLJPZfAP3JQpAPLDwrdpPobE4yV8hWYMtUXfErnUN9MkKWA2xoLs1GFrjJ6RiQuJ7vAuzZBoq6KHqUruQb` |

### Verified Post-Run State & Cleanup
- **User AEAD Decryption (`DFRS`):** `response DECRYPTED | job_id=0 gpu_worker=H7WqqRdU3zehfrqfZE38oamcxmHRmJeGbxTYhXHgtBEx text=[mock-echo:dregg-mock-echo model=1 job=0] echo: "Localnet multi-program validator smoke prompt."`
- **Exact `$DREGG` Settlement Split (`1.000000 $DREGG` escrow):**
  - `worker_ata`: **`0.85`** (`85%`, `0%` Builder Treasury surcharge in `$DREGG`)
  - `treasury_ata`: **`0`**
  - 3 custodians: `0.15` total (`0.05` each), `epochs_clean` incremented from `0` to `1` on all 3 `OperatorBond` PDAs.
- **Live JSON-RPC `getProgramAccounts`:** Confirmed **`7`** program-owned PDAs on localhost (`ProtocolConfig`, `OperatorRegistry`, `ModelRecord`, `3 × OperatorBond`, `PromptJob` in `Settled` status).
- **Clean PID Shutdown:** All 4 `dreggference-node` daemons (3 custodians + 1 worker) and `solana-test-validator` (`PID 49817`) terminated strictly via their PID files on `EXIT`, leaving zero stray processes and zero stale PID files.
