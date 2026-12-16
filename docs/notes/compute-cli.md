# Which purchase does the native CLI make?

The [native recipes](../../dreggference/README.md) use loopback addresses. Keep the worker signing public key (114 hex characters) and ML-DSA-44 public key hash (64 hex characters) separately authenticated. A standby needs its own pair.

| Entry point | Payment boundary | Model and cache |
| --- | --- | --- |
| `bonsai-infer --packed-gpu 8 --tab-session …` | Existing DRGTAB01. Credit can be claimed at attach, before the first result. Successful packed queries can cost ticks even on an incomplete token. | Caller-supplied GGUF. Explicit local head matches the 96-group prebuild for the pinned 2B. |
| [private_purchase](compute-log.md) | Auction-funded local Pool5, one voucher per 24 checked projections. A dishonest buyer can withhold the last voucher. | Pinned file, local prefill, encrypted 96-projection decode. R1 cache, separate from R8. |
| [paid-inference](paid-inference-cli.md) | Confirmed Pool5 reservation and whole-pass verification before payment. | Pinned file. Proving worker sees the prompt. |

`--verifiable-token` uses portable arithmetic. It does not convert DRGTAB01 into a token-priced contract. The native direct ML-DSA pin does not prove who owns the escrow. For an operator lookup, configure the correct local program and replace the direct pin with `--worker-operator`.

The paid packed command now checks confirmed `getSlot` before preparing the cache and again before credit attachment. Missing results, a slot below the requested minimum, regression between reads, and expiry all stop admission. The configured RPC supplies time. It does not prove an unspent balance or re-admit every subsequent tick.

Keep direct `export-sketch` output separate from packed `build-dsketch`. The remote default adds the 97th projection (vocabulary head), absent from the prebuild. An explicit `--dsketch` fails on mismatch. `--dsketch-cache` may rebuild and replace a mismatched file. Keep the model, security profile, CRS epoch, packing width and sketch key consistent.

## Repeat the admission checks

```sh
export DREGG_BONSAI_2B_GGUF="$HOME/models/Ternary-Bonsai-2-2B-PTQ1_0.gguf"
swarm-build cargo test --locked -j2 -p dreggference-node --test bonsai_recipes -- --include-ignored --test-threads 1
```

The [tests](../../dreggference/crates/dreggference-node/tests/bonsai_recipes.rs) parse the documented commands through the native dispatcher. They use a temporary tab fixture and local slot replies. The model test checks the ordered projection plan and refuses a truncated cache without releasing credit. It neither builds a full R8 cache nor pays a live operator.

Persvati, 15 December 2026. The isolated native library and SDK build passed with the updated dispatcher. Both tests linked against that library passed in 2.95 s. The loopback controls returned null, 9, 1000 and 10 for minimum 10 and expiry 1000. Only 10 reached the intended malformed-cache rejection. The second slot read immediately before worker credit uses the same guard and was not reached in this test.
