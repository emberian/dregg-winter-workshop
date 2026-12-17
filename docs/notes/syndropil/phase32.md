# A smaller private window on the public 27B model

[Measurements](phase32.json) · [Original client](window.md) · [Prior estimates](window-next.md) · [Machine arithmetic proof](phase32-lean.md) · [Client](../../../hfhss/crates/dark-pouw/src/stream_reinspire/window_client.rs)

A fresh public-weight encrypted run on Persvati matched all 1,280 projection calls on the ordinary 64-layer Ternary Bonsai 2.5 27B workload. The clear comparator and both window runs returned the same transcript digest and the same five IDs. The buyer held 172,177,408 live primary arithmetic bytes after prefill. This cut those arrays by **49.3%**. Generation took longer in the compact configuration. It still needs 256 causally dependent projection calls per pass.

## Same workload, different client

The five-token France prefill and four subsequent inputs cover 35,094,528 projected output coordinates. The buyer handles nonlinearities, recurrence and the final head. Each encrypted batch was compared to independent clear execution. A second session checked the final row at every matrix. Both runs rejected a spent slot and an incorrect final correction, retiring the associated windows. Only the small paired library test used identical benchmark coins and checked that the two client formats sent identical ciphertexts. The model runs used independent fresh sessions and probes.

| Quantity | Earlier full-width window | New compact window |
|---|---:|---:|
| Reusable arithmetic bytes | 145,489,920 | 47,046,656 |
| Bytes per live position | 48,502,784 | 31,282,688 |
| Primary bytes, nine rows | 582,014,976 | 328,590,848 |
| Primary bytes, four remaining | 339,501,056 | 172,177,408 |
| Buyer helper high water, KiB | 759,872 | 506,788 |
| Buyer helper resident after prefill, KiB | 704,052 | 451,768 |
| Full process tree maximum reported by GNU time, KiB | 6,716,504 | 6,715,848 |
| Fresh preparation, s | 523.51 | 475.68 |
| Helper ready, s | 45.87 | 35.77 |
| Ordinary query formation, s | 0.148 | 0.437 |
| Ordinary worker pipe, s | 2.831 | 2.675 |
| Ordinary verification and decryption, s | 0.164 | 1.090 |
| Generation including diagnostic work, s | 13.050 | 13.134 |
| Generation less audit and alternate-key timers, s | 6.461 | 7.222 |
| Independent clear generation, s | 8.380 | 8.268 |

One run per configuration, at separate times on a shared Ryzen AI 9 HX PRO 370. Timing differences include load and cache effects. Both used fresh two-key preparation against previously registered public descriptors with 64 cached down-projection tables. Full initial registration, initial checkpoint validation and scale extraction are separate. The compact process took **52.18 s** after preparation versus 10.89 s for the separate clear process. Subtracting diagnostics does not establish a speedup. The two use different compute paths and local pipes. Setup, WAN transfer, the public model, the local recurrent state and any phone costs still matter. Traffic is unchanged. Across the ordinary calls it remains 155,718,656 bytes up and 280,756,224 down.

## What the buyer regenerates

V1 continues to encode explicit probes. V2 stores a fresh private 32-byte seed per matrix instead of the expanded vectors. The record body digest includes the seed. An independent trusted enrollment remains necessary. The digest is a corruption check. Private records, including retained copies of seeds, must stay private and obey the same retirement policy. Probe regeneration assumes pseudorandom expansion. The earlier ideal [lifetime theorem](probe-lifetime.md) does not analyze its timing.

During preflight the buyer checks the seed expansion, plan and corrections before phase computation. It packs images, input products and tags losslessly at 58 bits. Byte-aligning each three-tag vector costs 64 extra bytes per position over the original estimate. Each response regenerates one lane at a time across the batch, checks all the full-modulus equations and only then uses the stored 32-bit phase. Query formation refuses an out-of-bound input before consuming any slot. The [admission check](../../../hfhss/crates/dark-pouw/src/stream_reinspire/phase32.rs) is specific to Everyday80, a column and input bound, and the existing noise model. It checks a conservative union bound of 2⁻⁸⁹ for at most 2³⁰ cells using ln 2 < 0.694. This concerns honest arithmetic failure, separately from proof soundness.

A review questioned whether adding the modulus to a response would bypass range validation. The shared check_reply_shape rejects noncanonical values before either decoder. The new regression exercises both a shifted representative and the maximum u64. The machine proof covers the deterministic decoder under stated hypotheses. It does not establish the noise model or compiler correctness.

## Reproduce

Use the original [build and run instructions](window.md#reproduce), with a new private directory and `EPOCH_PHASE32=1` on the window run. Leave the variable unset for a full-width client. The preferred fresh-window GPU path enrolls V2 records for both modes. The non-GPU preparation selects V2 when the flag is enabled. Previously enrolled V1 records cannot be compressed by inferring seeds.

```sh
cargo test --offline --locked -p dark-pouw --lib -- stream_reinspire::window_client stream_reinspire::phase32 stream_reinspire::epoch_client stream_reinspire::tests::bsgs
(cd hfhss/lean && LEAN_NUM_THREADS=2 lake build Hfhss.Phase32)
EPOCH_PHASE32=1 scripts/epoch27/run "$bin" "$model" "$new_private_directory" window
python3 -B scripts/epoch27/report.py "$new_private_directory"
```

The [reporter](../../../scripts/epoch27/report.py) now also checks the window arm, including all 256 preparation rows, all five cursors, live bytes, alternate-key comparisons, ordinary projection counts and the clear transcript. Original split preparation logs are concatenated into prepare.log for this check.

Recompute the two reports from the [wide](phase32/wide) and
[compact](phase32/compact) timing records with
`python3 -B scripts/epoch27/report.py docs/notes/syndropil/phase32/compact`
or the analogous command for `wide`. The selected logs omit command
lines, paths and unrelated counters. The parser also rejected modified
controls, a repeated cursor, wrong byte counts and a missing retirement.
