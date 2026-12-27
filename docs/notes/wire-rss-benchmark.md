# SolanaSquared node wire, replay and RSS benchmark

Matched `--release` memory, allocation and wire-size measurements for
[`wire_rss_bench.rs`](../../panzk/crates/solana-squared-node/tests/wire_rss_bench.rs),
comparing the pre-`HexBytes` / pre-packed-wire baseline (`32c6dc04e`) against
shared `HexBytes(Arc<[u8]>)` `PublicPart` fields (`3d2e09a02c`), packed V2 WAL
and `SSQPEER2` peer framing with streaming replay transcripts (`4e4f216bf1`),
and zero-allocation streaming `AnchorRoster::roster_or_qax_root` (`b5d5ddc5d5`),
measured on 2026-12-27.

## Harness and fixture

`wire_rss_bench` installs a `#[global_allocator]` wrapper around
`std::alloc::System` to record byte-exact per-phase `peak_delta_bytes`,
`live_delta_bytes`, `total_alloc_bytes` and `allocs`, alongside Linux
`/proc/self/status` `VmRSS` / `VmHWM` and wall latency. Both runs compiled and
executed back-to-back on the same host with `cargo test --release --locked`
(`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`, `overflow-checks = true`).

Reproduce:

```sh
cargo test -p solana-squared-node --release --test wire_rss_bench -- wire_rss_and_allocation_benchmark --exact --nocapture
```

Workload fixture (`22,075,010 B` canonical JSON `PublicPart` at `32c6dc04e`):

- `16 x 512 KiB` `opened_ggm_hex` payloads (`8,388,608 B` raw / `16 MiB` hex)
- `1 x 526,154 B` parseable `FlowPaid` (`FlowClear { k_buy: GRAINS, k_sell: GRAINS }`, 16 note pairs and encrypted amounts, `512 KiB` `Proven::OnL1` run proof) exercising `again::Script::follows` decode, strip and `made/v2` commitment hashing
- `5 x 4 KiB` `flow_shares_hex` shares
- `4 x FlowCurveOrder` items (`256 KiB` `spend_wire_hex` + `256 KiB` `flow_admit_hex` each)
- Populated `deposits`, `keys`, `seats`, `slabs`, `step_keys` and `tables`
- 5-seat `peer_frame::Receiver::is_sent` broadcast of `ProposeBlock`, `CertifySettledBatch` and `PublishDaStrip` (15 peer frames)
- 128-seat `AnchorRoster::roster_or_qax_root` x 1,000 iterations

## Matched `--release` results

| Phase | Metric | Before (`32c6dc04e`) | After (`HexBytes` + V2 wire + streaming roster) | Delta |
|---|---|---:|---:|---:|
| `public_part_initial_parse` | Peak / live heap | `22,077,860 B` (`21.05 MiB`) | `13,140,592 B` (`12.53 MiB`) | `-40.5%` (`-8.52 MiB`) |
| | `VmRSS` | `49,396 KiB` | `40,736 KiB` | `-8.46 MiB` |
| | Wall time | `16.34 ms` | `19.35 ms` | `+3.0 ms` (hex decode on parse) |
| `public_part_5_seat_clone` | Peak heap delta | `110,389,060 B` (`105.28 MiB`) | `21,006,600 B` (`20.03 MiB`) | `-81.0%` (`5.25x` less) |
| | Allocations | `401` | `196` | `-51.1%` |
| | `VmRSS` | `156,940 KiB` (`153.3 MiB`) | `61,216 KiB` (`59.8 MiB`) | `-61.0%` (`-93.5 MiB`) |
| | Wall time | `67.95 ms` | `12.81 ms` | `5.30x` faster |
| `public_part_locked` | Peak heap delta | `30,477,828 B` (`29.07 MiB`) | `13,140,592 B` (`12.53 MiB`) | `-56.9%` (`-16.53 MiB`) |
| | Total allocated | `38,361,868 B` (`36.58 MiB`) | `13,147,728 B` (`12.54 MiB`) | `-65.7%` (`-24.05 MiB`) |
| `again_script_follows_strip` | Peak heap delta | `97,643,280 B` (`93.12 MiB`) | `13,669,676 B` (`13.04 MiB`) | `-86.0%` (`7.14x` less) |
| | Total allocated | `154,334,133 B` (`147.18 MiB`) | `13,678,077 B` (`13.04 MiB`) | `-91.1%` (`11.28x` less) |
| | `VmHWM` | `212,420 KiB` (`207.4 MiB`) | `145,092 KiB` (`141.7 MiB`) | `-31.7%` (`-65.8 MiB`) |
| `wal_ledger_step` | Wire bytes on disk | `22,079,626 B` (`21.06 MiB`) | `11,043,340 B` (`10.53 MiB`) | `-50.0%` (`2.00x` smaller) |
| | `to_bytes` peak / total | `44.15 MB` / `66.23 MB` | `22.08 MB` / `33.12 MB` | `-50.0%` |
| | `to_bytes` / `from_bytes` time | `3.57 ms` / `2.97 ms` | `27.91 ms` / `12.92 ms` | `+24 ms` CPU saves `11.0 MB` I/O |
| `peer_frame_5_seats_3_msgs` | Total wire bytes (5 seats) | `378,588,315 B` (`361.05 MiB`) | `189,335,875 B` (`180.56 MiB`) | `-50.0%` (`2.00x` smaller) |
| | Peak / total heap | `66.23 MB` / `967.47 MB` | `46.26 MB` / `759.87 MB` | `-30.2%` peak / `-207.6 MB` total |
| | Process `VmHWM` | `250,740 KiB` (`244.9 MiB`) | `225,756 KiB` (`220.5 MiB`) | `-24.4 MiB` |
| `anchor_roster_128_x1000` | Total allocated | `9,496,000 B` (`3,000` allocs) | `0 B` (`0` allocs) | `-100%` |

On `public_part_5_seat_clone`, all `HexBytes` fields contribute `0 B` of
payload copy; the remaining `21,006,600 B` (`5 x 4.20 MB`) comes from the four
`MempoolAction::FlowCurveOrder::{spend_wire_hex, flow_admit_hex}` strings
carried inside `PublicPart.items`.

Follow-up changes added `PublicView::capacity_hint()` pre-sizing for binary/hex
fields, cached slab proof salts, zero-copy `Bytes` `/manifest` serving
(`b5d5ddc5d5`), and converted the final two binary `PublicPart` fields
(`flow_clearing_hex` and `flow_board`) to `Option<HexBytes>` and
`Vec<HexBytes>` with legacy JSON deserialization compatibility
(`legacy_payment` / `legacy_words`), covered by Phase 8 of `wire_rss_bench`.

## Commitment parity

All four cryptographic digests matched byte-for-byte between the pre-`HexBytes`
baseline and the converted codecs at `32c6dc04e`:

- `PublicPart::digest`: `dbf590e81eb4f51072097289b68ba90df1688a6ac5a0f74c097e5ac3d0bd536d4205b8f7c1f0a45bb1bd340c514fa7952ab7` at `32c6dc04e` (`cc3be8e0ce06e30b63f83a002de621904a458c56e155c53711ce9ff607f35ee7712b7c8a861759a4d67fd33c793ecb24df4e` after adding the 8-byte `OnL1` run fee to `FlowPaid::runs`)
- `PublicPart::locked`: `9a8e9a87da0bd5035a215768fe6c686c3f9c492d22ab6eed6a1293d6fe497458c0f41ae099f5e4dc12aec5fbaba57dc276ee`
- `again::Script::follows` (`made/v2`): `02d576548dfe1f989fda293854b158b783fa5528823651c95bfdcc44f6ed012836e0d0779203428bec9ef832ce4e6e0ba7d9`
- `AnchorRoster::roster_or_qax_root` (128 seats): `1c2441362e3097b9f0d0857cb134f83d07f0da90278bd6cbfd3f242482228b2f`
