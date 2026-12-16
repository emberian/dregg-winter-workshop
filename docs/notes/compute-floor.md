# How much delay can the native buyer avoid before the first paid query?

**Use a 16-request registration window for cached native buyers.** This removes 90 of the 96
registration round trips per lease while keeping responses in order.
At 20 ms propagation RTT the modeled saving is 1.80 s per lease. A full
96-request window buys another 100 ms. The gain at 0.5 ms RTT is only
45 ms per lease. Choose based on the path between buyer and worker.

## Reproduce the estimate

```sh
scripts/compute-floor --test
scripts/compute-floor --tokens 5 --rtt-ms 20 --up-mbps 100 --down-mbps 100 --window 16
```

The script reads the [operator's C++ byte counts](confidential-operator.md#checks),
fits fixed and marginal costs to the one- and two-token leases, and
checks all three predictions against the four-token trace. The recorded
five-token private run took 76.4 s with encrypted Vulkan execution and
fixture funding. Its propagation RTT and bandwidth were not measured.
These are sensitivity calculations for the native buyer at f6591264d,
without any measured speedup or claim about that run's bottleneck.

| Five paid tokens, two leases | Serial exchanges | Transport floor at 20 ms RTT and 100 Mbps each way |
|---|---:|---:|
| Serial at f6591264d | 701 | 16.721 s |
| Window 16 | 521 | 13.121 s |
| Window 96 | 511 | 12.921 s |

* Each lease waits for grant acceptance, buyer HELLO and 96 registrations.
  The supervisor's other HELLO stays on the worker. Of 14,278 fixed
  inbound payload bytes, those two HELLOs use 4 and 8 bytes. Registration
  takes 15,802 bytes including DPW headers and returns 5,376 bytes.
* Every paid token still needs a fresh key upload, 96 dependent calls
  in today's serial implementation and four blocking cumulative voucher
  acknowledgments. With DPW headers and those vouchers the marginal cost
  is 2,293,789 bytes up and 4,457,632 down. Even perfect registration
  leaves 101 propagation RTTs per paid token. At 100 Mbps symmetric,
  serialization adds 540 ms per token.
* The estimate uses unloaded propagation RTT plus token bytes at link
  capacity. It omits lease setup bytes, connection establishment, framing
  above DPW, wallet work, compute, durable replay and settlement. Do not
  add it to an end-to-end measurement that already includes transport.
  A loaded application round trip includes processing and can double count.

## Measured 16 December on hbox

[Reproduce the paid experiment](compute-tender.md#reproduce-the-four-conditions).
Each run killed the original worker at 53, funded a fresh 48-projection
suffix and verified the exact token, award and exits. The Linux loopback
[relay](../../scripts/compute-registration-delay) delayed only ordinary
registration frames, scheduling delivery in each direction independently.
All 144 buyer memos hit. Both workers loaded and prepared weights afresh.
These are single observations. Compare within each pair, since a different
fixture won at each delay. The zero-delay relay still adds local overhead.

| Added RTT | Window | Original 96 | Suffix 48 | Entire exercise | Max RSS KiB |
|---|---:|---:|---:|---:|---:|
| 20 ms | 1 | 4.236 s | 2.112 s | 25.79 s | 2,331,052 |
| 20 ms | 16 | 2.047 s | 1.130 s | 22.78 s | 2,331,000 |
| 0 ms | 1 | 1.995 s | 1.127 s | 22.90 s | 2,330,952 |
| 0 ms | 16 | 1.914 s | 1.051 s | 22.54 s | 2,330,840 |

The phase runs from first request at the relay to last reply delivery.
GNU time RSS is the largest process high-water mark, excluding aggregate
concurrency and GPU memory. The 20 ms pair saved 3.17 s in registration
and 3.01 s overall. The estimate above counts propagation alone. Overlap
with local work, scheduling overhead and run variation also affect the
measurement. The zero-delay gap was small. Prioritize reusing verified
worker setup next. The fresh 96-matrix worker alone reported 1.90 s
of setup in the zero-delay window-16 run.

## Checks

Both [native service](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
and private_step call the same [registration API](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu/registration.rs).
The funded timing runs used private_step. Eight confidential_buyer tests
passed separately. This experiment never touched the live service.

The [loopback test](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu/registration_test.rs)
compares serial and windowed request bytes, withholding replies until
the window is full. A corrupt memo at position eight forces a drain
and a full registration. Wrong scale hashes at 1, 16 or 96 and a truncated
last reply leave no published groups, staged keys or released ticks.
Registration replies carry ordered scale hashes without request IDs.
Any failed batch ends the session. Never retry an already consumed
admission automatically. Subsequent signed encrypted calls and voucher
barriers remain sequential.
