# How much delay can the native buyer avoid before the first paid query?

**Try a 16-request registration window.** This removes 90 of the 96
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
| Current | 701 | 16.721 s |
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

## Proposed native change and acceptance test

[Service construction](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
uses [cached registration](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu/registration.rs)
for every matrix. Even on a hit,
[`exchange_group`](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs)
writes one request and immediately waits for its scale hash. Split
request preparation from reply checking. Prepare up to 16 validated
memo hits, send ordinary frames in manifest order, then drain exactly
that many replies. Flush pending hits before a cache miss. Publish the
groups only after every check passes. Drop the connection on any failure.
The worker already consumes consecutive frames and checks group IDs.
No new wire format or saved response is necessary.

Test with a peer that withholds its first reply until request 16.
Compare the exact request sequence with window one. Inject an incorrect
scale hash at positions 1, 16 and 96, insert a miss mid-window, then
truncate the last reply. Each fault must prevent staging and vouchers.
Preserve fresh KSK roots, all 96 signed checks, replay and prefix saving
before voucher four. Repeat with a real worker and controlled delay on
the private relay, logging registration wall time and comparing exact
continuation and earned ticks. The first accepted registration consumes
admission. Never automatically repeat a failed lease.

Keep projection calls outside this change. The
[paid worker](../../dark-pouw/dark-pouw-worker.cpp) accepts exactly one
inline-authorized query per barrier and requires current credit before
staging. The generic packed multi-query API cannot bypass that limit.
