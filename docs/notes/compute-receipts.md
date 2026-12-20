# What is worth optimizing on a paid continuation?

15 December 2026 · hbox · two CPU slots · Everyday80

The two warm [hybrid R1 leases](compute-hbox.md) took 9.02 and 9.23 s.
The decode used 3.30 and 3.33 s of those totals. Its timers overlap.
In the 9.02 s lease the auction and funding took 419 and 1164 ms,
GGUF validation and loading 588 ms, CPU reference 954 ms, preparation
177 ms, local prefill 737 ms, cold proof 1219 ms and collection 10 ms.
The 148 ms CPU projection audit is already inside decode.
The corresponding log is `~/lanes/dww-compute/hybrid/resident.log`.
These are test reserves on the local D12 host.

Use this separate CPU control to price the repeated receipt operations.
It generates a fresh encrypted upload and uses signed fixture records.
No model worker or monetary transaction runs. Set TMPDIR to a private
disk-backed directory when measuring durability. The default temporary
filesystem on hbox is RAM-backed.

```sh
export SWARM_MEM_MAX=8G TMPDIR="$PWD"
swarm-build cargo build --locked -j2 -p dreggference-sdk --example private_purchase
swarm-build cargo build --locked -j2 -p dreggference-node --example packed_receipt_cost
examples="${CARGO_TARGET_DIR:-target}/debug/examples"
swarm-build taskset -c 10,11 "$examples/packed_receipt_cost" "$examples/private_purchase"
```

The original path rebuilt the same Dispute58 Merkle tree for each of
96 QAUTH signatures after already computing it to check staging.
[74a869720](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs)
stores only the first upload's root on that immutable session. A new
session starts empty. Every query still gets a fresh sequence, root
over the query residues and signature. The worker attestation and the
pre-decrypt rejection path are unchanged. The scoped unit test
`packed_ksk_root_follows_the_first_uploaded_key_and_session` checks row
selection and new-session isolation on hbox.

The mailbox probe issues four cumulative frames. Each launches three
fresh receivers, with two lost acknowledgements. Re-opening identical
bytes costs another directory sync because the preceding process might
have stopped between rename and directory sync. Without the extra
barrier the eight retries took about 3 ms, but an acknowledgement
could precede durable publication. The release amount is unchanged.

Measured hbox, rustc 1.99.1, opt-level 1 benchmark and dark-pouw,
matching warm node signature library, patched SDK mailbox source.
Three trials on disk, per trial:

| Operation | Duration |
|---|---:|
| 96 fresh full-tree hashes of one staged upload | 36.81–38.05 ms |
| 96 reads of its session root after staging | 0.99–1.11 µs |
| 96 client QAUTH signatures | 4.36–4.48 ms |
| 96 legacy worker receipt verifications | 8.51–8.74 ms |
| 96 compact stream decodes and joint verifications | 19.93–20.32 ms |
| Client verification alone, already included in previous row | 7.43–7.64 ms |
| Four first mailbox deliveries | 24.74–27.12 ms |
| Eight duplicate deliveries including fresh process and directory sync | 14.60–15.13 ms |

A separate system-call check over the three trials counted 12 renames
and 48 fsyncs (two per initial delivery, one per retry). No model, ledger,
or GPU participated in these controls. They bound plausible savings,
not the measured reduction in end-to-end latency. The large opportunity
is avoiding redundant proof work and model setup; removing every client
signature check would barely move this particular wall time.
