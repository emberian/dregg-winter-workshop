# Reusing approved Solana code in a bank opening

The Run10 [capture](../../agave/code-opening.json.gz) contains a credit
to a fill marker and a later bank with credits to two expiry markers.
Both banks include the executable Program and its ProgramData account.
Each ProgramData image contains the same 45 bytes of loader metadata
and 2,382,344 bytes of ELF. The lamport balances differ. The test
receiver holds its own approved ELF and [policy snapshot](pins.json).
The snapshot is transcribed from the workshop run to reproduce it.
In use, the receiver must select the validator anchor, deployment and
funded requests independently of the packet.

Keep the metadata, complete-data digest, keys, balances, owners and
executable flags. Replace only the shared ELF suffix with a reference
to locally held bytes. Reconstruct both sides before checking every
signed change. Compare the approved code hash and the restored blob
digest, then require the native certificate, footer, complete bank
difference, actual deployment images, outcome and exact EVM input.
No digest substitutes for account data in the lattice hash.

## Transport baseline on hbox

With the original Run10 verification schedule and identical policy
and results excluded from both packets, the full gzip was 1,038,757
bytes and the code-elided gzip was 19,153 bytes. Across seven alternating
trials the median for all three records was 67.1 and 58.9 ms respectively.
This includes decompression, byte reconstruction and verification with
the debug certificate binary. It excludes disk reads of the packet,
policy and ELF. The dominant saving is network traffic for repeat
receivers. A first receiver must provision the ELF. The native hash work
on all 1,024 coordinates remains. No PanZK proving cost is reduced by
this transport measurement.

The test compares every record and singleton root with the original
Anvil results. Wrong local code, missing code, injected anchor,
altered metadata, missing ProgramData side, missing row, missing blob
and changed balance fail. Recomputing all blob references after
changing metadata passes blob integrity but fails the certified bank.

## Replay

From consensus/agave with the [Run10 prerequisites](../../../docs/notes/frozen-bank.md),
the local ELF SHA-256 must be
`e0f8bb2d89821817af666383010c83ead568d98c122da30b55f142760d374f5d`.
The hbox private run used swarm-build restricted to two CPUs.

```sh
D=../research/deployment
env/bin/python -B "$D/compact.py" test approved.so
env/bin/python -B "$D/compact.py" pack code-opening.json.gz /tmp/run10.packet
env/bin/python -B "$D/compact.py" receive /tmp/run10.packet "$D/pins.json" approved.so
```

The last command also ran from a separate working directory with
the binary under target/debug and no archive in that directory. Missing
or changed code requires a fresh deployment check. This experiment
inherits the genesis-only loader policy and signed-difference assumption.

## After sharing reads

The current receiver calls `observe_credits` once per bank. The expiry
bank supplies two independently selected requests. Packing omits the
second copy of the bank and sender-suggested order metadata. In the same
seven-trial harness full and compact were 1,037,570 and 17,906 bytes,
with medians of 38.0 and 29.69 ms for all three answers. Timings are
local samples. Approval, disk access and initial provisioning still cost
extra. `observe.py` also checks swapped request order and atomic refusal
of mixed valid and invalid batches.
