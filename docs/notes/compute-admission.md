# Can a worker start at matrix 48 with zero earned ticks?

16 December 2026 · persvati · pinned Ternary Bonsai PTQ1 2B · CPU

**Yes.** In a replacement lease, credit counts only that lease's verified
groups. Matrix positions and query authorization numbers refer to the
entire token. Mixing those coordinates could either withhold valid work
or require claiming payment for work someone else did.

For a fresh one-token suffix, a trusted supervisor must check the signed
grant, live leaf and predecessor status before launching the
[worker](../../dark-pouw/dark-pouw-worker.cpp). Pass the following options
along with `--pool5-window CREDIT` in stream mode. The file holds the new
32-byte channel leaf and one cumulative credit byte starting at zero.

| Last paid matrix count | Options | First zero-based matrix | First QAUTH | Last local voucher |
|---:|---|---:|---:|---:|
| 24 | `--pool5-base 24 --pool5-ticks 3` | 24 | 25 | 3 |
| 48 | `--pool5-base 48 --pool5-ticks 2` | 48 | 49 | 2 |
| 72 | `--pool5-base 72 --pool5-ticks 1` | 72 | 73 | 1 |

Both options are required together for suffixes. One-shot loopback and
inherited private sockets accept them. A new connection starts at GID 1
and session 1. The supervised private socket still refuses a nonzero
initial credit. Legacy single-token loopback can resume its own leaf
without `--pool5-base`. The original multi-token contract is unchanged.
A prefix is neither credit on this channel nor proof that an earlier
channel paid. CLI settings alone provide no authentication.

## How the tests distinguish wrong designs

[compute-admission](../../scripts/compute-admission) builds the actual C++
window and three deliberately changed copies in an isolated temporary
directory. Its reference trace starts at local group zero and enumerates
the remaining matrices. It checks missing, premature, wrong-channel and
replayed authorizations at the boundaries. The harness calls the success
callback only when modeling an accepted answer.

| Intentional change | Expected first disagreement |
|---|---|
| Require absolute credit | The zero-credit stage fails on every fresh suffix. |
| Restart QAUTH at one | The first wrongly numbered request is admitted. |
| Compare absolute position to the remaining budget | The 24-base worker stops after 48 of 72 answers. The other two cannot stage. |

All three changes produced their predicted failures. The original window
accepted 144 legal positions across the three suffixes. This portion
isolates admission arithmetic. It does not sign or compute any answer.

## Check the built binary as well

Use an absolute `DPW_LIVE_WORKER_BIN`, `PRIVATE_BUYER` and
`DREGG_BONSAI_2B_GGUF`. A warm private sketch is optional for capture.
Use a new directory for the [public registration frames](../../scripts/compute-resident-frames).

```sh
export SWARM_MEM_MAX=4G OMP_NUM_THREADS=2 RAYON_NUM_THREADS=2
swarm-build scripts/compute-fair
swarm-build scripts/compute-resident-frames frames
swarm-build scripts/compute-admission "$DPW_LIVE_WORKER_BIN" \
  "$DREGG_BONSAI_2B_GGUF" --registrations frames --journal
```

The test pins the GGUF and captured public frame digest, then rewrites
only the connection-local GID. On persvati, seven real private socket
starts and six loopback starts passed, including the three same-channel
loopback resumes. The worker refused 17 invalid launches before service.
The three private suffixes accepted 72, 48 and 24 actual registrations.
A malformed stage header after registration reached the KSK parser in
each case, demonstrating successful passage through the credit gate.
The combined build with the isolation lane's journal also refused
three same-leaf restarts after the first successful registrations.
No valid KSK or encrypted answers were requested. The [paid buyer test](compute-automatic.md)
covers a different boundary, including real query checks and settlement.

The private socket needs independent supervisor admission and durable
one-use state. Replacing, forking or rolling back the journal can admit
the same leaf again. The trial establishes behavior under one trusted
local ordering authority.
