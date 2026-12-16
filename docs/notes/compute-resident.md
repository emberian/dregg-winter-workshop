# One funding leaf, one worker admission

16 December 2026 · persvati · CPU only · pinned Bonsai 2B PTQ1 · local test grants

**Make admission durable before acknowledging the first valid matrix.**
A resident worker retained the set of used leaves until termination. The
same zero-credit leaf could then register again. A health check should
leave a lease usable. A lost success reply must never reopen one.

## Worker contract

Add `--pool5-admissions DIR` alongside `--pool5-window CREDIT` for a
resident worker, a fresh one-shot worker or an inherited private socket.
The operator provisions a private 0700 local directory once, durably,
and keeps it across starts. All workers for the same grant must use the
same directory. Journal mode requires zero initial credit. For a new
[suffix](compute-admission.md), specify the projection base separately.

The [worker](../../dark-pouw/dark-pouw-worker.cpp) checks the current
credit before registration and again after preparing the first weight.
HELLO, incorrect group order and a bad weight digest do not consume
admission. A valid first registration must exclusively create a
[leaf marker](../../dark-pouw/dpw-resident-journal.h) with mkdirat and
sync the parent directory before the worker may enqueue success.
A failed commit closes that connection, dropping its prepared group.
One public leaf occupies one empty directory named dpw1- plus its hex
digest. A preexisting marker, including one from an uncertain sync,
prevents another admission. An interrupted commit can cost availability.

This is opt-in. A trusted supervisor still checks the authoritative
grant, identity, expiry and funding. The leaf marker says nothing about
earned ticks. Omitting the option, rolling back or replacing the directory,
or starting with a second independent directory defeats the guarantee.
Retention grows with admissions. Reclamation requires evidence from
the ordering authority that a leaf can no longer be used. The worker
does not prune this history.

## Reproduce

Set absolute paths PRIVATE_BUYER (private_step), DPW_LIVE_WORKER_BIN and
DREGG_BONSAI_2B_GGUF as in the [compute notes](compute-log.md). Use Linux,
a private scratch directory and optionally a compatible private sketch
for faster capture. Both commands use CPU workers.

```sh
export SWARM_MEM_MAX=4G OMP_NUM_THREADS=2 RAYON_NUM_THREADS=2
swarm-build scripts/compute-resident-frames new-frames
swarm-build /usr/bin/time -v scripts/compute-resident new-frames
```

The [capture](../../scripts/compute-resident-frames) runs a local buyer
and worker and intentionally closes before the first KSK upload. The
only saved frames are the 96 public registration payloads, 14,266 bytes
in manifest order, checked against a fixed SHA-256. The [replay
test](../../scripts/compute-resident) verifies both model and frame hashes.
It uses fresh private directories, a fixture identity, real worker processes
and loopback sockets. Credit files model supervisor decisions.

| Rival explanation | Discriminating observation |
|---|---|
| The credit file alone prevents replay | Without a journal, the same zero-credit leaf registered in two worker lifetimes separated by SIGKILL. |
| Opening a connection spends the grant | HELLO-only, malformed ordering, wrong digest and a leaf change before registration left the marker count at zero. |
| Public cache hits grant old session privileges | The second connection could not stage before registration or start at group two. Both complete registrations returned the same 96 scale hashes. |
| Registration freezes credit | Premature credit and a swapped leaf blocked staging. A deliberately malformed KSK reached the parser only after all registrations with current credit. |
| An ACK is required for consumption | The last connection discarded the first registration reply. After retirement the next worker refused that leaf. |
| A successful registration can be retried after a crash | SIGKILL after success left a marker that blocked both one-shot and resident reentry. |
| Checking existence on accept suffices | Two processes both completed HELLO before either submitted group one. Exactly one received success. Both subsequently refused the leaf. |

On persvati the worker rebuilt against the warm CPU-capable library with
both GPU options off. All controls passed under the 4 GiB cap in 22.50 s,
maximum process RSS 2,217,512 KiB. Worker-reported registration setup
summed to 20,013 ms and 0.128 ms across successive 96-frame registrations.
The first matrix had already seen a bad-digest probe. These are setup
counters, excluding wire latency, journal sync, session masks and inference.
No encrypted query, real KSK, wallet, settlement, power loss or
cross-machine filesystem was exercised in this test.
