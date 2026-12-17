# The Lower Reach, issue five

16 December 2026 · [Application contract](../../community_press/CONTRACT.md) ·
[Prediction exercise](../../community_press/PREDICTIONS.md) ·
[Design alternatives](node-design/README.md)

The founding editor left before receiving the fourth archive purchase
receipt. A printer collected an outstanding job, became editor, and paid
for the fifth issue with those earnings. A new reader reproduced the fifth
score without the ordering database or the editor keys. The [offline
reader](../../community_press/reader.html) plays the music and saves an
edited rhythm. The [supervisor](../../community_press/__main__.py) runs
the three roles and exports a self-contained issue.

## Reproduce on a private build host

Use a fresh output directory. Tested on persvati with Python 3.14.4,
cryptography 46.0.5, Node 24 and Google Chrome. The browser check uses
Linux, /dev/shm and an anonymous pipe. The basic rehearsal only needs
Python with cryptography and this checkout.

```sh
SWARM_MEM_MAX=2G swarm-build taskset -c 4,5 /usr/bin/time -v \
  scripts/check-community-press output/press-five
# For just one edition, optionally with your own exported taps
SWARM_MEM_MAX=2G swarm-build taskset -c 4,5 python3 -B -m community_press \
  output/my-edition --taps output/press-five/edited.json
```

Open `issue.html` from disk. Press **Play phrase**, change a beat and
save the taps. The exported array is a composition. It carries no spending
authority. The browser checks the score and edition digest. It relies on
an independently authenticated digest for provenance.

## What crossed the process boundary

The [rehearsal](../../community_press/rehearsal.py) starts with 100 local
test units, all held by the founder. The founder deposits 56 into a council
treasury. Four commissions cost four, seven archive slots cost seven, one
spare earns one, and the outstanding print order costs 32. The founder's
key is generated only in the first process. Other roles have disposable
local keys under the same operating system account.

1. After signing the archive order and staging both encrypted blocks,
   the founding process exits with code 74 inside the publication call
   immediately after SQLite commit. It cannot tell the caller who won.
2. The second process reopens the same store. It recovers the exact receipt,
   sends the staged bytes and rotates the editor with two council signatures.
   All three councillors are then replaced with outgoing majority and
   unanimous incoming consent. The old council cannot pay an invoice.
   The new council pays one and retains 55. The earlier order can still
   be recovered after both changes.
3. A revocable delegation expires. The fixed quote, spare's claim and
   jointly released library transcript survive. Repeated delivery opens
   one encrypted inbox item. The new editor starts with zero, collects
   32 under the old two-copy rule, pays 16 under the new pair rule, three
   to a writer via a deputy, one to a musician and two for storage. Ten
   remain. All 100 units reconcile and 35 drops have reached the ponds.
4. A separate reader receives genesis and signed actions, the expected
   head through a separate supervisor argument, the first opening, one
   surviving repair replica, the two final paid blocks and a reader key.
   It recomputes every receipt and the final state from pinned application
   sources. The repair block in the encrypted maintenance slot produces
   exactly the same renewed opening as the remaining public replica.
   Losing one paid block can still prevent private edition retrieval.
5. Chrome checks the self-contained page, rejects altered notes and body,
   plays the phrase, exports a changed rhythm and restores the original.
   A fresh press consumes the export. This last step creates a second
   history, with the changed taps present in both score and WAV.

## Observations on persvati

| Measurement | Original | Edited |
|---|---:|---:|
| Decisions replayed | 45 | 45 |
| Founder through interruption | 1.057 s | 1.043 s |
| Recovery and publication | 0.777 s | 0.712 s |
| Reader through WAV export | 0.322 s | 0.291 s |
| Private audit packet | 30,944 B | 30,961 B |
| Encrypted blocks across five issues | 9,437,481 B | 9,437,481 B |
| First-to-fifth repair file | 243 B | 243 B |
| Taps | 16 | 17 |

The full check took 9.61 s including 39 passing tests, both rehearsals
and Chrome. GNU time reported maximum RSS 207,684 KiB. This is a single
run under two pinned CPUs, not an aggregate memory measurement across
every concurrent browser process. Byte counts are serialized objects,
excluding transport. The first edition digest was
`946b4ff2dcd9d033f7e039f9e7be91873e0043bb9c3a8499a56b6104fd8b9209`.
Fresh keys produce new digests.

## Separate D12 experiment

[Capital driver](../../community_press/capital.rs) ·
[SDK source projection](../../scripts/check-pool5-claim-only)

```sh
RUSTUP_TOOLCHAIN=1.99.1 DSIG_THREADS=2 SWARM_MEM_MAX=2G \
  DREGG_CLAIM_DEPS="$HOME/mdpool/dww-compute/target/debug/deps" \
  swarm-build taskset -c 4,5 community_press/check-capital
```

Use the toolchain matching the warm alloc-enabled wire and ML-DSA libraries.
The driver constructs D12 spend and PayWord witnesses, exercises signed
retained claims and reopens the ordered local market at each transition.
All three runs retained reserve 250 across ten snapshots.

| Supplier receives | Free after reserving 10 | Replacement | First worker | Final leaves | Checkpoint |
|---:|---:|---|---:|---:|---:|
| 15 | 5 | Wait for refund | 2 | 24 | 37,978 B |
| 16 | 6 | Immediate | 2 | 24 | 37,978 B |
| 16 | 6 | Immediate, timeout wins | 0 | 23 | 35,796 B |

This is post-verification SDK arithmetic with test keys and synthetic
envelopes. It starts at fixture deposits. No auction, ZK proof verification,
real inference or wallet decryption ran in this driver. The press uses its
own conserved balances. A buyer cannot spend an issue receipt in Pool5.

## Decisions and remaining tests

* Keep one trusted ordering host for this pilot. Editor and council
  succession run on that same store. Full replicas can fork. The supervisor
  supplies the trusted head locally. Test independent head selection and
  fencing the old writer before depending on cross-host succession.
* Reviews prompted source pinning, indexed historical reads, one snapshot
  for replay, a single numeric issue type, replacement of the council
  and negative tests for altered histories. Changing installed sources
  now stops replay. Retain old code and specify migrations. Reordered
  signatures already reproduce the same canonical envelope. A different
  signer set remains a different authorization.
* Applications are trusted Python modules. State and effects commit
  together. External delivery needs a separate consumer. The example
  supervisor knows the recovery sequence. Production node daemons do
  not load these modules or autonomously scan their outboxes yet.
* Private cuts here are short fixture transcripts. The custodian sees
  plaintext and the library can retain a released copy. Archive placement
  uses private input bits chosen by the pilot. Uniform request sizes do
  not establish private voting, network anonymity or availability.
  The standby check is a small M31 strip with trusted observer labels.
* A successful preview leaves the balance spendable elsewhere. The pilot
  funds the print completion deliberately. A binding service promise needs
  a reservation. A first live join should pay one archive operator from an
  actual retained D12 output and recover that payment independently after
  the editor exits. Do not release a second payment from a missing ACK.
