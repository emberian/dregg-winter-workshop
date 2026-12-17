# Plan and check public observations

[Proof queue](proof-queue.md) · [Why these equations](judgment-plans.md) · [Receiver API](../../panzk/crates/panzk-zkvm/src/word_ivc/arena/requests.rs)

Use this when a reader has an immutable image and wants proof that a
specified collection of local checks succeeds. The reader already knows
the expected records. This does not fetch unknown results, prove a whole
article, or authorize a payment. Requests and access schedules are public.

## A ten-entry run

With a warm Rust build and the [OpenTheory checkout](math-hol.md), from
the workshop root run

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
cargo build --locked -j2 --profile test -p panzk-zkvm --example hol_library
out=$(mktemp -d)
tool=target/debug/examples/hol_library
article="$HOME/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art"
(cd "$(mktemp -d)" && "$tool" --pack-env 0 9,0,1,2,3,4,5,6,7,8,9,0 "$out/ten" "$article")
(cd "$(mktemp -d)" && "$tool" --check-env 0 1,9,8,7,6,5,4,3,2,1,0,1 "$out/ten" "$article")
```

Issuer and receiver run in separate fresh directories; the receiver
uses its own article, export and index list, in a different order with
repeats. The receiver API's framing and coverage rules (exact group
coverage, truncation, trailing bytes, reordered groups, a damaged proof
byte, a detached group) are cargo tests in
[requests.rs](../../panzk/crates/panzk-zkvm/src/word_ivc/arena/requests.rs):
`partition_requires_exact_coverage` and the ignored
`mixed_arity_and_policy`.

To choose the requests directly, use zero-based indices. The example
below checks a different order and repeated request against the same
packet. `--plan-env` stops after key registration.

```sh
"$tool" --plan-env 0 all "$article"
"$tool" --pack-env 0 7,3,1,1 "$out/three" "$article"
"$tool" --check-env 0 1,3,7,3 "$out/three" "$article"
```

## What a group means

The resolver maps each distinct ID once into one receiver-owned namespace.
Each ID must name the same fact at every use. For historical reads, fix
the domain, version and independently held anchor before resolving.
Separate requests if their contexts differ. Identical bytes do not imply
identical rights.

The producer sorts and deduplicates the requested indices, proposes
the initial reads and interleaves the equations. A read from an allocated
suffix takes the full decoder. A producer can also select a plan per
observation with `prove_with`. The planner tries the largest prefix that
fits raw geometry, then tries successively shorter prefixes on a verifier
bank refusal. It retains the compiled local systems during those retries.
A dry run and a later independent issuance each compile their own keys.
This is a greedy strategy, with no guarantee of the fewest receipts.
A very wide member can dominate a heterogeneous group.

A single group retains the original packet encoding. Multiple groups
start with `AOB1`, followed for each group by two little-endian u32 values
for the number of goals and byte length, then the group packet. The
receiver requires exact coverage of its own sorted distinct IDs. It
compiles and verifies each group without running the producer search.
It returns the checked records in request order only after all succeed.
The partition is a transport choice. A detached group is independently
verifiable under the exact goals it covers. A missing group cannot
silently weaken a larger request.

## Measurements on 15 December 2026

One local run used two threads, warm dependencies and a public input of
31,489 two-word cells. Every CLI process rebuilt the relevant slice.
The first full run registered 17 groups after 33 attempts in 0.68 s.
Trying nine observations at once exhausted a verifier bank despite
fitting raw dimensions. The eight-entry transpose registered at 1,768
rows and 1,256 logical words.

| Distinct records | Ordered requests in cold replay | Receipts | Complete packet |
|---:|---:|---|---:|
| 10 | 12 | 8 + 2 | 1,054,926 B |
| 136 | 138 | 17 × 8 | 8,965,468 B |

The 136-entry run took 139.94 s to issue and 1.10 s for the separate
positive receiver invocation. Producer peak RSS was 18,368,167,936 bytes.
These are observations from one run. No issuer state or stored key cache
is required to replay a packet. The public article and reader's own
choice of statement are required.

| Wire component | Eight separate | Eight together | All 136 together |
|---|---:|---:|---:|
| Polynomial openings | 3,210,560 | 404,008 | 6,825,640 |
| Keccak | 405,888 | 50,736 | 862,512 |
| Unified | 282,624 | 35,328 | 600,576 |
| Canopies | 196,608 | 24,576 | 417,792 |
| Lookup | 84,160 | 10,520 | 178,840 |
| Word batch | 27,392 | 3,664 | 62,288 |
| Public routes | 840 | 840 | 14,280 |
| Statement and tags | 1,600 | 200 | 3,400 |
| Group framing | 0 | 0 | 140 |
| **Total bytes** | **4,209,672** | **529,872** | **8,965,468** |

Both replays rejected truncation, trailing bytes, a missing request,
a damaged last proof, a substituted same-arity request, and omitted,
reordered or repeated groups. The first 529,872-byte group also verified
separately. These were standalone SSP1 receipts. Each group is now a cycle registered
at its head's input (a leaf and one Step) and decided at count one; the
larger cycle program bound puts more observations in a group, but a packet
of 17 groups still requires 17 decisions.

## Independent review

GLM suggested measuring the wire before prioritizing further layout
changes. Openings account for about 76% of the full packet. The direct
[Lean Slab threshold](lean-judgments.md) concerns another proof path
and cannot predict these receipt sizes. Kimi highlighted repeated
compilation and the difference between checking known values and
discovering unknown ones. The mixed test now verifies a full decoder
and a projected observation in one ordered request, checks each ID is
resolved once, and refuses swapped proofs and a truncated final group.
The test selects the full decoder explicitly. Exercising automatic
fallback on a real allocating guest remains open.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib word_ivc::arena::projection::requests -- --include-ignored --test-threads=1
```
