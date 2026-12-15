# Can Bob finish a UMEM chain after Alice leaves?

Yes, if Bob can see the intermediate memory and take over its opening.
In the [split-turn test](../../dsig-v2/crates/dsig-slab/src/twist/cutclaim.rs)
a fresh process received **259,728 B** from Alice and produced a
**637,624 B** public receipt. The **288 B** private part sufficed to
rebuild the intermediate commitment. The rest of the handoff lets Bob
check Alice's work and carry it into the receipt.

This runs the [proposed UMEM experiment](pikku-handoff.md#a-concrete-umem-control)
for [Question H](../foundations/questions-for-gemini.md#6-when-can-we-defer-a-decision-across-independent-provers).
It proves memory consistency. Application rules, exclusive ownership and
an authenticated source of expected roots remain external.

## Who holds the opening?

1. Alice commits the initial image and the cut. Only the cut uses a fresh,
   separate 32-byte seed. She proves turn zero, opens the initial image
   and drops the unopened cut state. Her function returns only bytes and
   the two expected roots. The test harness starts Bob in a new process.
2. Bob checks both roots against those pins. He replays
   [the commitment](../../dsig-v2/crates/dsig-twist/src/umem.rs#L313-L349)
   from the seed and 32 little-endian words and compares the resulting
   digest with the cut pin. Flipping one bit of either the seed or word
   13 fails that check. He verifies Alice's turn and initial opening,
   then evaluates her final claim on the restored words **and blinds**.
   This leaves the cut unopened.
3. Bob now picks a fresh nonzero XOR delta, reads all 32 cells and updates
   them. His turn starts at the restored root. He opens the cut once for
   Alice's final and his initial claim together, then opens the last image.
   The test encodes both turns and all three openings, decodes that public
   receipt and runs [the existing chain verifier](../../dsig-v2/crates/dsig-slab/src/twist.rs#L694-L728).

The pipe carries an additional 112 B of test setup for the two trusted
pins, each a 48 B digest with an 8 B tag. The test simulates prior
authentication. Sending pins alongside a packet over an untrusted link
would let the sender replace both. Recovery also assumes identical
parameters, implementation and random stream consumption.

## One run

The fixture uses 32 cells, 1,024 cycles per turn and Everyday80 with
Uniform PCS. Both messages use test-only framing around the existing
component codecs. The receipt derives the root list from the turns.

| Serialized component | Alice to Bob, B | Public receipt, B |
| --- | ---: | ---: |
| Cut seed and image | 288 | 0 |
| Alice's turn | 134,240 | 134,240 |
| Bob's turn | 0 | 134,416 |
| Initial opening | 125,192 | 125,192 |
| Joint cut opening | 0 | 123,256 |
| Last opening | 0 | 120,488 |
| Lengths | 8 | 32 |
| **Total** | **259,728** | **637,624** |

Each turn includes 112 B of roots, two 520 B claims, a 9,376 B hiding
Twist proof and a slab opening (123,712 B for Alice, 123,888 B for Bob).
Opening sizes vary with fresh randomness. The chain retains both turn
proofs in full.

On an Apple M2 Max with the optimized test profile, Alice took 111.1 ms
through her initial opening. Bob spent 33.1 ms decoding and checking
the handoff, including 23.3 ms rebuilding the cut. He took 43.2 ms
through his turn proof and 65.8 ms for the two remaining openings.
Verifying the decoded receipt took 23.2 ms. These are single-run wall
times excluding process startup, transport, negative controls, encoding
and final receipt decoding.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-slab --lib \
  twist::cutclaim::split_umem_handoff -- --exact --nocapture
```

## Failure and privacy

Alice can withhold the handoff. Once it checks out, Bob needs no further
message from her, but can lose the seed or decline to finish. Joint
blinding rank and general position are checked at opening time. Either
failure propagates and stops settlement with the pinned roots intact.
The test makes no guarantee that every later transaction can settle.

The seed lets its holder regenerate the entire opening state, including
pads. The test opens the cut once. A copyable seed bypasses the Rust
state's single-use ownership, so the protocol still needs a way to
prevent repeated openings across restarts or forks. Never reuse that
stream for Alice's other proofs. If Bob must learn nothing about the
intermediate image, this handoff does not satisfy that requirement.
