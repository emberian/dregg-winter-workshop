# A Lair accepting a single recursive proof of SemVM payments

[16 December update on two-segment Lair admission and the next verifier](folded-successor.md)

[EndpointIvc](../../panzk/crates/panzk-zkvm/src/word_ivc/sem.rs) compiles
the selected SemVM regions and their hash calls into Sheetpan's recursive
step circuit. A fresh verifier of a known claim needs the registered key,
the initial and expected final frontiers, the invocation count and one
proof. An issuer extends the previous frame directly. No child admission
token, child verifier service, old witness archive or separately checked
SemVM leaf enters the decision.

This is the **transparent** construction. The [earlier Qrom148
experiment](endpoint-journal.md) checks child openings inside a SemVM
guest but still needs native leaf checks for publication. That route
cannot advance an inductively registered journal. Its proof bytes,
hash choices and security claims are different.

## What runs in the relation

The [registered transition](../../dsig-v2/crates/dsig-sheetpan/src/transition.rs)
has 4,096 application words per block. The program determines the padded
word width, equation count, number of active lanes and exact state and
hash wiring. The recursive step uses the same key and proof format at
every height. Genesis pins the initial state. A successor constrains the
previous proof, its key, genesis, height and current state in the parent.

The [payment book](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean)
has a single-payment entry and a two-payment entry. This registration
uses the book's explicit TurboSHAKE12 mode override. The compiler embeds
the two actual WordAnd systems, without translating their arithmetic
into a second payment implementation. Each lane selects exactly one.
Rotation by one fixes its enable mask, pairwise exclusion rules out two
enabled entries, and parity requires one. The active entry pins the call
record, successful status and fuel. Each Arena read names a distinct
sequential cell. The returned allocation holds the last hash output,
whose eight inputs must equal the before and after roots in order.

Each invocation uses nine one-block hash ports, three per entry and three
for the ordered history. The inactive entry gets disabled oracle values.
Raw hashes are constrained even for the inactive entry. The
[recursive circuit](../../dsig-v2/crates/dsig-sheetpan/src/circuit.rs)
uses 36 slots in the existing Keccak coprocessor for four live lanes.
Links bind all message and digest words, and rows or links fix the
domain, padding and zero capacity. These links enter the key's spec
digest and the verifier compiled into its own successor.

For a four-word account root `s`, history `h` and command `op`, the new
account root `t` must be realized by the selected program. Write `H` for
the registered eight-word to four-word sponge.

```text
op    = (entry, arg0, arg1, fuel)
input = H(s, h)
next  = H(input, op)
output = H(t, next)
```

Binding the entire input frontier preserves the intermediate roots even
when different paths converge. The first history is the application
registration digest, which includes the domain, genesis, program,
effective hash, channels and compiled transition key.

## Receiver and issuer

1. Both parties independently register the program, sorted entry list
   and block width. Create `EndpointJournal::inductive` with the policy
   domain and initial root. `frontiers()` supplies genesis and current
   values. Retain a checkpoint pin independently of the image.
2. The issuer passes the previous frame, its public count and frontier
   plus the next block's arenas and invocations to `EndpointIvc::append`.
   Host code generates the witness, including the previous transcript
   and Merkle paths. `Transition::append_receipt` only decodes the prior
   and requires compatible framing and dimensions. The transition route
   omits native predecessor verification, local block evaluation as an
   admission test, the canopy diagnostic and the whole-table witness check.
   Producing bytes is never evidence of acceptance.
3. A [receiver](../../panzk/crates/panzk-zkvm/src/fp_checkpoint.rs)
   computes the expected frontier from its own retained head, requested
   calls and proposed new roots. `verify_extension` checks the final
   proof once, then returns a `CheckedSuffix` usable by the Lair.
   This costs work proportional to the **new** calls plus one decision.
   `EndpointIvc::verify` checks an already pinned frontier without
   walking the call list. A count and digest alone cannot tell a new
   receiver which calls it intended to authorize.
4. `Lair::anchor_journal` signs and publishes the chosen change and
   consumes the previous checkpoint once. This operational policy
   remains outside the proof. The run restarts the application receiver
   after each publication. The Lair and shared portal stay live.

## Complete receipts

Eight issuer processes appended four invocations each, alternating the two
entries within blocks. The receiver replaced the previous proof at every
step. The last process received just the public frontier and the final
frame, with the genesis and book fixed by the test.

| Calls | SSP1 including canopies, bytes | Framed bytes | Proving seconds |
|---:|---:|---:|---:|
| 4 | 527,256 | 616,960 | 10.63 |
| 8 | 526,392 | 616,960 | 7.65 |
| 12 | 527,064 | 616,960 | 7.02 |
| 16 | 526,872 | 616,960 | 7.08 |
| 20 | 526,776 | 616,960 | 7.03 |
| 24 | 525,608 | 616,960 | 8.24 |
| 28 | 524,376 | 616,960 | 7.55 |
| 32 | 525,240 | 616,960 | 7.19 |

The final verifier took 20.0 ms after key construction. Forty-three
transfers left 999,003 with the payer, 954 with the recipient and 43 in
fees. These are local two-worker measurements with public inputs.

The size ceiling comes from the registered proof geometry. The codec
measures the fixed skeleton with empty opening payloads. For this key it
charges 116 queries, at most 64 base words and 16 extension symbols per
query, and at most 19 + 15 sibling digests per query. Merging paths and
omitting folded symbols reduce actual usage. An eight-byte length and
canonical zero tail make the complete frame fixed size. The length is
public. Neither padding nor recursion makes this a hiding proof.

## Does rejection survive one more recursive step?

In a separate three-block run the test made three invalid eight-call
candidates. For each candidate it used the resulting complete proof as
the input to the next prover with four continuous new calls. It generated
the twelve-call descendant **before verifying either proof**. Both verifiers
used the exact genesis, count and frontier claimed by the corresponding
prover. Each candidate had canonical framing and 616,960 bytes.

| Altered witness | Eight-call rejection | Twelve-call descendant rejection |
|---|---|---|
| Wrong preceding history with the genuine prior proof | Unified outer equation | Unified outer equation |
| Changed first canopy digest of the prior proof | Canopy final equation | Unified outer equation |
| One wrong balance inside the new block | Application batch outer equation | Unified outer equation |

The test requires proof-level rejection. It fails if the prover refuses
to construct the candidate, if the codec refuses it, or if the public
header differs. A separate valid branch passed the same sequence of
issuance and verification. These controls exercise recursive verification
and do not estimate its soundness error.

## Formal scope

[TransitionSheetpan](TransitionSheetpan.lean) requires hash equations on
the live lanes, using the Lean Keccak-p[1600,12] permutation, as well as
the padded word rows. [EndpointInduction](EndpointInduction.lean) uses
three specific hash ports and a local application refinement to derive
an exact prefix and a legal ordered suffix at arbitrary depth. The
alternatives retain a conflicting pair of openings at a requested
boundary, a framed-XOF collision, or a bad opening in the extracted chain.
The statement still assumes the Sheetpan lowering and log contract and
the registration's per-lane application semantics. The separate
[payment arithmetic](journal-checkpoint.md) proves the checked debit
and credit calculations. The end-to-end compiler correspondence and a
cryptographic error bound for this combined construction remain open.

The current compiler covers flat endpoint regions with sequential Arena
reads, fixed-cost successful calls, one-block TurboSHAKE12 and a final
two-cell allocation. Dynamic calls, attached channels, field and integer
coprocessors and the 24-round hash variant need additional lowering.
The key fixes a positive block width. Choose one for individual calls.
The journal has a checked 32-bit count. Sheetpan uses Classical128
parameters and its history-dependent accounting. The proof size bound
does not imply an unlimited security budget.

## Replay

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
(cd docs && lake build WorkshopNotes)
cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --exact lair::tests::journal::induction::registration --test-threads=1
DWW_IVC_BLOCKS=8 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  --ignored --exact lair::tests::journal::induction::independent_processes \
  --test-threads=1 --nocapture
```

Use a host with at least 12 GiB available for the prover. The
[integration test](../../panzk/crates/panzk-zkvm/src/lair/tests/journal.rs)
launches a fresh copy of its own executable for each block and final
decision. The measured builds linked scoped rustc targets to warm
dependencies. No chain deployment or real transfer is involved.
