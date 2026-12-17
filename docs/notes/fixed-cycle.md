# Repeated recursive verification over one payment statement

16 December 2026. The Rust relation in `dsig-sheetpan` consumes a complete
projected `SFQ1` payment proof once. Its base key checks that proof. A second
key checks either the base proof or another proof under its own key. Both
keys use the same 27-variable table and the same public port layout. The
receiver checks a single scalar claim at the end of the latest proof.

The complete reduction includes the ThreeStage verifier's Keccak,
tuple lookup, unified sumchecks, FFT, transcript and PCS opening. The
remaining public work comprises two fixed queries against authenticated
transcript views and one final evaluation of the registered polynomial.
The receiver derives all three responses from its own graph, registration
and proof-bound coordinates. It does not read an issuer's verdict.

The first example holds one original payment graph and one endpoint
fixed while proving repeated verification. The SCW1 extension below
executes four new public payment calls per successor, with changing
balances and a running digest of their ordered operations.

## Measured complete receipts

The three-node, two-seal graph used 3,230 public words, 155 public query
coordinates and 27 committed variables at every depth. Fresh receiver
processes accepted the base and 13 successors. Raw receipts ranged from
320,928 to 326,832 bytes. A sharp [334,184-byte transport frame](cycle-budget.md) includes
an eight-byte actual length and canonical zero padding. The bound accounts
for all three correlated Merkle stages, not three independent maxima.
The registered table and reduction schedule stayed fixed. A receiver
decided each complete receipt in roughly 0.1–0.36 seconds in the observed
run, using the warm local build.

The base and first two successors were also sent as 334,184-byte frames
between fresh processes. Altered statement words, counts, carry words,
packets and detached payment ancestry were refused. Replacing the line
quotient with zero coefficients produced a well-formed successor whose
failure appeared at the terminal scalar check. A second successor of
that false candidate also failed there.

## Mathematical scope

`LineFold.lean` checks the quotient identity and the adaptive line
argument. `CycleSound.lean` checks counter increment, base versus step
selection and induction over every representable count. The Rust counter
is 32-bit and cannot wrap, so this implementation allows at most
2³²−1 successors. It does not establish literal unbounded-depth execution.
For a registered polynomial of degree at most 80, the conditional
line-fold failure bound is 81·count/2³²⁰. The bound still assumes sound
Slab and component proofs, collision resistance for registered digests,
fresh independent challenges and a valid Fiat–Shamir reduction. The Lean
model does not yet prove that the Rust lowering implements every modeled
equation.

The profile is transparent Classical128. No joint hiding claim follows
from this experiment. Separate real-receipt privacy measurements show why
mask reuse across two verifier tapes cannot be assumed safe.

The fixed frame is a physical size bound for this graph and registered
query width. Changing either requires a new bound.

## Changing payment state under the same Step key

SCW1 starts with the real projected journal after 12 SemVM payments.
The base relation hashes the receiver-pinned balances into the SemVM
root, combines that root with the receiver-pinned original history and
links the result to the original graph tip already present in the
authenticated child statement. A successor constrains four ordered
payment operations, carries the previous balances from the child proof,
and hashes its preceding digest, count, eight amounts and new balances
in a reserved Keccak row. The initial continuation digest is zero.
All fifteen work words are public. The receiver recomputes the digest
of the requested operation sequence independently.

For this two-seal graph the recurring Step key has 27 address bits,
3,163 public words, 156 local query fields and 38 structured regions.
The first three raw receipts were 325,120, 326,480 and 326,096 bytes.
Fresh receivers accepted the balances
`[999633,351,16] → [999518,461,21] → [999375,598,27]`.
A further 13-successor run reached 64 total calls and
`[998027,1888,85]`. All 14 raw receipts were accepted in separate
receiver processes. Their lengths ranged from 321,312 to 328,288
bytes, varying only in the merged PCS opening. The registered graph
has a 334,624-byte raw ceiling and a canonical 334,632-byte frame
with length and zero padding. The frame calculation uses the common
87 draws across all three Merkle stages. A second shell-only replay
sent all 14 receipts as exact-length frames and repeated the false
anchor, invalid payment, reordered request and detached history
controls. The decoder refused nonzero padding.

Complete reproofs with wrong initial balances or original history
failed at the inner final equation. A zero mandatory transfer and a
detached history failed the outer final equation. A reordered block
kept the same balances, was accepted for its own digest and was
refused for the requested digest. The issuer generated successors
before any predecessor decision in the long run. The cold receiver
checked the latest receipt first.

`CycleWork.lean` proves exact unsigned payment arithmetic, conservation,
ordered four-call composition and the conditional induction statement.
This is a public payment demonstration under the 32-bit count bound.
The Rust circuit to Lean model correspondence and cryptographic
Fiat–Shamir reduction remain proof obligations. SCW1 does not prove
joint hiding, and its graph-specific frame is not a universal size
bound for every application.

## Why the count remains

The count is a well-founded rank for recursive soundness. A proposal
to retain only a Base/Step phase bit and a rolling digest has a
circular-witness problem at the abstract relation level. A Step proof
could nominate a Step proof as its child indefinitely without reaching
Base. A hash cycle need not be a hash collision, and an extractor that
returns another proof does not by itself terminate. The payment
workload has an additional rank because every block decreases the
payer balance, but that is specific to this book and also finite.

A wider nonwrapping count can extend the supported horizon while
preserving the induction argument and fixed per-step geometry. Its
claim must remain precise. Finite-width proofs cannot attest an exact
natural-number length without a bound. At very large depths, the
union bound on polynomial checks also ceases to give a useful
security estimate even when the counter has not overflowed.

## Decision from a retained order

The local Lair example seals the receiver's requested operation history
in a 92-byte order. A caller can append blocks incrementally, retaining
the order and its independent 32-byte pin. The payment policy binds the
two original SemVM segments to a separately pinned projected checkpoint.
The cold receiver loads that checkpoint, the order and the latest
334,632-byte SCW1 frame. It verifies the frame against the already
prepared order and creates a checked journal suffix. The Lair publishes
that suffix through its existing Anchorcall and refuses replay.

On the retained 64-call fixture, verification including registration
and the current frame read took 297 ms. Building the order is measured
separately because it is proportional to the operations as they arrive.
The receipt verifier needs no old receipt or per-operation transcript.
This uses a local fixture ledger and the 32-bit journal count.

With the full-feature Rust example and the saved projected journal run,
`scripts/check-cycle-work "$binary" "$run" --steps 2 --negative --journal`
replays the chain, the false children and the local Anchorcall. The
shell launcher only moves fixture files and starts separate processes.
