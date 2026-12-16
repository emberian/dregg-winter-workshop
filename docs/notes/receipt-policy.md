# What a terminal diamond can authorize

The [delivery experiment](receipt-parts.md) recovered a valid SDG1. A
second, [packed](wrap-shapes.md) SDG2 proves the same public claim.
**Neither can authorize a Portal withdrawal.** The keys prove four
histories of a test account program. The receiver chooses the graph,
the key at each seal and the expected terminal commitment. The program
has no Portal recipient, nullifier or reserve.

## A public vector for the receiver

The [offline check](../../dreggference/scripts/receipt_policy.py)
reconstructs the fixture's 16 calls (20 transfers), 160 approval bytes
and seven intermediate values from the public requests in
[recursive_dag.rs](../../panzk/crates/panzk-zkvm/examples/recursive_dag.rs).
It uses an independent TurboSHAKE256 implementation with domain 0x1f,
the effective override of the [payment book](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean).
Both entry costs are 2. The seed is four little-endian words
`[70,9,3,1]`. It carries no Portal scope. These are public test secrets.

| Receiver input | Source |
|---|---|
| Graph and protocol | Fixed eight nodes, four seals, SDG1 or SDG2 chosen before decoding |
| Keys and counts | A,C allow entries 0 and 1. B,D allow 0. Four logical calls per seal, four lanes |
| Approval, five 32-byte values | Initial A frontier commitment, initial B,C,D account roots, expected final D frontier commitment |
| Intermediate outputs at bytes 8–231 | A, H(B₀,A), B, H(C₀,A), C, H(B,C), H(D₀,H(B,C)) |

H takes two states in the indicated order. The last graph output comes
from the approval, outside the proof. Each approved starting root is
for a separate account. A supplies evidence to both B and C. No balance
moves across either edge.

The [graph serializer](../../dsig-v2/crates/dsig-sheetpan/src/transition/join.rs)
writes a little-endian u64 node count, then each output followed by
its node. A seal has tag 0, **50 unpadded key bytes**, source and count.
A pair has tag 1 and two sources. A source is 0 plus 32 literal bytes
or 1 plus an earlier node index. All integers are u64 little endian.
The script freezes the two observed SSP1 key fields and can compare all
four 144-byte leaf headers. Real receivers independently register the
relations and retain the verification material. The vector checks
serialization and never derives verification keys from submitted leaves.

Both protocols give 848 statement bytes. The diagnostic Keccak-256 is
`4a69b3ff696c09551a2a3267b02a9a915cefa2dc64c13502ca384129afcf4bf8`.
It omits the choice of transcript. The Slab verifier absorbs the **full**
statement. Each single-byte low-bit change across 160 approval bytes
and 224 intermediate bytes changed the serialized statement.

## Where verification starts

| Measured wire | Bytes | Lengths | 96 KiB parts | Last part | Opening root offset | Part index |
|---|---:|---:|---:|---:|---:|---:|
| SDG1 | 770,624 | 13 | 8 | 82,496 | 386,680 | 3 |
| SDG2 | 590,304 | 7 | 7 | 480 | 206,744 | 2 |

Offsets and indices start at zero. SDG2 delivery here is computed
offline. Each wire has an eight-byte zero-padded tag and seven outputs,
then a u64 byte count per component. The last component begins with
`SPO2` padded to eight bytes and the 48-byte root. Derive offsets from
validated lengths. These measurements describe specific proofs.

A resumed verifier needs that root **before row zero**. Authenticate
the relevant chunk early or supply the root up front and require exact
equality when the opening is consumed. Bind one immutable program,
protocol, approval, statement and delivery manifest per session. Check
every supplied byte against its chunk and enforce canonical length,
index, unused zero slots and exact EOF. Persist the cursor, transcript
and outstanding claims or verify their committed preimages on resume.
[ReceiptParts](../../dreggference/lean/Dreggference/Evm/ReceiptParts.lean)
only checks each submitted part and emits a log. It retains no bytes
or progress for another contract to read.

The acceptance obligation for Lean is that a successful terminal state
implies acceptance of the same bytes by the specified decision relation
under the independently selected policy. For a split execution, prove
each accepted advance preserves correspondence to that verifier prefix.

1. Check all nested codecs, bounds and shapes. Reconstruct each view
   with the registered key, full 17-word predecessor and successor
   headers and ordered pair pins. In this fixture the predecessor
   height and physical count are (0,64), the synthetic successor (1,128).
   It adds no transfer. Constrain all 25 permutation input words and
   four output words for each pair.
2. Bind canonical Classical128 parameters, 30-variable layout, statement
   and opening root in the [Slab transcript](../../dsig-v2/crates/dsig-slab/src/slab.rs).
   For `dsig-sheetpan/terminal-dag/v1`, check four runs of Keccak GKR,
   canopy SelfShout and unified reductions, lifting each final claim
   with its two view bits. For `dsig-sheetpan/packed-dag/v1`, check
   the [shared reductions](../../dsig-v2/crates/dsig-sheetpan/src/transition/axis.rs)
   and selector mapping followed by four local unified runs.
3. Preserve run counters and challenge order. Verify the claim batch
   and complete bound binary PCS opening against the same commitment.
   Only then can the verifier record a terminal result. The existing
   [KeccakSlabVerifier](../../dreggference/lean/Dreggference/Evm/KeccakSlabVerifier.lean)
   takes an unbatched SolanaKeccakSlab WPRG envelope. Its ABI alone
   cannot provide this decision.

## From a decision to an effect

[Portal](../../dreggference/lean/Dreggference/Evm/DreggPortal.lean)
uses STATICCALL with `verifyReceipt(vkKernel, stmtRoot, proof)` and
[a 131,072-byte cap](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean).
Both diamonds exceed it. A staged verifier could finish in prior
transactions and expose a small read-only reference. The Portal must
still check live roots, expiry, reserve and single use at execution.
Key any completed result by the exact authorized statement and policy.
A host verdict or registrar admission would add a separate trust assumption.

The missing relation must prove that the authorized resource transition
produces exactly the Portal effects, including ownership and conservation.
For an anchorcall, bind Keccak-256 of the packed
`DRG/ANCHORCALL/EVM/v1` domain, scope (chain, Portal address, id),
kernel key, state, era, gap, wheel, nullifier, expiry, emitted commitment,
DA root, PTLC signal, recipient and ETH amount. The numeric widths are
64, 64 and 128 bits respectively, big endian, with a 20-byte recipient.
One proof cannot authorize a second recipient or fresh nullifier.
Anchorcalls leave the pinned roots unchanged. Rotation uses a separate
statement over old and new roots and era, batch DA, outbox and reserve delta.

[Lair](../../panzk/crates/panzk-zkvm/src/lair.rs) stages a host update,
signs a latch entry and commits after a successful
[host decision](../../panzk/crates/panzk-zkvm/src/anchor_powercall.rs).
That callback receives a kernel key and a TurboSHAKE frame digest under
`DRG/ANCHORCALL/FRAME/v1`. Its little-endian frame permits a recent
state root, 50-byte state, burns and commitments, 48-byte gap and wheel
roots, multiple signed asset deltas and optional flash terms. It lacks
the EVM recipient. A bridge needs an explicit constrained projection
and policy for omitted fields, including an asset mapping and destination
authority. Reject unrepresented effects. Test a valid history against
a changed recipient, scope, nullifier, expired era and rotated roots.

## Replay

Run the public vector with no proof files. Optional arguments compare
the exact recorded fixtures, so a freshly randomized proof may have a
different manifest. Use four-seal outputs of the
[runner](../../scripts/check-recursive-dag) with the matching profile.

```sh
uv run --no-project dreggference/scripts/receipt_policy.py
uv run --no-project dreggference/scripts/receipt_policy.py \
  --pin "$PIN" --dag "$SDG1" --leaves "$A" "$B" "$C" "$D"
uv run --no-project dreggference/scripts/receipt_policy.py \
  --pin "$PIN" --packed --dag "$SDG2" --control "$WRONG_CHILD"
"$NATIVE" --packed verify "$PIN" "$SDG2"
"$NATIVE" --packed reject "$PIN" "$WRONG_CHILD"
```

The 589,776-byte packed canopy control passed outer framing with the
same 232-byte prefix and statement. Its manifest starts `00f438cc`
instead of `971ad835`. Native verification rejected it at `InnerFinal`.
Flipping the first SDG1 opening root byte also preserved outer framing
and failed the native product check. The script reports
`proofChecked: false` in every mode.
