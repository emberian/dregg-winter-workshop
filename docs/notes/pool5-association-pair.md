# One opening for both Pool5 association statements

16 December 2026 · D12 supplier payment · depth-six association · local proof experiment

**For the same Wasm payment, the raw proof and delivery fields fell from
2,941,626 to 452,306 bytes (84.6%).** A fresh native verifier accepted
one 183,608-byte association proof covering both original input links.
The [supplier fixture](../../scripts/check-pool5-supplier) preserved
the 264,426-byte JoinSplit and both 2,136-byte delivery frames. It used
the same relayer key for recipient and relayer as the direct L1 browser
path and independently reproduced the resulting statement binding.

| Same two synthetic service receipts | Usual browser route | With native association pair |
|---|---:|---:|
| Association proof bytes | 2,672,928 | 183,608 |
| Total raw proof and delivery bytes | 2,941,626 | 452,306 |
| Base64 characters for those fields | 3,922,168 | 603,076 |

The credential holder paid five units to a supplier and received one
unit of change. A fresh supplier wallet opened its note and proved
withdrawal. All measurements here start after two **assumed** service
claims. The test has no policy authority, daemon admission, ledger, SBF
transaction, gas measurement or fee quote. It excludes JSON metadata,
policy and public statement framing. The paired prover runs beside the
local fixture in native Rust. It is not in the released browser Wasm.

## Where the saving comes from

The [browser](../../dreggference/web/wasm/src/lib.rs) uses
`MicroVoleithProfile::Qrom128` twice. In each 1,336,464-byte
[MVH1](../../dsig-v2/crates/dsig-slab/src/micro_voleith.rs) proof,
1,285,136 bytes are corrections and 41,256 are the masked witness.
The 31 corrections of 5,182 words each explain most of the volume.
Changing only the representation of the public roots would hardly help.

The [native comparison](../../dreggference/scripts/pool5_association_pair.rs)
uses the same two original
[Lean descriptors and Rust trace builders](../../panzk/crates/panzk-zkvm/src/pool5_joinsplit_poi.rs)
for all three runs. These two inputs occupy different exclusion gaps.
Every depth-six trace has 5,157 words, 5,222 logical AND rows and 18
public words. In each trace 15 Keccak-p[1600,12] slots occupy 4,875
words. The JoinSplit itself uses a depth-12 pool, a different relation.

| Native check | Bytes for two inputs | Prove and serialize | Decode and verify |
|---|---:|---:|---:|
| Independent MVH1 Qrom128 | 2,672,928 | 204.0 ms | 188.5 ms |
| Independent SLP1 Standard128 Uniform | 273,040 | 177.6 ms | 9.1 ms |
| Paired SLB1 Standard128 Uniform | 185,752 | 113.6 ms | 3.7 ms |

One local run per row, sequential independent proofs, already loaded
descriptor. Native timing includes building witness traces from paths.
Proof lengths and timings vary with fresh entropy and local load. The
largest gain comes from switching to the existing Uniform prover.
Combining those two Uniform proofs saved a further 87,288 bytes (32.0%).
The paired opening alone took 173,960 bytes.

[Standard128 Uniform](../../dsig-v2/crates/dsig-slab/src/zk.rs) selects
`BinTarget::Qrom128`. [The accounting](../../dsig-v2/crates/dsig-binfield/src/accounting.rs)
sets a 128-bit QROM target at 2⁶⁴ queries with 384-bit digests.
The MicroVOLE driver's formula for this circuit gives 128.655 bits.
Both are implementation targets. The switch changes the argument,
commitment and transcript. This experiment establishes neither an
end-to-end security reduction nor a hiding theorem for either route.
Uniform Everyday80 maps to Classical128 and would change the target.
The separate D12 spend stays Everyday80 throughout.

## What is actually shared

The existing [SLB1 batch engine](../../dsig-v2/crates/dsig-slab/src/slab_circuit.rs)
uses distinct table segments and separate hidden AND proofs. One
wiring proof, commitment and opening serve the group. Both witness
traces remain present. The transcript takes the member count, circuit
digest, ordered words and context for every item before challenges.

The test receiver reconstructs the statements from its own query.
The pool scope, bus schema v1, clean root, bad-deposit gap root and
Both mode are fixed for the pair. Each four-word link must occupy its
own JoinSplit position. There is no second set of prover-selected roots.
For the two-input route the context is
`DWW/Pool5/PoI/SLB1/D6/both/standard128/v1`. The native tests cover
swapped links, a changed statement field on either side, mismatched
profile and context, malformed proof, and a valid real-plus-dummy
alternative checked against its own two links. The JS fixture runs
the receiver again with each of its five public 32-byte fields changed.

A live receiver would derive both links from a separately verified
JoinSplit and obtain the policy from its pinned local state. It must
validate membership scope, active policy, registered depth and profile,
and use the exact SLB1 decoder. The
[current daemon](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs)
expects two MVH1 proofs. A new explicit verifier choice is required.
The association check alone cannot authorize a payment or demonstrate
solvency. Reusing a previous verdict across changed salts, links or
policy roots would establish a different statement.

## Multiple pairs in one wallet

These are **association-only** trials. One local prover holds up to
32 distinct synthetic witnesses under the same roots. Every adjacent
pair represents one payment's two public links. The receiver checks
the normalized ordered list in one shot. Each run also rejects the
wrong profile and a shortened list. The stronger Qrom148 control uses
its own context and 20 extra target bits.

| Pairs | Standard128 bytes | Per pair | Prove ms | Verify ms | Qrom148 bytes | Per pair | Prove ms | Verify ms |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 183,592 | 183,592 | 114 | 4.1 | 196,080 | 196,080 | 152 | 11.9 |
| 2 | 229,448 | 114,724 | 207 | 5.9 | 245,400 | 122,700 | 249 | 12.4 |
| 4 | 290,472 | 72,618 | 403 | 9.4 | 305,832 | 76,458 | 402 | 15.8 |
| 8 | 383,216 | 47,902 | 880 | 16.9 | 399,152 | 49,894 | 825 | 22.4 |
| 16 | 472,992 | 29,562 | 1,658 | 36.1 | 494,000 | 30,875 | 1,388 | 35.1 |

Sweep proving starts with the traces ready. It includes serialization.
Verification includes decoding. The observed reversal of prover times
at larger sizes should be repeated under controlled load before drawing
performance conclusions. The 16-pair Standard128 opening was 285,040
bytes, leaving 187,952 for everything else. A second run needed 29,813
bytes per pair under Standard128 and 30,874 under Qrom148 at width 16.

A useful first consumer is a single wallet with multiple independent
bills ready now. Grouping publicly links requests, and verification
requires the entire group. Unrelated senders cannot safely give a
relay these witnesses. A relay sees only proofs on the ordinary route
and cannot produce this batch from them. Preserve a separate single
payment option and check live consumption per payment after verifying
the association group. A common invalid or unavailable group can delay
everyone who relies on it.

## Repeat

Use the pinned host Rust toolchain with matching warm `dsig_field`,
`dsig_binfield` and `dsig_slab` release rlibs and an existing
`dreggference_wire` host rlib. The wrapper defaults to
`target/release/deps` and `target/debug/deps`, respectively.
Override with `POOL5_PAIR_DEPS` and `POOL5_PAIR_WIRE_DEPS` in a
different warm workspace. No Cargo rebuild is performed. The last
command also needs the [supplier prerequisites](pool5-supplier.md).

```sh
scripts/check-pool5-association-pair
scripts/check-pool5-association-pair --sweep
scripts/check-pool5-association-pair --supplier
```

The last mode locally passes synthetic salts, deposit indices and
public commitments to a test prover by pipe. No private fixture data
is written to disk. The independent receiver process gets the 160-byte
public query and canonical proof bytes only. The receiver does not
see the witness, credential or original association proofs. A deployed
wallet should keep the prover inside its custody boundary.
