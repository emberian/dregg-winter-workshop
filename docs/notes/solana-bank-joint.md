# Two Agave banks in one PanZK opening

[Measurements](solana-bank-joint.json) · [Rust](../../panzk/research/bank/src/joint.rs) · [Harness](../../panzk/research/bank/joint_demo.py) · [Lean](../../panzk/research/bank/Joint.lean)

A fresh producer proved the credit bank at slot 10 and the two-expiry bank
at slot 12 together. The receiver checked both fast certificates and
footers by local Osaka calls, then checked one Qrom128 Slab proof in Rust.
It recovered the same three 197-byte account records as the separate
proof routes. Their three singleton roots and intent IDs matched the
[funded EVM replay](../../dreggference/scripts/bank_gate/measured/path.json).

The producer needs the public changes for both banks. This does not
combine two sealed proofs after losing their inputs. The arithmetic proof
does not establish that slot 12 extends slot 10. The checks are independent
questions about two selected banks under a pinned local epoch and program.
Only the direct EVM experiment below releases funds.

## Two ways to reduce work

1. The large payloads in these early local banks have zero-filled interior
   chunks. The zero schedule fixes them inside the relation. For each
   eligible range the verifier derives the BLAKE3 non-root chaining value
   of zero bytes at the exact offset and length. It checks the exposed
   coordinate for agreement. The first chunk and metadata suffix stay in
   the proof. A nonzero interior forces the producer to use general mode.
   The ten distinct public constants replace the [subtree certificate](panzk-reuse.md)
   for this fixture. Real active banks can have far less repetition.
2. Each bank retains its own 2,048-byte initial and final vectors. The
   joint compiler remaps all producer links first. Only equal complete
   descriptors with no free input may then share a node. The two banks'
   witness-bearing nodes remain separate even when their local identifiers
   coincide. All 64 output ports are pinned. The transcript binds the
   ordered manifests, deployment registration, schedule and child vectors.
   The reader selects the actual routes and checks them against that data
   before returning any answer. A repeated payout is still forbidden by
   the consuming escrow.

The independent reviews suggested testing a different registration and
removing inter-bank sharing. The latter saves little implementation code
and crosses a costly padding boundary. Keeping the 28 reusable calls
separate requires 4,096 lanes rather than 2,048. The tests distinguish a
shared public graph from two separate free witnesses. Lean proves
projection of a joint evaluation along a dependency-preserving mapping
and agreement on all 32 output chunks per bank. It assumes the mapping
respects labels and links. Rust-to-Lean refinement, full cryptographic
soundness and the EVM implementation of the Slab decision remain open.

## Price on the actual packets

| Run10 route | Calls | Proof B | Manifest B | Opening B | Data gas |
|---|---:|---:|---:|---:|---:|
| General joint | 7,170 | 388,268 | 25,570 | 377,352 | 16,526,370 |
| Zero joint, sharing disabled across banks | 2,064 | 349,588 | 25,570 | 338,872 | 14,982,080 |
| Zero joint | 2,036 | 298,796 | 25,570 | 288,280 | 12,956,040 |
| Zero credit alone | 998 | 253,708 | 12,412 | 245,440 | 10,629,170 |
| Zero expiry pair alone | 1,066 | 294,780 | 13,159 | 286,312 | 12,298,720 |

One two-thread Persvati run took 1.08 s to produce the zero joint proof
and 69.9 ms for the Rust reader's timed section including plan generation.
The general joint took 3.63 s and 79.6 ms. These exclude receiver setup,
process startup, certificate and footer calls. The receiver retained the
registration, pin and orders, without passing the original account
payloads or ELF to the proof checker. Each joint variant refused 14
negative cases with no emitted answer, including a changed second bank,
a wrong last route, a repeated bank, and concatenated solo proofs.

Data gas is the cost of putting the actual proof plus manifest into
a single no-code transaction in local Osaka. It includes no proof check.
The zero joint saves 43.5% over the two matched solo transactions.
Each schedule changes the transcript, so proof bytes need not match.

## What still costs money

The 288,280-byte opening contains 136,056 bytes of fibers and 104,160
bytes of Merkle paths and canopies. The latter represent 2,170
48-byte digests. The [existing EVM node meter](../../dreggference/scripts/bank_gate/node_cost.py)
passed its known-answer vector, then used 62,405 and 2,367,145 gas for
one and 65 calls respectively. That is about 36,012 gas per extra
addressed TurboSHAKE node through this interface. Digest count is not
the exact number of internal hash calls. A literal loop at that rate
is an unattractive starting point. Price a specialized opening backend
with the same authenticated claims before adding another recursive layer.

The same external-call loop measured 28,828 and 185,408 gas for one and
65 calls to a native Keccak control, or 2,447 gas per extra call. It uses
two domain-separated KECCAK256 evaluations to produce 48 bytes from the
same children and address fields. It changes both framing and digest.
Neither benchmark is on the funded BankGate route. Agave account hashing
there still requires BLAKE3. The [joint prover](../../panzk/research/bank/src/proof.rs)
uses the generic binary transcript and [addressed TurboSHAKE tree](../../dsig-v2/crates/dsig-binfield/src/merkle.rs).
The [row-specific Keccak tree](../../dsig-v2/crates/dsig-binfield/src/row_tree.rs)
and EVM transcript are precedents. Switching the transcript alone would
leave the generic PCS tree unchanged. A new backend needs newly produced
proofs, a distinct domain, matched prover and verifier, and its own
security analysis.

The direct [ImageBook](../../dreggference/scripts/bank_gate/ImageBook.sol)
can also benefit. Its optional [constant generator](../../dreggference/scripts/bank_gate/zero_book.rs)
precomputes 21 aligned zero spans in the direct gate's smaller tiling.
Each entry is keyed by the exact offset, length and SHA-256 of the data.
A changed byte misses the entry and goes through ordinary EVM evaluation.
The constants are part of the independently chosen verifier implementation.
The deployment cost rose by 661,292 gas. The first bank fell from
39,439,707 gas to 18,491,888 and the second stayed at 17,104,834.
Including setup, funding, payout and two refunds the new run used
62,358,379 gas in 67 transactions. The [full comparison](../../dreggference/scripts/bank_gate/check.sh)
checks all 44 vector digests, the three roots and actual balance changes.
The local genesis, replay and signed-difference assumptions remain those
of [BankGate](solana-bank-gate.md).

## Reproduction

Use local Anvil, Cast, Forge and solc 0.8.30. Run from the workshop root
with two threads. Keep the enrollment directory independently controlled.
The producer and receiver in this example share a machine.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
lean +"$(cat dsig-v2/lean/lean-toolchain)" -j2 panzk/research/bank/Joint.lean
python3 -B dreggference/scripts/bank_gate/node_cost.py
cd panzk/research/bank
unset CARGO_TARGET_DIR
cargo build --release --locked --offline -j2 --bin bank-xof
cargo test --release --locked --offline -j2 --bin bank-xof
d=$(mktemp -d)
python3 -B joint_demo.py enroll "$d/enrolled"
python3 -B joint_demo.py produce "$d/enrolled" "$d/out"
mkdir "$d/reader" "$d/packets"
cp "$d/enrolled/"*.json "$d/reader/"
cp -R "$d/out/"joint-* "$d/out/"solo-* "$d/packets/"
python3 -B joint_demo.py receive "$d/reader" "$d/packets" --report "$d/measurements.json"
```

The node meter additionally needs the emitted Zku1SemVmVerifier artifacts.
The direct paying replay uses the [BankGate prerequisites](solana-bank-gate.md#reproduce).
