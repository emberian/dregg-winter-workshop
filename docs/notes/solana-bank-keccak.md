# Checking a PanZK bank packet with native Ethereum hashes

[Measurements](solana-bank-keccak.json) · [Run10 and its assumptions](solana-bank-joint.md) · [Harness](../../panzk/research/bank/keccak_demo.py) · [Packet reader](../../dreggference/scripts/bank_gate/BankPacket.sol) · [Sampling law](../../panzk/research/bank/Sampling.lean)

Two fresh public proofs cover the same local Agave banks in opposite orders.
They answer three requests, one credit and two expiries. Each proof has a
single signed local Osaka transaction that reads the original packet and
checks the hash work. Rust checks the complete Slab arithmetic. The Osaka
reader has no power to release funds.

| Signed packet check | Credit then expiry | Expiry then credit |
|---|---:|---:|
| Proof bytes including both child vectors | 295,484 | 298,300 |
| Manifest bytes | 25,570 | 25,570 |
| Additional advice bytes | 7,266 | 7,266 |
| ABI calldata bytes | 328,580 | 331,396 |
| Distinct first and second tree leaves | 173 / 170 | 173 / 171 |
| Gas inside the function | 3,462,210 | 3,517,310 |
| Receipt gas | 13,115,150 | 13,228,720 |
| Osaka calldata floor | 13,115,150 | 13,228,720 |
| Refused mutations | 28 | 28 |

Deployment with a pinned registration cost 2,249,520 gas separately.
The internal measurement uses a gasleft difference over the body in a
matching eth_call. The receipt already accounts for execution and data.
Charging those two rows additively would overstate the price. The normal
order leaves 3,662,066 gas to the transaction cap by receipt and additional
execution may fit under the data floor. The body measurement excludes ABI
dispatch and return. A complete verifier has yet to be priced.

## What changed

The [binfield implementation](../../dsig-v2/crates/dsig-binfield/src/merkle/hash_mode.rs)
retains 48-byte digests. Each preimage starts with a leaf or node tag,
three big-endian 64-bit coordinates for tree, level and index, and a
branch byte. Take 32 bytes from KECCAK256 on branch zero and the first 16
from branch one. The node preimage fits one rate block per branch. A CPU
path supports ordinary and non-streaming Prefix commitments. Descriptor
word seven is 2 for paired Keccak with merged paths. The two native formats
retain tags 0 and 1. Streaming Prefix and P12 accelerators do not implement
this option.

The [transcript](../../dsig-v2/crates/dsig-binfield/src/transcript/evm.rs)
uses two KECCAK256 outputs per close with a 64-byte chaining value, consumed
word count, draw or alignment tag and pending little-endian words. The
receiver selects the suite and shape up front. The emitted bank statement
also binds the mode. The existing Qrom128 geometry is a matched experimental
control. Its security claim does **not** transfer to this transcript or
commitment without a new argument. There is no hiding claim.

Solidity uses native KECCAK256 for every dynamic transcript and Merkle hash.
It uses SHA-256 for the pre-existing bank statement. A fixed XOR/AND circuit
identifier is still computed using TurboSHAKE in Rust and embedded in the
Osaka reader. No software P12 permutation runs there. Agave's BLAKE3 XOF is
the computation being proved. Changing that function would change the bank
claim.

## Removing 3 MB from the verifier's internal work

The explicit Slab wiring header for this shape was 3,167,129 bytes. It is
deterministically generated from the bank statement, including the
registration digest, ordered canonical manifests, shape, both 2,048-byte
child vectors and compiler version. The generated route absorbs a 40-byte
header consisting of WIREGEN1 and that statement digest. Both Rust parties
still construct every constraint. This saves no corresponding megabytes
of transaction data because the old packet never transmitted that header.

| Keccak route | Public verifier replay bytes | Packet floor without execution |
|---|---:|---:|
| Explicit wiring | 3,633,795 | 12,968,350 |
| Generated wiring | 70,812 | 12,822,330 |
| Generated wiring, reversed | 70,812 | 12,935,750 |

The replay counts nine bytes per recorded word operation. Proof length
varies with the sampled sibling sets. An earlier isolated transcript replay
took 2,633,730 gas and a combined replay from absorbed words and reconstructed
trees took 11,974,090. These alternate experiments are excluded from the
original-packet receipts above.

The generated route is sound only to the extent that the versioned public
statement uniquely determines the constraints used by the verifier. Never
accept a prover-supplied recipe or wiring. A compiler change requires another
version. Rust tests supply wrong counter and chaining inputs together with
their matching forged accumulator output. The arithmetic rows themselves
are valid. The generated wiring still rejects both.

## What the packet transaction actually establishes

1. The contract hashes the immutable registration pin, supplied manifest
   bytes, fixed mode framing and both child vectors into the same statement
   key as Rust. It checks lengths and counts for the specific Run10 shape.
   It does not interpret the JSON or select a canonical bank history.
2. It reconstructs all 6,847 absorbed words from the original SIMD, wiring,
   claim-batch and PCS messages, fixed protocol constants and the statement.
   The fixed [sampling schedule](../../dreggference/scripts/bank_gate/BankSampling.sol)
   advances over arithmetic challenges, checks 20 low grinding bits and draws
   173 positions. Neither a transcript tape nor a claimed final frame is
   supplied to the contract.
3. The sidecar contains one big-endian 16-bit position and one 40-byte
   omitted symbol per distinct first-stage query. Both sets of leaf indices
   must match the draws, with the second projected by shifting right three.
   The [Merkle check](../../dreggference/scripts/bank_gate/KeccakOpenings.sol)
   enforces strict order, exact path consumption and both roots taken from
   the transcript. Lean proves the cardinality and coverage argument and
   bitmap index bounds. The Solidity implementation and its fixed schedule
   are tested differentially, without a bytecode refinement theorem.
4. The harness compares the returned key and final frame to an independent
   Rust verification. The successful signed transactions and mutation
   failures are local to Anvil. No caller should treat this view function
   as a spend authorization.

A changed field message can fail because it changes the sampled coordinates
or grind. Such a refusal does **not** demonstrate that the EVM checked the
corresponding polynomial identity. The outstanding checks include SIMD and
wiring sumchecks, public weights, claim batching, ring switching, PCS fold
consistency and evaluation of the final polynomial. In particular, the EVM
checks that the 40-byte advice values open in the second commitment. It
still needs to derive them from the first tree and fold challenges.

## Controls and next work

The cold verifier receives a registration and independently pinned orders,
plus packets copied without the source account archive or ELF. Separate local
Osaka calls check the fast certificates and footers. Rust validates the bank
binding, routing policy and proof before exporting a replay. A failed route
emits no replay. Every matched manifest, child vector and returned account
record agreed across suites. The five original proof packets reproduced the
previous bytes exactly. Each joint route refused 15 malformed or mismatched
requests. The two banks are separate questions under a pinned local epoch.
This experiment proves neither succession between them nor public finality.
The 62,358,379 gas [direct paying control](solana-bank-joint.md) remains a
different construction including funding and settlement.

Independent reviews prompted an external leaf vector, a two-thread check
for missing root records, both bank orders, duplicate and unsorted positions,
and separate gas reporting. One review questioned the grinding mask. Lean proves that the big-endian
mask 0xffff0f checks exactly the low 20 little-endian bits. Both actual
draws start with bytes 00 00 a0. The upper nibble of byte three is free.
Absorb word 589 (zero-based) was also checked against both packets. It is
the start of the wiring sum at offset 8,432. The repeated key ends at word
588. The nonce test compares grinding at all 17
rate offsets with a direct transcript draw using one and two workers. The
recorder is thread-local and the exporter requires complete ordered root
coverage. Parallelizing verification within a proof would need explicit
record merging. Future tests should force repeated first-stage draws and
exercise more circuit sizes before generalizing these offsets.

The highest-value arithmetic experiment is to recover all 173 elided
symbols on Osaka and compare them to the existing Rust sidecar. The
first tree alone has 173 × 63 = 10,899 pair folds. Price these before
optimizing buffer copies. Lowering receipt gas below the current floor also
requires fewer transmitted bytes. In the normal order the opening spends
136,056 bytes on fibers and 100,848 on siblings.

## Reproduce on a private machine

Use the locked bank workspace, the local Run10 fixture, Rust 1.99.1,
Foundry 1.7.1 and cached solc 0.8.30. The harness compiles via IR with
10,000 optimizer runs targeting Cancun and starts loopback Anvil with
the Osaka hardfork. Run from the workshop root.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
lean +"$(cat dsig-v2/lean/lean-toolchain)" -j2 panzk/research/bank/Sampling.lean
cd panzk/research/bank
unset CARGO_TARGET_DIR
cargo build --offline --locked --release -j2 --features evm-trace --bin bank-xof
cargo test --offline --locked --release -j2 --features evm-trace --bin bank-xof -- --test-threads=2
d=$(mktemp -d)
python3 -B keccak_demo.py "$d/run"
cmp "$d/run/results.json" ../../../docs/notes/solana-bank-keccak.json
```

The results file contains all controls and packet hashes. Gas numbers can
change with the local compiler and fork. With the default feature set the
CLI rejects Keccak mode. The evm-bank feature alone enables proving and
verification without public replay export.
