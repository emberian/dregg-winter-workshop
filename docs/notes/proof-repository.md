# A forkable repository of mathematical certificates

The [local repository](../../panzk/crates/panzk-zkvm/examples/proof_repository.rs)
separates the interface that a consuming project needs from the proof
that a contributor happened to produce. The test runs in independent
processes on local files. No external service, live transaction or token
is involved.

## Four identities

1. A theorem ID binds the closed theorem domain, pinned verifier book,
   theory or environment root, and requested goal. Changing a library
   assumption changes the interface. The current model requires exact
   agreement, without automatically lifting across different theories.
2. A permit adds the proof profile and exact public capacity class.
   The sorted permit set defines the local admission policy. Anyone can
   propose a receipt. Consumers choose their own trusted list. The demo
   gets permit IDs from their independently verified public fixtures.
   It never approves a self-described theorem merely by decoding a receipt.
3. Each realization has its own SHA-256 of the complete receipt and a
   separate availability manifest ID. Equivalent derivations can coexist.
   A checkout can select a different realization without changing the
   theorem ID. This implementation tries canonical digest order.
4. A release binds policy, sorted parent IDs, entry count and a Merkle
   root of the sorted set of (theorem, receipt, DA manifest) triples.
   Empty releases, duplicate parents and merges with no growth are refused.
   The commitment format is [specified with the Solidity code](../../panzk/repository/README.md).

History edges describe how to **publish** packages. Proof dependencies
describe what a proposition **assumes**. The two graphs have different
semantics. A merge cannot justify a missing premise. The [linker](math-linker.md)
uses the repository as a supplier of verified inputs, then separately
checks the inference. A linked result requiring its parents must travel
with its recipe and dependencies. It cannot be admitted as a closed
theorem under the original library merely by changing its root.

## What ran locally

The test built a common Lean release, forked it to two directories,
added a single HOL theorem on one branch and an eight-conclusion HOL
theorem on the other. Reversing merge order produced the same ID.
A second proof of the eight-conclusion theorem added a fourth artifact.
The artifacts come from [the search](math-certificates.md) and
[the sharing experiment](math-sharing.md). They inherit the trust
assumptions of those examples. Policy is fixed over a release history.

| Quantity | Bytes |
|---|---:|
| Four original receipts, three distinct theorem IDs | 2,316,688 |
| Five release snapshots combined | 1,317 |
| Four DA manifests combined | 1,192 |
| One of four encoded storage groups | 1,835,008 |
| All four storage groups | 7,340,032 |
| Local ZODA sample payloads across all four proofs | 8,919,616 |
| Release ID | 32 |
| Membership fixture including header, entry and two siblings | 304 |
| Three-entry merge fixture including test metadata | 483 |

Each receipt is zero-padded and encoded with the existing
[Tensor ZODA](../../dsig-v2/crates/dsig-binfield/src/zoda.rs) at Das80.
The [adapter](../../panzk/crates/panzk-zkvm/examples/repository/da.rs)
splits 32 encoded rows into four groups of eight. A reader authenticates
the manifest and groups, decodes from 16 rows, checks padding, re-encodes,
compares the full manifest, checks the receipt digest and verifies the
theorem. A fresh checkout using only groups 2 and 3 recovered all four
receipts byte for byte. One group failed. The unit test exercises all 16
subsets with missing and corrupted data. Withholding another group of
the first eight-goal proof prevented a complete audit. Resolving just
that theorem still succeeded via the other proof.

The 16-row shape makes interpolation inexpensive and local sampling
expensive. The sample payload exceeds the stored receipt size here.
Sampling is a local encoding control, not evidence of independent network
custody, censorship resistance, continuing retention or consensus DA.
Only the X row groups are stored. The example regenerates the full state
to exercise sampling. Independent custodians, retrieval incentives, expiry
and repair remain deployment work.

## What a chain can decide

[ProofAnchor](../../panzk/repository/src/ProofAnchor.sol) permits publication
of any digest. A positive membership answer means the entry occurs at that
index of a published release under the supplied header. Neither publication
nor membership proves theorem validity. Fresh publication of a full-width
digest measured 45,348 gas in the local Forge report. A 32-byte ID costs
36 bytes of ABI calldata for publish. It cannot reconstruct the archive.

[ApprovedUnion](../../panzk/repository/src/ApprovedUnion.sol) permits a
third party to combine two independently admitted parents. It reconstructs
both catalogs from a strictly sorted union and a two-bit origin mask per
entry stored in one byte. The three-entry witness carries 291 bytes of
records plus two history digests. The successful internal merge call,
including publication, measured 64,508 gas in a local Forge trace.
This is a warm test call, excluding transaction overhead, constructor
and previous admissions. The merge computed the exact Rust child ID.
It refused an altered proof digest, altered mask, omitted or repeated row
and changed history. Both odd and even release membership fixtures passed.
These measurements concern small snapshots. Full union verification is
linear, and the host stores a complete index per revision.

[The Lean model](../../panzk/lean/PanZk/Bushel/ProofRepository.lean) proves
that the two projections cover exactly the union and that every entry
in an approved release is admitted unless the commitment opens to two
different catalogs. It abstracts serialization and hashing. It is not a
refinement proof of Rust or Solidity.

The [portal demonstration](../../panzk/crates/panzk-zkvm/examples/repository/portal.rs)
binds the release ID in an Anchorcall, tests refusal of a changed frame
and consumes one Powercall per theorem, independent of the selected
proof. Its verification callback represents a completed local audit.
No funds move. Single-use applies within this host instance. This does
not implement a remote Lair policy proof, persistent settlement or
a chain-side verifier for new .zolean receipts.

A permissionless **new** theorem admission still needs one of a direct
verifier, a proven recursive adapter checking the full source verifier,
or an explicitly trusted or challenge-based admission mechanism. The
current [DAG frontier](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) checks
each supplied node. The [recursive word transition](general-induction.md)
does not establish this full hiding theorem relation. Neither can turn
a catalog hash into a proof of validity by itself.

## Reproduce

With the four public receipt files from the examples, run locally from
the workshop root. Supply a fresh directory for the retained checkout.

```sh
export DSIG_THREADS=2
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --features lean-native \
  --example proof_repository --example hol_library --example math_census --example hol_linker
cargo test --offline --locked -j2 -p panzk-zkvm --features lean-native --example proof_repository
scripts/check-proof-repository "$RECEIPTS" --output "$WORK"
```

The [driver](../../scripts/check-proof-repository) accepts the filenames
`one-add-one.zolean`, `prime-2026.zolean`, `shared-eight.zolean` and
`bundle-search.zolean`. The first two come from the individual searches.
Use the ordered eight-item example once with `--save` and once with
`--search --save` for the other two. Releases differ when fresh proof
randomness changes the receipt hash. No unique global head is assumed.

For the CLI, use `proof_repository DIR POLICY COMMAND ...` from the
built examples directory. `add RECEIPT [PARENT]` checks only the new
contribution. `merge LEFT RIGHT` combines snapshots. These commands
create candidates. `advance NEW TRUSTED_PARENT [TRUSTED_PARENT]`
checks parent pins and exact inclusion and verifies the new artifact,
if any. It assumes the caller previously admitted those exact parents.
`audit HEAD [OUTPUT_DIR]` checks the full history and every distinct
artifact, including local DAS. `resolve HEAD CLAIM_ID OUTPUT` verifies one
available realization under the supplied snapshot. `open HEAD INDEX PATH`
emits the membership fixture. `anchor HEAD` runs the scoped local portal
demonstration. This is an offline example with bounded local files, no
network daemon, identity registry, rewards, fork choice or package deletion.
