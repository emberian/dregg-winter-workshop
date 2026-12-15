# Local checkpoint anchor

Run `./check` for offline Foundry tests and a gas report with solc 0.8.30.
Set `PROOF_REPO_FIXTURE=/path/to/proof.bin ./check` to include the Rust
interoperability test. The wrapper stages the fixture under `test/` for
Foundry's scoped read permission and uses temporary build and cache directories.

Anyone can call `publish(bytes32)` with any digest. The first call stores one
flag and emits `Published`. Its block dates the publication. Repeated calls
leave the record intact. Independent branches can coexist. Clients choose
their checkpoints, obtain the data, and check the policy and proofs themselves.

`includes` checks that the checkpoint digest was published and that the
claim ID, receipt hash and data availability ID occupy the specified index
under its root. Only the supplied branch is checked. A positive result gives
no guarantee of data availability, theorem validity, or parent history.

## Binary fixture

Concatenate these fields without ABI padding. All fields are 32 bytes except
the two big-endian unsigned 64-bit integers. H is SHA-256 and each domain
prefix is a single byte.

```text
checkpointId | policy | parentsHash | count:u64 | indexRoot |
index:u64 | claimId | receiptSha256 | daId | siblings...

checkpointId = H(0x04 | policy | parentsHash | count:u64 | indexRoot)
leaf         = H(0x02 | claimId | receiptSha256 | daId)
node         = H(0x03 | left | right)
```

Supply siblings from leaf to root. Include a copy of the current hash
whenever the current node is the unpaired last node of a level.

## Permissionless merges under approved roots

`ApprovedUnion` is a separate consumer. Its constructor pins the policy,
registry and previously published release IDs that the consumer has already
audited. Publishing a digest alone cannot extend this set. Any caller can
submit the sorted union under the same policy. Each 96-byte entry has a
one-byte mask (left, right, or both). The contract recomputes both parent
IDs from the projected ordered rows and the two parent history digests.
It requires two approved, distinct, strictly smaller parents. It derives
and publishes the new ID and records approval. The work and calldata
grow linearly with catalog size. This cannot admit a new proof from scratch.

`PROOF_REPO_MERGE` names a separate fixture consisting of six 32-byte
fields (policy, left and right IDs, left and right history digests, expected
child ID) followed by the 97-byte rows. With both fixture variables set,
`./check` includes both interoperability tests. See
[the repository demonstration](../../docs/notes/proof-repository.md).
