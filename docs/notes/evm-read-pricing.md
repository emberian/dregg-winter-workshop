# Prove one path for insertion and publication

The [large Osaka fixture](../../dreggference/crates/dreggference-wire/tests/fixtures/solana-fill-evidence/large-fill.bin)
inserts leaf 255 and publishes count 256 in the next block. **One path of 16
Keccak-f permutations supplies both the exact frontier write and the published
root.** The vault evaluates 36 quad hashes. A separate check of the published
note evaluates another 32. In a proof covering both relations the consumer can
reuse the same 16 permutations if it binds its frontier bytes to the execution
reads. The current [consensus consumer](../../consensus/src/lib.rs) checks a
receipt witness independently. It does not run the vault.

Run `python3 -B docs/notes/evm-read-pricing.py` with Foundry `cast` on PATH.
The [offline replay](evm-read-pricing.py) follows both receipt trie paths from
each pinned header, including the direct parent where applicable. It takes the
commitment and root from the emitted logs. Replaying the [generator's ETH
prefill](../../dreggference/scripts/solana_fill_evidence.py) independently
reconstructs the occupied frontier slots. The comparison checks **every
135-byte hash input**, the slot and value written, the publication count and
the root. It also exercises a synthetic carry through level 16 and rejects
mutations to the frontier and expected root.

| Fixture prefix | Insert index | Occupied left siblings | Carries | Vault hashes | Vault + consumer | Shared path |
|---|---:|---:|---:|---:|---:|---:|
| default, v3 | 0 | 0 | 0 | 32 | 64 | 16 |
| five, v4, high | 5 | 2 | 0 | 32 | 64 | 16 |
| large | 255 | 12 | 4 | 36 | 68 | 16 |

## A rewrite with a fixed size

Let `d[l]` be base-four digit `l` of insertion index `i < 4^16`, least
significant first. Let `t` count trailing digits equal to 3, with `d[16] = 0`.
Define `H` as Keccak-256 of `DRGQN5K` followed by four 32-byte children.
Compute the public constants `z[0] = 0` and `z[l+1] = H(z[l], …, z[l])`
once, outside the witness. Starting at `p[0] = cm`, use the same equation at
every level.

```text
left[l] = storage[30 + 3*l .. 30 + 3*l + d[l])   (before insertion)
p[l+1]  = H(left[l] ++ [p[l]] ++ repeat(z[l], 3 - d[l]))
```

Return the frontier write `(30 + 3*t + d[t], p[t])`, next index `i+1` and
root `p[16]`. Keep the other effects of both calls.

* [Insertion](../../dreggference/lean/Dreggference/Evm/DreggFiVaultHelpers.lean#L306)
  consumes three stored siblings at each level below `t`, computing the first
  `t` path steps. The new index has zeros in those positions.
* [Commit](../../dreggference/lean/Dreggference/Evm/DreggFiVault.lean#L143)
  therefore carries `z[t]` into level `t`. Its digit there increases by one.
  The extra sibling read is exactly the just-written `p[t]`. This gives the
  equation above, and higher digits are unchanged. When `t = 16`, the
  full-tree branch loads slot 78 directly, which holds `p[16]`.
* [check_publication](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence.rs)
  uses the original index and exactly that recurrence. Require the consumer's
  entire sibling string to equal the concatenated `left` words. Equality
  of just the two final roots cannot justify replacing arbitrary sibling data.

Thus the unfactored counts for depth `D` are `2D+t` for the vault and `4D+t`
including the consumer. Hoisting the two explicit zero chains leaves `2D+t`
in the joint relation. Specializing the lower empty carries also leaves
only `D` hashes for the vault alone and `2D` jointly. Sharing the path
brings the joint count to `D` for **any** carry length. A compiler that
already propagates all these equalities can reach the same result.

## What the prover would store

Each quad input has 7 + 128 bytes. Ethereum padding puts `0x81` in the last
byte of one 136-byte rate block. The transparent
[KeccakSponge1BlockCo](../../dsig-v2/crates/dsig-slab/src/keccak.rs#L190)
accepts `Keccak24`, `msg_bytes = 135` and `domain_byte = 1`. One isolated
segment needs a power-of-two instance count and two
[2,048-bit boundary rows](../../dsig-v2/crates/dsig-keccak-gkr/src/layout.rs)
per instance. On the large fixture this gives the following table sizes.

| Plan | Live permutations | Padded slots | Boundary bytes |
|---|---:|---:|---:|
| Literal vault | 36 | 64 | 32,768 |
| Literal vault + consumer | 68 | 128 | 65,536 |
| Both, after all empty hashes are folded | 32 | 32 | 16,384 |
| One path | 16 | 16 | 8,192 |

The padding jump depends on packing. Multiple segments or a larger batch
change it. These are exact sizes for this layout, excluding wiring, other
hashes, prover scratch space and proof serialization. The built-in
[SemVM sponge](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L3753) takes
64-byte messages. A lowering needs the 135-byte slab directly or an in-place
permutation with constrained padding, capacity, input and output links.

## Conditions on a proof of execution

Use the rewrite on a successful insertion followed by a changed-count
publication of that last leaf. Prove the call order, the shared vault and
code, and preservation of the relevant storage between calls. Keep gas,
logs, root timestamp, count writes, revert behavior and authenticated
state transitions. At index 255 the twelve prior words still need binding
to the prestate. Forwarding the thirteenth read from the write to slot 42
does not remove the storage update proof. The fixture proves receipt
inclusion and supplies siblings, without a prestate proof for those slots.
This experiment checks a source-level transformation on recorded inputs.
It does not establish bytecode refinement, consensus, or end-to-end prover
time.
