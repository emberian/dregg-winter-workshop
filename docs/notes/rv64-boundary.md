# What does the RV64 caller authenticate?

A caller can now choose the starting RAM commitment before the guest runs.
Previously the prover chose both RAM roots internally. Checking that the
receipt repeated the first root consistently left the starting state up
to the prover.

## Prepare a request

1. Use [`commit_rv64_ram`](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1573-L1583)
   on the 16-word image. Retain the public root through a trusted channel.
   Give the prover the private state. Committing the same words again
   samples fresh blinding and yields a different root.
2. Derive the program digest from the requested ELF, portal ID and initial
   `a1` with [`rv64_elf_program_gpt_digest`](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1585-L1595).
   The standard layout fixes the other boot addresses. Put the initial
   `a0` in [`Rv64GptMmapInputs`](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1531-L1541)
   separately. Supply the expected theorem environment, goal and profile.
3. Pass those inputs to the [verifier](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1809-L1901).
   It checks `a0` against the public SemVM argument and compares the full
   initial root with the certificate and Twist chain. The settled root
   includes both compressed RAM commitments. The [ELF test](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1982-L2018)
   prepares the request before proving. Changing the expected starting
   root, `a0` or `a1` rejects the same valid certificate.

[`prove_umem_chain_from_states`](../../dsig-v2/crates/dsig-slab/src/twist.rs#L644-L691)
consumes each snapshot once and batches both neighbors' claims for
interior snapshots. If an opening fails the general-position check,
the caller must arrange fresh commitments. The ordinary
`prove_umem_chain` still retries automatically. A standalone receipt
consumes both private endpoint states. Its public post-root alone cannot
provide the opening state for a later turn.

## Which memory operations remain unlinked?

[Region 5](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L572-L641)
hashes a sequence seeded by the initial PC and `a0`. Each event absorbs
`(1, is_store, 8 × cell, full_word)`. The SemVM proof binds its final
digest. The [Twist verifier](../../dsig-v2/crates/dsig-slab/src/twist.rs#L695-L728)
checks a separate trace between the two committed memories. It receives
no event digest. For example, removing the reload after a store would
leave the final image unchanged.

The remaining proof obligation is a one-to-one match, in execution order,
between live guest events and a prefix of the 16 Twist cycles.

| Guest action | Required Twist relation |
| --- | --- |
| RAM load | Both addresses equal the selected in-range cell. The hinted full word equals `rv`, and `wv = rv`. |
| Full store | Both addresses equal the selected cell. The stored word equals `wv`. |
| Byte or 32-bit store | A read of the old word immediately precedes a store of the merged word at the same cell. |
| Mapped load | No RAM event. |
| Remaining cycles | No live event. Both addresses agree and `wv = rv`. |

The [shared-slab experiment](../foundations/semvm-cuts.md#where-rv64-can-actually-lose-an-opening)
would enforce this correspondence with bounded consecutive indices.
The current ELF bundle still uses five openings.

## Regression results

The 16-step ELF run on 15 December measured 982,408 bytes of proof
components, including 687,304 bytes of openings. The random paths vary
between runs. The caller checks change the statement without claiming
a reduction in these sizes. The three RV64 tests and the two-turn UMEM
test passed with the following commands from the repository root.

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p panzk-zkvm --lib -- rv64im_gpt::tests --nocapture --test-threads=1
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dsig-slab --test zk_twist -- umem --test-threads=1
```
