# From a finalized bank to a records root, 27 December 2026

The released order gate still needs an authority for its records. An Alpenglow
certificate authenticates a bank hash. The root of a batch is computed from
particular new account images in that bank. The proof of one statement must
end where the other starts. The [order guide](../guide/ethereum-orders.md)
distinguishes the existing record-only escrow from the optional epoch window.
No deployed gate supplies that window. New token escrows can also use an explicit
one-hour settlement period with the authority-backed gate.

## Four cost checks

**1. Sending the bank program to J128.** The current verifier takes a WPRG
matrix in its front stage. Encoding the flat Step and Join of the bank fold
with the same encoder gives these sizes. The gas column counts only the
transaction base and the matrix's EIP-7623 floor, omitting all other bytes
and execution.

| Program | Words | Rows | Public words | Matrix B | Nonzero B | Gas floor |
|---|---:|---:|---:|---:|---:|---:|
| Step | 52,464 | 51,112 | 2,588 | 3,376,990 | 1,164,150 | 68,715,400 |
| Join | 72,365 | 72,747 | 3,882 | 7,204,636 | 3,295,689 | 170,938,030 |

The fixed J128 verifier accepts at most 16,384 words, 16,384 rows and 64
public words. Two extra rounds alone would still leave the calldata and
public word limits. The smaller recorded transparent child, static_reads,
has 317 duplex calls. Even its 76 opening calls at 12 rounds of 25 chi rows
consume 22,800 rows with the current gadgets. Storing the key in code does
not reduce the work of the circuit.

**2. Checking the changes on Ethereum.** An experimental receiver checked
each change's BLAKE3 opening and all 1,024 lattice coordinates, committing
the running state at a transaction boundary. It checked live outcome
post-images in full. Its terminal J128 statement used the digest of the
slot, parent hash, child hash, vault address and records root. This proof
covers the final binding. The preceding account work is paid for separately.

Private Osaka Anvil 1.7.1, three test voters signing a new BlockId, two
changed keys, 58,320 bytes of immutable matrix in three code contracts and a
71,922-byte proof. These are separate transaction receipts. The two
finalization branches were run on alternative snapshots, as were refund
and payment. A copy of the deployed gate runtime occupied the fixed address
in the test escrow.

| Transaction | Gas | Input B |
|---|---:|---:|
| Fast certificate | 310,175 | 4,266 |
| Two rounds | 474,194 | 4,266 |
| Apply two changes | 909,747 | 3,780 |
| Open bank | 112,140 | 2,532 |
| Stage proof | 12,346,402 | 2,724 |
| Admit anchor | 11,262,933 | 71,812 |
| Open leaf | 60,626 | 612 |
| Settle | 70,868 | 610 |
| Refund by clock | 38,680 | 394 |

A separate synthetic control matched the [recorded slot](solana-keep-up.md)
in counts, with 1,337 changes, 2,655 images and 19,094,722 bytes before
compression. The extra images were 7,200 bytes long. Opening the last two
chunks and two left peaks and applying the changes took 224 transactions,
4,158,048 calldata bytes and **1,945,808,839 gas** in total. The largest
call used 8,797,376 gas. The vector after every batch matched BLAKE3 on the
full images. This measures applying changes alone. There was no historical
certificate for that synthetic bank.

**3. Checking a last proof directly.** The [last proof](last-proof.md)
uses SHA-256 for its outer trees and transcript. A Jaune benchmark measured
826 gas for a degree-six extension product with fixed memory offsets and
201 for a warm SHA-256 call on a prepared 64-byte message. The plan18
program with columns has 6,713 extension products, 3,862 sums, up to
77,397 base products, 3,325 hashes before merges and at most 2,101 merge
hashes. With cuts after query rounds zero and one, the estimate is 6.54M,
2.92M and 9.89M gas. That is **19.35M estimated**, including framing,
carried state and allowances for canonical decoding and dispatch. It is
not a measurement of a complete EVM verifier. The bank needs a different
circuit commitment from the custody example.

**4. Proving the bank off chain.** Directly transcribing all 1,598,897
cycle weight tape operations measured in 557ecef59f at one row each would
take a table with at least 21 variables. The existing fold also needs a
record accumulator to identify selected post-images before closing.

An alternative state book could carry the running address, count, vector,
records frontier and vault marker. On the synthetic control, opening suffixes
takes 135,352 compressions, including XOF output. At 800 rows per compression
and 256 packed additions per side, this subtotal is 108,961,280 rows.
At the archived open room's 2²¹ words, even using every word for fresh
compression output requires 52 children. At the prior 18 seconds per
two-child fold (099f4ca825) that projects to 918 seconds of work on one
prover before the children, root and last proof. This is a capacity estimate.
A tree with enough provers has six levels. No bank-specific room has been
timed on a 16-core host.

## When to revisit

Useful measurements would include a BLAKE3 coprocessor for room proofs,
a parallel 52-leaf GPU run with dsig-vulkan, or an EVM last-proof verifier.
A Solana sysvar providing authenticated account inclusion would change the
opening itself if it became available. Reprice a bank-specific shape
before choosing a settlement window. Its close must check the entire sorted
table across chunk boundaries, both vector openings, the selected new images
and the final padded records tree. The ledger's current fold accepts its
own descriptor list and batch statement. A bank needs its own registration.
