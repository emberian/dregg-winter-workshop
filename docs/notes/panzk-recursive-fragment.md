# A recursive BLAKE3 chunk consumed as a bank fragment

15 December 2026 · [relation](../../panzk/research/bank/src/chunk_relation.rs)
· [driver](../../panzk/research/bank/recursive_demo.py)
· [batch union](panzk-reuse.md)

Two gaps have executable implementations now. A cold bank reader can
compose independently produced fragment batches. A producer can issue a
recursive chunk certificate, extend it with only its predecessor receipt
and next block witness, and deliver the final certificate as one of the
bank's imported fragment proofs.

This introduces a new certificate format. It does not recursively wrap
an existing SPO2 certificate or the entire final bank proof. Native Slab
and recursive chunk certificates meet at the same typed offset, byte
length and CV ports. The bank verifier checks the selected certificates
before admitting those ports.

## Relation and recursive boundary

One application step performs all seven BLAKE3 compression rounds on a
64-byte witness block. Packed 32-bit addition has two word constraints
and an explicit carry. Input and output CVs are packed into four words.
The recursive state is TurboSHAKE12 over CV, chunk counter, one-hot phase,
a fixed domain and zero. Both hashes are registered HashPorts in the
existing Sheetpan transition. They are constrained by its Keccak relation.

The initial state pins the standard IV, requested chunk counter and
phase one. Every application doubles phase. The input phase must fit in
16 bits. Bit zero selects CHUNK_START; bit 15 selects CHUNK_END. The
compression length is always 64. The final chunk decision requires
exactly 16 steps and the independently expected CV. A separate diagnostic
verify-prefix command checks intermediate states and never admits them
as full chunks in the bank reader.

The application uses 1183 words, 1170 rows and two hashes. It fits one
4096-word lane of the existing recursive key. The parent verifier checks
key, genesis, count and previous state. append_receipt only decodes its
predecessor before constructing the witness. A producer's successful
return is not an admission decision.

## Actual replay

The test input is the Run10 SlotHistory interior chunk at byte offset
1024 in the account encoding. It is zero-filled. Sixteen separate Rust
prover processes produced successive receipts. The last CV matched the
independent native blake3 library's finalize_non_root value at the same
offset. No native predecessor check was used as proof authority.

The final receipt was 525032 B, SHA256
09a4f3ae3102670cda0e697b0662f0659f01bb4c3daeaf53c4e6ad9d58c878a0.
A fresh receiver given only that proof, offset and expected CV accepted.
The complete chunk check took about 186–285 ms in observed fresh runs,
including key reconstruction. A wrapper with three refusal controls
peaked at 19108 KiB. The 16-step producer sequence took 592.92 s under
concurrent hbox load with two threads, peaking at 1208184 KiB.

A separate issuer directory held only receipt 14, its public CV and the
last 64-byte witness block. Its new process reproduced the terminal proof
byte for byte in 37.72 s at 1206160 KiB. No earlier witness or full input
was in that directory.

An altered predecessor produced a complete 528744-byte child. A fresh
prefix verifier rejected it at Unified InnerFinal. A count of 15, another
offset and another expected CV were refused by the complete-chunk check.
Native differentials cover all compression phases over several counters;
word constraints and hash-port registration are identical for zero and
nonzero witnesses. This is not a full second 16-step nonzero performance
measurement.

## The memory obstruction and its fix

The original recursive prover materialized one field weight per bit.
For its 2^28-bit table that allocation alone is 10 GiB. The first step
hit an 8 GiB cap. A 16 GiB diagnostic run completed in 11.95 s with
11477612 KiB peak RSS.

The new WeightSink accumulates a 64×64 cross matrix before the first six
inner rounds. The same deterministic prefix runs again on a cloned
transcript, specializing its additions directly to one field per word.
Its returned prefix proof must equal the first one. Existing slice
callers preserve the original path, including binary joins. Scalar,
Frobenius-block, prior-equality and full unified-prefix differentials
all matched dense messages, values and subsequent challenges.

The first streamed receipt was byte-identical, still 526152 B. It took
18.58 s and 1203292 KiB peak RSS under a 2 GiB cap. This trades a repeated
prefix and more XOR work for bounded memory. The verifier and key did
not change. Eleven scoped Sheetpan tests passed, including FFT, ring
Frobenius, transcript and prior-claim composition. The bank relation's
feature-enabled tests also passed.

## Importing into the bank decision

The recursive certificate replaced exactly one port of the earlier
native ten-port batch. The remaining nine ports were independently
proved in a 339932-byte native certificate. The cold bundle contains the following proof and descriptor material.

| Part | Bytes |
|---|---:|
| Recursive proof | 525032 |
| Recursive descriptor | 143 |
| Other nine ports proof | 339932 |
| Other ports descriptor | 926 |
| Bundle index | 135 |
| Total | 866168 |

Both pre-existing bank proofs consumed this bundle without regeneration.
All three outcome records and roots matched the native-certificate
control. This is a correctness experiment, not a size improvement.
These particular subtrees are known zeros and can be evaluated directly
at much lower cost. Solana's deterministic specialization is the better
fixture-specific path.

The native subtree certificates use Qrom128. The recursive transition
uses Classical128 with 20 work bits. A Qrom128-only reader rejects the
recursive format. The receiver must select classical-reuse or
classical-cached explicitly. Mixed retained state records Classical128;
the default cached reader refuses to restore it. This prevents an
implicit security downgrade. The remaining local finality, deployment,
LtHash and transparency assumptions remain unchanged.

## Reproduce

Use the private hbox build lane, the cached Rust dependencies and the
existing public Consensus fixture. From panzk/research/bank, choose a new
output directory. The recursive feature is optional.

    export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=2G
    swarm-build cargo build --release --locked --offline -j2 --features recursive --bins
    swarm-build cargo test --release --locked --offline -j2 --features recursive --bins
    swarm-build python3 -B recursive_demo.py produce /tmp/chunk-run
    swarm-build python3 -B recursive_demo.py receive /tmp/chunk-run
    swarm-build python3 -B recursive_demo.py ancestry /tmp/chunk-run
    swarm-build python3 -B recursive_demo.py mixed /tmp/chunk-run --banks /tmp/reuse-example

The banks directory is produced by reuse_demo.py. Each action accepts
--cert for the local fast-certificate executable. The receiver action
opens only claim.json and final.ssp. Producer scratch is unnecessary for
acceptance; ancestry uses it deliberately to construct the negative case.

The next architectural decision is economic. Recursive chunk issuance
removes old witness dependence, but costs far more than the native batch
on this workload. It should be selected for a caller who actually needs
continued recursive production. The bank receipt itself remains a Slab
proof whose imported certificates are checked by its reader.
