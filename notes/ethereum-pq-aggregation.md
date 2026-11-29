# Post-quantum signature aggregation for Ethereum: dsig-v2 against leanVM

Status: 2026-11-29. Short version: on the statement Ethereum's own stack aggregates, dsig-v2
loses to leanVM on every performance axis measured here: proving time by about 35 to 38 times,
proof size by 5.6 to 7.1, verification time by about 20 to 36, and cost on chain by about 220.
What it has in exchange is a stronger soundness target that this statement cannot use. The rest of this note is the evidence, what
is measured and what is modelled, two things that were fixed along the way, and what would have
to change.

## What is compared

**The reference.** leanEthereum/leanVM at commit `17cb5cc6` (2026-11-28; the repository that
used to be called leanMultisig), with leanSig, leanSpec, leanBench and leanPCS read for context.
The stack changed generation during 2026. leanSig, leanSpec and leanBench still describe a
KoalaBear/Poseidon pipeline; current leanVM is a binary-field zkVM (GF(2^128), Keccak-256 for
hashing, Merkle trees and Fiat-Shamir, WHIR in the Johnson regime, 125-bit ROM soundness) that
aggregates **leanXMSS**, a Keccak-256 signature. Everything below is against current leanVM.

**The statement.** A sorted, duplicate-free list of claims `(public key, message)`, each backed
by a leanXMSS signature the verifier never sees. This is leanVM's own claim list. The signature
is identical on both sides, byte for byte:

| leanXMSS | |
| --- | --- |
| structure | two layers of height-16 XMSS over WOTS+C: `2^32` signatures a key |
| one-time signature | `w = 2`, 58 chains, target sum 106, six digest digits ground to zero |
| hash | `Trunc_16(Keccak-256(P ‖ A ‖ M))`, 16-byte public parameter and address |
| sizes | public key 32 bytes, signature 2404 bytes |
| verification | 186 `Keccak-f[1600]` permutations, always |
| security | 127 bits classical, proved in Lean (ROM, one key); about 64 quantum, conjectured |

dsig-v2 did not have this statement. Its own `xmss` is one height-8 tree (256 signatures a key,
82 permutations) and says nothing about a validator key that must last years. So this work
added `dsig_agg::leanxmss`: a leanXMSS verifier that agrees with all 40 of EthLib's `verify`
vectors, and an aggregate over leanVM's claim list (one committed 24-round Keccak-GKR over all
`186 n` permutations, plus the wiring sumcheck that ties them into the stated verifications).

**Same inputs.** `bench/eth-h2h` signs with leanVM's own `lean_xmss` crate, on the schedule of
leanVM's own aggregation benchmark (32 keys, signer `i` is key `i mod 32` on round `i / 32`'s
message), and writes one signer file. dsig-agg (`eth-h2h`) and leanVM's aggregator
(`eth-h2h-ref`, experimental prover, leanVM's allocator and release profile) both prove from
that file. 1400 signatures is leanVM's headline size and also what fills dsig's table: 260,400
permutations pad to `2^18`.

**Where the two differ, exactly.**

| | dsig-agg | leanVM |
| --- | --- | --- |
| proof system | direct GKR for Keccak + wiring sumcheck, no VM | zkVM running a guest program (which calls a Keccak GKR) |
| challenge field | GF(2^320) = GF(2^64)^5 | GF(2^128) = GF(2^64)^2 (same GF(2^64)) |
| commitment | BaseFold over additive Reed-Solomon, rate 1/4, **unique decoding** | WHIR, rate 1/4 here, **Johnson list decoding** |
| commitment hash | TurboSHAKE256 (12 rounds), 400-bit digests | Keccak-256, 256-bit digests |
| soundness target | 128 bits in the QROM at `2^64` queries; or "classical 128" = error `2^-128` after `2^64` queries | 125 bits ROM: each round's error at most `2^-125`. Its README also says 62-bit QROM; its formal statement lists quantum security as not proved |
| per-signature public data | 36-byte hint in the proof (leaf index, two digests) | none |
| verifier work in `n` | linear: lays out `186 n` hash calls and does field work for each | hashes the `64 n`-byte claim list; the rest is polylogarithmic |
| zero knowledge | no (and the hints reveal leaf indices) | no |
| recursion | none | 2-to-1 and 16-to-1 implemented (0.13 s for 2-to-1 per its README) |
| formal verification | the leanXMSS call layout added here is tested, not proved | Lean 4: knowledge soundness, completeness, one aggregation node, leanXMSS unforgeability (recursion across levels and the Rust-to-spec link are not) |

The accounting of the two "128-bit" claims differs. leanVM's 125 bits bounds each round's error.
dsig's classical target asks for `2^-128` *after* a `2^64`-query adversary, which is 192 bits a
round, and its QROM target for 264. So dsig spends 284 or 390 commitment queries where a
125-bit-a-round accounting at the same rate and decoding radius would spend about 185.

## Measured: prover, proof, verifier

All of this is one machine per row group, both systems run back to back on the same signer file.

### 32-vCPU build box (AMD EPYC-Milan, 16 cores / 32 threads, 122 GB, Linux, rustc 1.99.1)

`bench/run-eth-h2h.sh WORKDIR 1400 "32 8" 3`: both sides built with `-C target-cpu=native`, one
signer file, 1400 leanXMSS signatures, median of three proving runs, each verifier its own
process. dsig-v2 at `6e8d3fa` (before the verifier fix below), leanVM at `17cb5cc6`. The run's
output is in `notes/data/eth-h2h-1400-build-box.txt`.

| | dsig-agg, QROM-128 | dsig-agg, classical-128 | leanVM, rate 1/4 |
| --- | --- | --- | --- |
| proving time, 32 threads | **43.5 s** | 44.8 s | **1.16 s** (1.20 s in its own `leanvm-bench`) |
| proving time, 8 threads | 70.8 s | 70.5 s | 2.03 s (2.08 s) |
| signatures / s, 32 threads | 32 | 31 | 1,211 |
| prover peak memory | 7.5 GiB | 7.5 GiB | 3.4 GiB (3.3 GiB) |
| proof size | **1438.0 KiB** | **1131.8 KiB** | **203.6 KiB** |
| of which opening / GKR / hints / wiring | 1306.8 / 78.8 / 49.2 / 3.2 | 1000.6 / 78.8 / 49.2 / 3.2 | — |
| statement (claim list) | 87.5 KiB | 87.5 KiB | 87.5 KiB |
| verification time | 491 to 513 ms, the same on 1, 8 or 32 threads | 497 to 512 ms | 12.5 to 14.0 ms (11.5 ms in `leanvm-bench`) |
| verifier process peak memory | 174 MiB | 174 MiB | 244 MiB, including compiling the guest (0.86 s, once per process) |

Two caveats on this run. The box is shared and its build wrapper may restrict a job to 16 of the
32 hardware threads; the log does not record the affinity, so "32 threads" is the thread count
asked for, the same for both sides. And it ran the commit before the verifier fix: dsig's
verification time on this box with the fix has not been measured (on the laptop below the fix
takes it from 390 to 213 ms). leanVM's README reports 0.70 s, 203.6 KiB and 5.4 ms for the same
workload on an idle 16-core M4 Max; the proof size here matches it exactly.

### 12-core Apple-silicon laptop, 3 threads, under other load — indicative only

Used for the before-and-after of the fixes and for the operation counts, which do not depend on
the machine. One run each:

| | dsig-agg, QROM-128 | dsig-agg, classical-128 | leanVM, rate 1/4 |
| --- | --- | --- | --- |
| proving time | 103.4 s | 109.7 s | 4.67 s |
| verification, one thread | 390 ms before the fix, 213 ms after | 216 ms after | 9.1 ms |
| verifier process peak memory | 283 MiB before, 202 MiB after | — | 235 MiB |

Reading the table:

- **Prover: dsig is 38 times slower at 32 threads and 35 times at 8**, and uses 2.2 times the
  memory. It also scales worse: four times the threads buy 1.6 times the speed. The GKR's
  sumchecks run in GF(2^320), where a multiplication is fifteen carryless products against
  three in GF(2^128), and dsig proves all 24 rounds of every permutation directly. leanVM's
  Keccak prover commits a state every 12 rounds and packs with RMFE (its README reports 869 K
  permutations a second on 16 cores; dsig does 6 K a second here).
- **Proof: dsig is 7.1 times larger at its default target and 5.6 times at the classical one.**
  Nine tenths of it is the commitment opening: 390 (or 284) queries, each opening six Merkle
  trees with 50-byte digests, the later trees carrying 40-byte field elements.
- **Verifier: dsig is about 36 times slower on the build box before the fix** (43 times on the
  laptop before it, 23 times after), it does not use more than one thread, and its work grows
  with the number of signatures.
- **Verifier memory is the one axis dsig leads**, 174 MiB against 244 MiB, and only because
  leanVM's process compiles its guest program first.

## On chain

Neither proof can be verified by a contract on today's L1. They fail by very different margins,
and only one of them has a way out.

### Unit costs, measured

`evm/` implements the primitives in Yul and measures them in a local EVM (`forge test -vv`),
against known answers from the Rust verifier (and, for GF(2^128), the MULFIELD draft's own test
cases). The EVM has no carryless multiplication and its KECCAK256 opcode is the 24-round sponge,
so dsig's field and dsig's hash both have to be bytecode:

| operation | gas |
| --- | --- |
| GF(2^320) multiplication (dsig's challenge field) | 17,667 |
| GF(2^128) multiplication (leanVM's field) | 2,249 |
| GF(2^64) multiplication | 757 |
| one TurboSHAKE256 Merkle node (one Keccak-p[1600,12]) | 89,407 |
| one KECCAK256 Merkle node, the opcode | 75 |

The field code holds one coefficient per nibble so that an integer `MUL` yields a carryless
product; the permutation is a compact loop over lanes in memory. Hand-unrolling would save a
constant factor (perhaps two). Nothing below depends on a factor of two.

### Operation counts, measured

One verification of a 1400-signature aggregate, counted inside the real verifiers (`eth-h2h ops`
with the `opcount` feature; `bench/leanvm-verifier-opcount.patch` for leanVM):

| | dsig-agg, QROM-128 | dsig-agg, classical-128 | leanVM |
| --- | --- | --- | --- |
| extension-field multiplications | 7,176,067 in GF(2^320) | 7,172,127 | 99,264 in GF(2^128) (incl. squarings and table products) |
| extension × GF(2^64) | 1,088 | 1,088 | 145,858 |
| GF(2^64) multiplications | 2,400 | 2,400 | 18,029 |
| hash permutations | 181,330 TurboSHAKE256 | 176,012 | 9,257 inside 8,383 Keccak-256 calls (676 KB hashed) + 1,008 raw Keccak-f in the transcript |
| proof bytes | 1,472,516 | 1,158,952 | 208,486 |

dsig's seven million multiplications are the linear verifier: about 27 for each of the 262,144
committed permutations.

### The model

`gas = calldata + Σ count × unit gas` (`bench/gas_model.py`). Control flow, memory and decoding
are left out, so each total is a lower bound for that verifier as specified.

| verifier, 1400 signatures | gas | against the 16.7 M per-transaction cap (EIP-7825) |
| --- | --- | --- |
| dsig-agg, QROM-128, today's EVM | **143,021,132,983** | 8,525 × |
| dsig-agg, classical-128, today's EVM | 142,471,055,869 | 8,492 × |
| leanVM, as specified, today's EVM | **641,730,605** | 38 × |
| leanVM, as specified, with the proposed `MULFIELD` opcode (10 gas) | 186,640,414 | 11 × |
| leanVM, `MULFIELD` and a transcript respecified over `KECCAK256` (hypothetical) | 6,468,478 | 0.4 × |

- dsig: 127 G of the 143 G is field multiplication, 16 G is TurboSHAKE. Calldata alone is 23.5 M
  gas at 16 a byte (58.6 M at the EIP-7623 floor), so **the proof does not fit in one
  transaction even before any of it is checked**.
- leanVM as specified: its Merkle hashing is nearly free on the EVM (0.4 M), but GF(2^128) in
  bytecode costs 458 M and the transcript, a duplex sponge on raw Keccak-f that the opcode
  cannot compute, 180 M.
- The last row is not a leanVM configuration; it shows what the count would cost if both
  obstacles were removed. Its calldata is 3.3 M (8.3 M at the floor price). It lands at 6.5 M,
  which is the scale of the "a single PQ STARK proof would cost about 6.4 M gas" figure that
  motivated this comparison. That figure itself appears in none of the five reference
  repositories.

**What the reference stack actually proposes** is not to verify this proof in a contract.
leanPCS's EIP draft has transactions declare polynomial-commitment claims that the block proves
in aggregate, with contracts running only the interactive-oracle part using `MULFIELD`. Its
table gives, for "leanVM verification (here 128 leanXMSS signatures)": 577 bytes of calldata and
63,328 gas in total. Those are the draft's numbers on a GF(2^192) prototype; they were not
reproduced here. dsig-v2 has no counterpart: no recursion, a challenge field no proposed opcode
serves, and a verifier that is linear in the signatures.

## Where dsig wins, where it loses

Loses, measured:

- proving time, 35 to 38 ×, and prover memory, 2.2 ×;
- proof size, 7.1 × at its default target, 5.6 × at the classical one;
- verification time, about 36 × as measured on the build box, about 23 × with the fix (laptop),
  and linear in the signature count where leanVM's is not;
- on-chain cost, about 220 × as specified, and unbounded against the route leanVM proposes;
- recursion: leanVM aggregates aggregates, dsig-agg cannot, and Ethereum's design needs it
  (subnet aggregates folded per slot).

Wins, or does not lose:

- **soundness target**: 128 bits against a quantum adversary with `2^64` queries, in the unique
  decoding regime, with 400-bit commitments. leanVM's quantum figure is unproved by its own
  account. But the statement is "these leanXMSS signatures verify", and leanXMSS itself is 127
  bits classical and about 64 quantum by conjecture. The proof system's extra margin sits on top
  of a weaker signature, so for this statement it buys nothing end to end;
- **verifier memory**: 174 MiB against 244 MiB;
- **no VM**: no guest program, bytecode commitment or compiler in the trusted base. leanVM
  answers that with machine-checked proofs, which is the stronger position today.

There is no axis here on which dsig-agg is the better Ethereum aggregator.

## Fixed along the way (measured before and after)

1. **Verifier time and memory.** Profiling the 1400-signature verification showed most of it in
   SipHash: the wiring layout merged lane families by using each family's whole member list (6.5
   million entries in all) as a hash-map key. Families are now tabled by lane and byte mask and
   merged by fingerprint and comparison. Same machine, one thread, same proof: **390 ms → 213 ms**
   and **283 MiB → 202 MiB**. The family order is unchanged, so proofs are byte-identical before
   and after (checked on a 40-signature proof).
2. **A classical target for the aggregate.** The opening's soundness target is now a parameter.
   At the classical-128 target the 1400-signature proof is **1438.0 → 1131.8 KiB** (−21 %), with
   no change in proving time. A proof made for one target is rejected at the other.
3. **Commitment shape, measured but not changed.** `binpcs_sweep` runs the opening over every
   rate and folding arity it admits. At `2^22` bits the default (rate 1/4, arity 8) gives 417
   KiB at QROM-128; the best shape (rate 1/4, arity 64) gives 378 KiB, about 10 % less. That is
   too little to change the picture and the ranking moves with the table size, so the default
   stays until the sweep is run at the real size (`2^30` bits; requested on the build box, not
   yet back).

## What would change the picture

In order of how much each would move, and none of them is small:

1. **A GF(2^128) challenge field at a 125-bit-a-round classical target.** It is the same
   GF(2^64) underneath. Multiplications get about five times cheaper (three carryless products
   instead of fifteen), every opened field element shrinks from 40 bytes to 16, and the query
   count falls from 390 to about 185. That is leanVM's choice, and it means giving up the QROM
   target, which this statement cannot use anyway.
2. **Keccak-256 with 32-byte digests for the commitment** at that target: Merkle paths shrink by
   a third and each node costs 75 gas on the EVM instead of 89,407.
3. **List decoding.** At rate 1/4 the Johnson radius gives 1 bit a query against 0.68 in unique
   decoding. It needs a soundness analysis this code base does not have; it is not a parameter.
4. **A sublinear verifier.** The wiring verifier evaluates a public, layout-dependent polynomial
   in time linear in the permutations. Committing to the layout, or proving its evaluation,
   would remove both the seven million multiplications and the per-signature hints.
5. **Recursion, or a block-level opening like leanPCS's**, without which nothing here reaches
   the chain at any field size.
6. **A faster Keccak prover**: committing intermediate states and packing, as leanVM's does.

Items 1 to 3 and 6 together are, roughly, leanVM's design. That is the honest reading: on this
workload the reference made the better engineering choices, and dsig's distinguishing choices
(GF(2^320), unique decoding, 400-bit TurboSHAKE commitments) pay for a quantum margin the
signature underneath does not have.

## Still open

- The build-box run predates the verifier fix, and its thread affinity is not recorded. A rerun
  at the current commit, with the commitment-shape sweep at `2^30` bits, is requested and not
  yet back.
- leanVM's verification was costed as specified. No EVM verifier was built for either side; the
  on-chain numbers are measured unit costs times measured counts.
- The leanPCS route (63,328 gas) is quoted from its draft, not reproduced.
- The leanXMSS call layout in `dsig_agg::leanxmss` is checked by EthLib's vectors, by agreement
  with the reference verifier on mutated signatures, and by forgery tests; it is not connected
  to a machine-checked statement.
- Nothing was done about the prover gap, which is the largest one.

## Reproducing

```
# both sides, one machine, one signer file (builds two crates and clones leanVM for its own bench)
bench/run-eth-h2h.sh WORKDIR 1400 "32 8" 3

# pieces
cd bench/eth-h2h
cargo run --release -- signers 1400 signers.bin
DSIG_TARGET=qrom128 cargo run --release -- prove signers.bin 1400 3 proof.bin
cargo run --release -- verify proof.bin 7
cargo run --release -- differential signers.bin 4000
cargo run --release --features opcount --target-dir target-opcount -- ops proof.bin
cd ../eth-h2h-ref            # README: the counter patch for leanVM's verifier
cargo run --release -- prove signers.bin 1400 2 3 0 ref-proof.bin
cargo run --release -- verify ref-proof.bin 7

cd evm && forge test -vv     # unit gas
python3 bench/gas_model.py   # the table above
cargo run --release -p dsig-agg --example binpcs_sweep 22
cargo test --release -p dsig-agg --test leanxmss_vectors --test leanxmss_aggregate
```

Sources read: leanVM (`README.md`, `doc/lean_xmss`, `doc/leanvm`, `formal/statement.tex`,
`crates/lean_xmss`, `crates/aggregation`, `crates/verifier`), leanPCS (`eip-draft_leanPCS.md`,
`eip-draft-mulfield.md`), leanSig, leanSpec and leanBench for the earlier generation.
