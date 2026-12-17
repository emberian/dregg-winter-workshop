# Pool5 binary WHIR on the local test wallet

Run at the workspace root. Cargo fetches Plonky3 at
`0d803737b681774186cd283b1fd2d8e493655c82`. Add `--offline` with a warm cache.

```sh
DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --locked -j2 -p dreggference-p3 -- --test-threads=1 --nocapture
```

[The payment test](tests/payment.rs) builds a depth-16 root from two synthetic deposits,
pays 739 of 1,003 wei to a different credential and appends the three output commitments.
That recipient spends leaf 2 to a 20-byte address. The test supplies the received note
directly. It uses deterministic credentials and seeds only for reproducibility.
Real proving would require fresh private entropy on every attempt.

S03 verifies the actual folded, salted `DWWP3S03` packet. ExitP verifies its native
packet and derives the EVM body from that verified proof. Both decisions take just the
11 public words and a packet. These are direct proofs of two different relations.
The test checks the recipient nullifier against the sent commitment and refuses a
changed payment, changed payout, damaged proofs, extra data and a one-bit change at
each public byte offset. A modified Merkle frontier still passes the S03 rank screen
and fails proof verification.

The pinned [S03 graph](graphs/s03.bin) is the public compiled quarter-trace program.
[The build](build.rs) checks its digest and that of the Lean linker's
[ExitP graph](../../lean/Dreggference/Evm/ExitP.json), then encodes ExitP in Rust.
The program key is asserted against the local S03 vault plan. Graph generation and
semantic equivalence to the intended relation remain outside the test. No Python,
external compiler driver, generated witness, local Plonky3 checkout, browser, or
Anvil is needed by Cargo. Old standalone Rust paths link to these same modules.

## What the profile buys

Both use Poly64/Poly192, 256-bit Keccak digests, eight Poly64 salt words per leaf,
log inverse rate 8, commitment OOD and zero query grinding. The pinned Plonky3
constructor uses Johnson list decoding. Its 104-bit target applies to the combined
opening error. The test asks the actual instances for `readings_security(1, false)`.

| Relation | Variables | First fold / reduction / later fold | Queries | Opening bits |
|---|---:|---|---|---:|
| S03 | 23 | 4 / 2 / 4 | 27 + 22 + 17 | 105.7161 |
| ExitP | 21 | 4 / 2 / 3 | 27 + 22 + 18 | 105.2194 |

[Workshop accounting](../../../dsig-v2/crates/dsig-binfield/src/accounting.rs)
requires Everyday80 to achieve 104 classical ROM bits at 2^64 queries and 80 QROM
bits at 2^40 queries. Standard128 asks for 200 and 128 at 2^64 queries, respectively,
and 384-bit digests. Both profiles specify 20 grinding bits. We credit none.

**Neither profile is certified.** Even substituting the opening estimates for the
missing whole-protocol round-by-round bound and minimizing the challenge penalty
with k = 0 gives only 41.72 / 17.37 for S03 and 41.22 / 16.87 for ExitP at the
Everyday80 budgets. These are hypothetical calculator outputs. There is no proved
conversion from the opening report to that input. The outer gate and wiring checks,
list size, transcript and hash reductions still need accounting. Gas at a certified
workshop profile is unknown.

## Is the real tape an instance of P3Privacy.exact?

**No.** [The theorem](../../lean/Dreggference/Evm/P3Privacy.lean) permutes an
exhaustive uniform list of abstract coins for a fixed tape. The deterministic
S03 test measures high rank 247 and wire rank 8,256. No Lean construction connects
the real gate transform and inverse or the linear maps and their two lifts to that
packet. The one-seed expansion is also distinct from independent uniform tables.
The theorem excludes the distribution of adaptive challenges, commitments and
seeds. The [screened replay theorem](../../../docs/notes/p3-salted-simulation.lean)
additionally assumes `Implements` for the compared runs. The test supplies no such
link between the abstract release function and the wallet. ExitP has no
corresponding rank screen. Treat both as experimental blinding.

## Separate funded local measurement

On 2026-12-16, [the Osaka rehearsal](../../../scripts/check-pool5-preproduction)
in `exit` mode used an existing matching S03 Wasm module and nonce-zero plan on
chain 31337. The Cargo verifier checked the browser transfer before submission.
A fresh Wasm process recovered the note. The Cargo issuer and verifier produced
the specialized exit for Lean-emitted EVM code. Payment, balances, logs, nullifiers,
historical root and replay refusals were checked on local Anvil.

| Receipt | Gas |
|---|---:|
| Deposit and commit | 154,486 |
| Browser transfer including encrypted delivery | 11,330,085 |
| ExitP to recipient | 8,469,320 |
| Ordinary withdrawal of the same note in a separate branch | 11,096,561 |

Transfer plus specialized withdrawal consumed **19,799,405 gas** in two transactions.
Deployment, funding and a separate 7-wei deposit advancing the test root are excluded.
Amounts vary with proof randomness and calldata. This run depends on host orchestration,
the test wallet, warm browser and deployment artifacts, and local chain history.
The Cargo test alone makes no claim about vault state, delivery or chain finality.
