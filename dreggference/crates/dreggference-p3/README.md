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
The test verifies an ordinary S03 withdrawal and the specialized ExitP proof
of the same statement. It compares every public word, the spend digest and
the recipient nullifier derived from the sent commitment and its leaf index.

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

## What Lean establishes

Run from `dreggference/lean`.

```sh
LEAN_NUM_THREADS=1 lake build Dreggference.Evm.P3Settlement Dreggference.Evm.P3LocalLink Dreggference.Evm.ExitP
```

* [P3GateField](../../lean/Dreggference/Evm/P3GateField.lean) proves irreducibility
  of the Plonky3 cubic over the workshop's polynomial-basis GF(2^64), constructs
  the field and proves its cardinality. It gives the domain for both proofs.
* [NativePaymentSound](../../lean/Dreggference/Evm/NativePaymentSound.lean)
  charges a bad committed table at most 137 / 2^192 over 69 outer draws in
  S03 and 125 / 2^192 over 63 draws in ExitP, plus the false-opening term.
  The messages may depend on earlier draws. The compiler must satisfy mask
  degree and wiring transposition laws. These are interactive bounds.
* [P3PaymentEffects](../../lean/Dreggference/Evm/P3PaymentEffects.lean) models
  the atomic append, historical membership, two burns, empty-output translation,
  160-bit destination, balance changes and reversion. From a 1,003-wei reserve,
  a delivered 739-wei note and a later deposit of 7, the funded example derives
  271 remaining and a credit of 739 after successful withdrawal.
* [P3Settlement.wrong_amount](../../lean/Dreggference/Evm/P3Settlement.lean)
  charges the event of successful cash-out for the wrong value to the interactive
  bound above. It assumes an authentic delivery, the recovered opening, matching
  nullifier and historical root, and that a satisfying table decodes to a valid
  one-real-input opening with local commitment and path binding. It does not
  assume a perfectly sound proof verifier. It also does not prove the decoded
  effect model from the executable EVM programs.
* [P3SoundnessBudget](../../lean/Dreggference/Evm/P3SoundnessBudget.lean)
  inverts the exact workshop envelopes. With fewer than 512 rounds, integer
  round-by-round credit must reach 169 bits for Everyday80 or 265 for Standard128.
  At Poly192, a degree-five outer cover of up to 2,641,896 live candidates
  fits the exact fractional Everyday80 cap. This is an allowance, not an
  observed list size. Applying it needs a per-history residual cover, a PCS
  bound and the actual ROM and QROM reductions. The current field and digest
  widths cannot meet the Standard128 envelopes.

## Is the real tape an instance of P3Privacy.exact?

**No.** [P3GatePrivacy](../../lean/Dreggference/Evm/P3GatePrivacy.lean)
constructs the gate transform and inverse and proves uniformity over the
71 independent field masks at a fixed non-Boolean first gate challenge.
[RankColumns.toMaps](../../lean/Dreggference/Evm/P3RankLifts.lean) constructs
both lifts from checkable repairs, quiet generators and wire solves.
[P3WitnessSwap.swap](../../lean/Dreggference/Evm/P3WitnessSwap.lean) then
gives a reversible translation between the prover randomness for two
witnesses, preserving gate, opening and wire observations on that tape.

The deterministic S03 test measures high rank 247 and wire rank 8,256.
It has not supplied the concrete maps and column certificates to Lean.
The [fixed-tape theorem](../../lean/Dreggference/Evm/P3Privacy.lean) also
does not show that expanding one seed samples independent uniform tables.
Commitments, adaptive challenge generation and the release procedure still
need a cryptographic argument. The [screened replay theorem](../../../docs/notes/p3-salted-simulation.lean)
requires an implementation correspondence for the compared runs. ExitP has
no corresponding rank screen. Treat both as experimental blinding.

## Reproduce the funded run

At the workshop root, with the web dependencies installed, local Chrome and
Playwright available to Node, the wasm32-unknown-unknown target, Foundry Anvil,
Lean and solc 0.8.30 installed, run

```sh
POOL5_CHROME=1 scripts/check-pool5-preproduction exit
```

The runner uses an isolated chain 31337. It builds the single-threaded
Wasm wallet, emits S03 and ExitP through the Lean linkers, creates the
unsigned local plan with Cargo and deploys to fresh loopback Osaka Anvil.
No prepared plan or historical Plonky3 checkout is required. To use the
Node Wasm runner, omit `POOL5_CHROME`. Optional `ATOMIC_PLAN` and
`DREGGFI_WASM_OUT` reuse a matching local plan and built modules.
[The bootstrap](../../evm/script/PaymentBootstrap.sol) still uses solc.
[The S03 linker](../../lean/Dreggference/Evm/P3LocalLink.lean) pins a public
ordinary wiring tape recovered from the original deployment. Its semantic
equivalence to the graph is a remaining compiler obligation.

The browser wallet creates the transfer and both withdrawal proofs in Wasm.
The native verifier independently checks the transfer. A new wallet reconstructs
the note from the encrypted delivery and public history. A separate account
submits the withdrawal. The comparison uses snapshots of the same local chain,
so the alternative withdrawals are never added together. Only public proof
data leaves the wallet for submission. The test uses synthetic credentials and
a trusted local RPC. It establishes neither public finality nor network privacy.

Use `POOL5_THREADS=2 scripts/check-pool5-preproduction exit` to build both
wallet modules and require Chrome to use the two-thread variant. To reuse
a build, point `DREGGFI_WASM_OUT` at the directory holding both modules.
The harness compares the same public withdrawal under S03 and ExitP, then
opens a separate wallet to select ExitP through [buildEvmSpend](../../web/src/evm-wallet-spend.ts).
That action samples a fresh dummy note, so its second nullifier may differ.
The opt-in appears only on a pinned local deployment with the dual router
and all ten extra code hashes. S03 remains the default.

### Local Osaka measurements, December 16

The single-thread Chrome run used no external plan or Wasm overrides.

| Action | Receipt gas | Wallet time | Wasm memory |
|---|---:|---:|---:|
| Deposit and commit | 154,486 | — | — |
| Encrypted S03 transfer | 11,324,123 | 22.69 s | 776.5 MiB |
| Ordinary full withdrawal | 11,104,117 | 22.26 s | 776.5 MiB |
| ExitP, identical statement | 8,478,304 | 3.63 s | same instance |
| ExitP, fresh wallet action | 8,468,375 | 3.76 s | 220.3 MiB |

The transfer and same-statement ExitP cost **19,802,427 gas** across two
transactions. The linked withdrawal saved 2,625,813 gas (23.65%). Deployment,
initial funding and the extra 7-wei deposit advancing the root are separate.
After a 739-wei payout the reserve and liability were both 271 wei.

These are individual trials. Timings exclude wallet startup, history scans
and submission. The two matched withdrawals time proof calls. The two wallet
actions include input validation, proof and encoding. Memory is the linear
buffer size after the action, not browser RSS. The deployment and wallet
targets are experimental. They do not change the installed public wallet.

**Memory regression.** Cargo uses stock Plonky3. The earlier
[streaming experiment](../../../docs/notes/p3-salted-delivery.md#funded-browser-coset-runs)
modified the commitment interface to consume the unexpanded message. Its
roughly 41 MiB transfer result does not carry over. The replayable low-memory
route needs a reviewed way to commit and reopen cosets without retaining the
dense codeword, with matching openings against the independent verifier.

The [three local runs](osaka.json) include the threaded control and the
threaded wallet after parallelizing the 64 independent word responses and
16 independent rank blocks. With two threads requested the original worker
recorded no helpers and took 23.16 s to send. The new run used one helper
and took 15.37 s, still at 776.1 MiB. The ordinary proof took 16.32 s. The
fresh ExitP action took 3.34 s at 219.7 MiB and used no helper. The new
threaded receipts were 11,334,599 for transfer, 11,101,560 for ordinary
withdrawal and 8,470,314 for ExitP on the matching statement. Machine load
and entropy vary between these runs. This is a functional comparison,
not a controlled throughput benchmark.
