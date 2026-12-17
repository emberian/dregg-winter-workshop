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

The S03 graph is authored in Lean.
[P3S03Graph.lean](../../lean/Dreggference/Evm/P3S03Graph.lean) places the words of the
depth-16 JoinSplit glue circuit in the table and lists every gate. The Lake build compares
the encoding with [P3S03Graph.bin](../../lean/Dreggference/Evm/P3S03Graph.bin), the bytes
this crate includes and [the build](build.rs) pins
([P3GraphPins.lean](../../lean/Dreggference/Evm/P3GraphPins.lean)). The theorem `valid` there says that a table
satisfying every gate carries a valid JoinSplit for the statement, with both input openings
read from that table. This crate regenerates the round, copy and statement gates in
`Plan::forms`. The test `forms_are_the_lean_gates` compares that expansion, term for term,
with the Lean gates through the digest in
[P3S03Forms.keccak](../../lean/Dreggference/Evm/P3S03Forms.keccak).

[P3S03Program.lean](../../lean/Dreggference/Evm/P3S03Program.lean) reads every gate bit
as three linear forms in the bits of the table and the 71 gate masks from words 65024
onward, as the prover does. `laws` proves both of `NativePaymentSound.Laws` for that program
at every table, and `sound_joinsplit` gives the interactive bound for it: unless the
committed table carries a valid JoinSplit for the statement, at most 137 |S|^68 of the
|S|^69 challenge tuples pass with an authenticated opening, plus those where the opening is
false. Nothing about the concrete graph is assumed: `layout` proves from the checkpoint
structure that the 384 copies fit their 512-row gate range. Still assumed there: the
committed table is a table of bits, the opening error, and that the Rust and EVM wiring
evaluators compute the multilinear extension of the program's weights. `P3S03Rounds.close_closed`
puts that extension in closed form (round gates, ordinary tape registers, masks).

The [ExitP graph](../../lean/Dreggference/Evm/ExitP.json) is authored in Lean as well:
[P3ExitGraph.lean](../../lean/Dreggference/Evm/P3ExitGraph.lean) lists its 528 Keccak rounds
and 724 ordinary rows as a function of the withdrawal relation, and the Lake build compares
its `json` with the file this crate pins. The EVM wiring schedule inside it (`ordinaryTape`,
`ordinaryFields`, `extraKernel`) is compiled from the same graph in
[P3ExitTape.lean](../../lean/Dreggference/Evm/P3ExitTape.lean), by the compiler that writes
the S03 tape, and `exit_tape_matches_the_ordinary_terms` and
`exit_kernel_matches_the_dummy_rounds` run both against the Rust wiring terms.
[P3ExitProgram.lean](../../lean/Dreggference/Evm/P3ExitProgram.lean) states the gates as a
twenty-variable program with both laws, and
[P3ExitValid.lean](../../lean/Dreggference/Evm/P3ExitValid.lean) proves `valid`: a table
satisfying every ExitP gate for a full-withdrawal statement carries a valid vault spend (real
note under the root worth the public amount, its nullifier at its leaf index, a zero-value
dummy whose nullifier uses index word 2^63, empty outputs), with key, guardian root, salts and
leaf index read from the table. `sound_withdrawal` gives the interactive bound, 125 |S|^62 of
|S|^63 tuples. The test `exit_forms_are_the_lean_gates` compares `Circuit::build` with the
Lean gates through [ExitPForms.keccak](../../lean/Dreggference/Evm/ExitPForms.keccak). The
build checks the file's digest and encodes it in Rust. The program key is asserted against the local S03 vault
plan. No Python, external compiler driver, generated witness,
local Plonky3 checkout, browser, or Anvil is needed by Cargo.

## What the profile buys

Both use Poly64/Poly192, 256-bit Keccak digests, eight Poly64 salt words per leaf,
log inverse rate 8 and commitment OOD. S03 grinds no queries. ExitP grinds 15 bits
before its 23 first-tree queries and 13 before its 17 final ones; the transcript
contract checks both (P3ExitTranscript). The pinned Plonky3 constructor uses Johnson
list decoding. Its 104-bit target applies to the combined opening error, with
ExitP's grinding credited. The tests ask the actual instances for
`readings_security(1, false)` (`exitp_query_grinding_bits` for ExitP).

| Relation | Variables | First fold / reduction / later fold | Queries | Query grinding | Opening bits |
|---|---:|---|---|---|---:|
| S03 | 23 | 4 / 2 / 4 | 27 + 22 + 17 | none | 105.7161 |
| ExitP | 21 | 5 / 2 / 4 | 23 + 17 | 15 + 13 bits | 104.342 |

[Workshop accounting](../../../dsig-v2/crates/dsig-binfield/src/accounting.rs)
requires Everyday80 to achieve 104 classical ROM bits at 2^64 queries and 80 QROM
bits at 2^40 queries. Standard128 asks for 200 and 128 at 2^64 queries, respectively,
and 384-bit digests. Both profiles specify 20 grinding bits. We credit none.

**Neither profile is certified.** Even substituting the opening estimates for the
missing whole-protocol round-by-round bound and minimizing the challenge penalty
with k = 0 gives only 41.72 / 17.37 for S03 and 40.34 / 16.00 for ExitP's (5, 4)
opening (41.38 / 17.04 for the earlier (6, 4) one) at the Everyday80 budgets. These
are hypothetical calculator outputs. There is no proved
conversion from the opening report to that input. The outer gate and wiring checks,
list size, transcript and hash reductions still need accounting.

[OpeningFormula](../../lean/Dreggference/Evm/Cost/OpeningFormula.lean) reads the pinned
Plonky3 terms as round-by-round terms under the Everyday80 envelopes. That reading is an
assumption, not a theorem. Each term must then reach 168.35 bits. The query terms reach it
at 42 + 28 queries for the (5, 4) ExitP opening with 15 and 13 grinding bits, where
`exit_pcs` costs 5,533,358 gas under Jaune and its calldata is 61,384 bytes, and at
43 + 32 + 25 queries for S03. No query count moves the fold proximity terms, 141.4 and
138.4 bits for ExitP and 139.4 for S03, or the one out-of-domain sample, 148.4 bits. The
unique-decoding gap is about 162 bits. Under this reading Everyday80 needs about 30 more
field bits than Poly192 has, or a second out-of-domain sample and about 30 grinding bits
on each fold challenge, or a sharper proximity statement.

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

## What a packet hides

**Hiding is not proved for either relation.** The statement, the proved parts and
the owner of each open hypothesis are in
[P3Hiding](../../lean/Dreggference/Evm/P3Hiding.lean). An observer reads the eleven
public words and the whole packet. The note openings, salts, spend key, policy root,
paths and the choice of zero-value input are meant to stay private. The intended
property is honest-verifier simulation made non-interactive in the random-oracle
model. The pinned Plonky3 binary WHIR opening has no hiding mode. Its `HidingWhirPcs`
needs a two-adic field and its binary reference PCS sends the whole blended
polynomial. So the opening here runs in the clear on a table the wallet has masked:
the committed table is the XOR shares (X + S, S) of the logical table X, and every
logical word no gate reads is random.

One S03 packet at log inverse rate 8, by message class. F is Poly192, K is Poly64.

| Class | Sent | What masks it | Status |
|---|---:|---|---|
| Gate round coefficients | 68 F | 68 dedicated mask fields, one each | One-time pad. Lean, for every witness and every non-Boolean first challenge |
| Gate endpoints | 3 F | 3 mask fields times u₀² + u₀ | Same theorem. The prover refuses u₀ in {0,1} |
| Wiring coefficients | 45 F | No dedicated mask. S and the spare words | 43 free under a per-tape rank of 8,256 bits. 2 follow from the rest |
| Reading Z(v) | 1 F | Follows from the tensor | — |
| Ring-switch tensor | 192 K | S and the spare words | Per-tape rank |
| Out-of-domain answers | 3 F | S and the spare words | Per-tape rank |
| WHIR round polynomials | 34 F | None of their own | Functions of the measurements below |
| Opened rows | 432 K, 624 F | S, except where its multiplier vanishes | Per-tape rank |
| Closing polynomial | 32 F | The 16 pairwise sums are folds of X alone. S cancels | Spare words only |
| Roots, siblings | 3 + about 970 digests | 64-byte salt per leaf | Paper argument in the random-oracle model |
| Salts | 66 × 64 bytes | Uniform, independent of the table | — |
| Ring advice | 3,624 bytes | Computed from the fields above | No witness access |

The 117 outer fields and 21,624 opening bytes are 195,456 bits. They face 4,194,304
bits of S, 2,320,832 bits of spare words and 13,632 bits of gate masks. The count
decides nothing: all classes after the first two share the same masks, so what
matters is a joint rank on each tape. Nothing in any class is a function of the
witness alone as long as the spare words are random. With S as the only randomness
the closing polynomial would give sixteen field values of the witness
(`P3Hiding.share_alone_exposes`).

What is established, and how:

* **Lean, for all witnesses and coins, conditional.** `P3Hiding.s03_tape` gives
  exact equality of the prover's and a witness-free sampler's view distributions
  at one tape. It needs three XOR-linear measurement maps and a column certificate
  for that tape. No file defines those maps for the stock opening and no
  certificate exists at the real size. `P3Hiding.released` lifts a tape fiber to
  the replay-selected tape under an implementation link that is also open.
* **Cargo tests on the real prover paths, at one tape.** Run by name with
  `cargo test --locked -p dreggference-p3 --lib -- <name>`.
  `fixed_tape_opening_is_affine_in_the_table` replays the stock opening at fixed
  public coins and finds every sent field and opened row XOR-affine and
  Poly64-homogeneous in the table. `opening_ignores_the_modeled_kernel` finds the
  opening of the real payment table unchanged on two uniform samples of the
  265 × 253 kernel of the two measurements the rank screen models, and changed
  by one word outside it. `sampled_views_are_real_prover_outputs` samples 71 gate
  fields, 43 wiring fields and a uniform table, solves for prover coins of the
  actual witness, and gets the sampler's 71 + 45 + 1 fields and 21,624 opening
  bytes from the real gate prover, the real wiring prover and the stock opening.
  `closing_polynomial_reads_the_logical_table` checks the closing sums.
  These are measurements at seeded tapes, not a proof for every tape.
  `exitp_opening_ignores_the_modeled_kernel` and
  `exitp_sampled_views_are_real_prover_outputs` (src/p3_exit.rs) run the same
  two measurements on the payment test's withdrawal at seed 198: 24,624
  algebraic bytes unchanged on two uniform samples of the 802 × 61 kernel, and
  two sampled views (65 gate fields, 41 wiring fields, 24,624 opening bytes)
  reproduced by the real prover paths.
* **A screen on each S03 and ExitP packet.** `prove_s03` and `prove_exit` refuse
  to release a packet whose tape fails the rank conditions. The screen reads
  public data only. It is not linked to the Lean certificate. ExitP runs the
  same screen at its own shape: it commits 2^14 words per share and WHIR folds
  5 then 4, so the low side is one fold group over 32-word cells, cell 505 is
  the one free block, and five kernel vectors cover its 7,488 wiring bits. Both
  relations take their vectors from `shared_kernel`, K-combinations of binary
  kernel vectors of the switching rows, so the vectors share their parts: the
  correction rows cost one cell sum and low-round expansion per lane and part,
  and one selection of it per lane, part and vector
  ([P3ExitGraph.lean](../../lean/Dreggference/Evm/P3ExitGraph.lean), "Layout and
  the screen before release", has the counts). On one 4.0 GHz bench core of
  persvati (test builds, 27ee622aa) the screen takes 0.39 s of a 5.4 s S03 proof
  and 0.20 s of a 1.16 s ExitP proof natively, and 2.0 s of 14.7 s and 0.61 s of
  2.85 s in Wasm. Over 64 seeds S03 releases 64 packets and ExitP 62 (two
  refused at the root check, position 512).
* **Fresh coins.** The wallet passes 32 bytes from WebCrypto on every attempt.
  Both provers now derive their masks and salts from that value together with the
  statement and the whole witness assignment, so a repeated entropy value cannot
  put the same masks under two different tapes.

Still open for S03: Lean definitions of the opening and wiring measurements, a
proof that the screen implies the certificate, the pointwise implementation link,
and the hash layer (salted leaves, seed expansion, Fiat–Shamir). ExitP is checked
before release and measured, not proved; the same items are open for it.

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
[The S03 linker](../../lean/Dreggference/Evm/P3LocalLink.lean) deploys the
ordinary wiring tape that [P3OrdinaryTape](../../lean/Dreggference/Evm/P3OrdinaryTape.lean)
compiles from the S03 graph. The compiler writes the constant and the matrix
as sums over the graph's own gate sides and keeps a cheaper expression only
when it expands to the same polynomial. The test
`ordinary_tape_matches_the_ordinary_terms` runs the tape at sampled points
against the ordinary part of `p3_native_wire::evaluate`.
[P3OrdinarySound.lean](../../lean/Dreggference/Evm/P3OrdinarySound.lean)
proves that the two result registers of the tape's operation list hold the
constant and the multilinear extension of the weights of the ordinary gates
of the S03 program, for every statement and point (`program_ordinary`), and
that the two values the verifier's last check uses are those plus the round
gates' and the masks' parts (`close_values`).
[P3OrdinaryEvm.lean](../../lean/Dreggference/Evm/P3OrdinaryEvm.lean) proves the
ordinary gates' share on the EVM, for S03 and for ExitP (`s03_frame`,
`exitp_frame`): a Jaune frame running the compiled ordinary interpreter from its
first byte, whatever contract sits at the book address, either returns exactly
the packed constant and matrix of the ordinary gates or does not return
normally, unless the tape has an explicit Keccak-256 collision. Its fetch
reaches the tape only through its digest check. The round-gate evaluators are
proved on the deployed bytes too: `P3RegularS03Run.regular_frame` and
`P3ExitRegularRun.exit_frame` (ExitP's with its extra kernel) return the round
gates' closed forms, and
[P3PaymentClosing.lean](../../lean/Dreggference/Evm/P3PaymentClosing.lean)
(`s03_closing`, `exit_closing`) joins them with the ordinary evaluators: the
words the AIR contracts combine are the programs' constant and weight extension
minus the masks' closed form. Not yet theorems: that the AIR contracts' mask
word is the masks' closed form (`P3MaskContract.lean` states the contracted form
`maskWeight` evaluates), that the Rust evaluator computes its parts, and the
rest of the verifier.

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

**The (6, 4) ExitP opening, December 17.** ExitP committed 2^15-word shares
and WHIR folded 6 then 4 (27 + 18 queries, 105.38 bits). One single-thread Node Wasm
run of the same harness (`p3-exit-private-fund.mjs`, the fourth run in
[osaka.json](osaka.json)) paid the S03 withdrawal in 11,126,788 gas, ExitP on
the matching statement in 9,667,821 and as a fresh wallet action in 9,669,273:
the linked withdrawal saves 1,458,967 gas (13.11%). In Node the ExitP proof
took 31.4 s and the fresh action 28.6 s at 300.1 MiB, against 33.3 s for the
S03 proof. The Chrome rows above predate the change; their ExitP figures are
for the earlier opening. Of those 31 s about 10 were the screen before release
building one correction cell per lane and logical pair; since 3271eada6 it
builds one cell sum per lane and binary part. The fifth run, the same harness
and opening on persvati with the wallet pinned to CPUs 1 to 3 of an otherwise
loaded box, took 12.9 s for the ExitP proof and 11.5 s for the fresh action
(318 MiB), against 42.6 s for the S03 proof, and paid 9,672,319 gas for ExitP
on the matching statement and 9,671,046 as a fresh action: the verifier did not
change. The remaining ExitP time is mostly the commitment and opening of the
2^15-word shares (2.4 s and 1.6 s of a 5.0 s wasm32-wasip1 test-build proof,
`exitp_prover_phase_times`).

**The (5, 4) ExitP opening, December 17.** ExitP now commits 2^14-word shares
and WHIR folds 5 then 4 with 15 and 13 bits of query grinding (see the opening
table), and the screen's five kernel vectors share their parts. The sixth run in
[osaka.json](osaka.json), the same harness on persvati with the single-thread
Node Wasm wallet, Anvil and the harness all on one 4.0 GHz bench core
(`bench-mode exec --cpu 1`, tree d6cd1ad7c), paid the S03 withdrawal in
11,120,302 gas, ExitP on the matching statement in 8,616,828 (42,308 calldata
bytes, 53,156 in the fifth run) and as a fresh wallet action in 8,616,575: the
linked withdrawal saves 2,503,474 gas (22.51%). The ExitP proof took 2.96 s after
the S03 proof and the fresh action 3.48 s at 185.6 MiB, against 14.97 s for the
S03 proof at 780.1 MiB. Inclusive gas of the ExitP withdrawal by module, fifth
run then sixth: exit_pcs 5,166,419 then 4,201,607, exit_air 3,503,876 then
3,591,944, exit_fold 2,029,542 then 1,198,059, exit_ring 1,828,954 then
1,804,995, exit_ordinary 1,672,185 then 1,718,293, exit_regular 1,215,632 then
1,257,600, exit_constraints 998,509 then 928,519, exit_merkle 265,476 then
231,326, exit_transcript 233,577 then 232,900; S03's modules are as in the fifth
run but for pcs (5,005,596) and merkle (421,383), which follow the packet. In a
wasm32-wasip1 test build on the same core (`exitp_prover_phase_times`, seed 198,
27ee622aa) the ExitP proof takes 2.85 s: commitment 1.20 s, opening 0.85 s and
the screen 0.61 s, of which building the correction rows (`make_rows`) is
0.18 s, 0.71 s before the vectors shared their parts. Natively on that core the
proof takes 1.16 s, against 1.71 to 1.82 s at the (6, 4) opening.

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
