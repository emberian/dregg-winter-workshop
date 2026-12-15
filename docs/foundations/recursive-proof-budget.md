# What would a 22 kB Dregg receipt buy?

A recipient wants to know whether a payment extends the authorized state of a particular vault. They may have a recent checkpoint and a verification key. Can they go offline, return with those two things, and verify a new receipt without fetching its ancestors or contacting the prover? Count every fresh commitment and every proof needed to say yes. Count encrypted note delivery and state recovery separately. A compact history proof alone cannot restore the recipient's private data.

Use 22,000 bytes as a design exercise. Keep three measurements separate throughout. How large is the receipt, how much does the verifier do, and what must the recipient already have?

## What to borrow from Mina

[Mina's historical accounting](https://minaprotocol.com/blog/22kb-sized-blockchain-a-technical-reference) lists a 7,063 B blockchain proof, 822 B of protocol state, a 181 B account and a 741 B path. That example totals 8,807 B with a further 2,039 B verification key on disk. The headline is a poor proxy for the current wire size of a particular application proof.

Two ideas explain how this works.

1. [The inner product argument](https://o1-labs.github.io/proof-systems/plonk/inner_product/) uses an algebraic commitment. A public linear combination of commitments commits to the corresponding combination of the vectors, with blindings combined too. Each round sends two curve points for cross terms and uses a challenge to halve the vectors. For a toy length of 2²⁰ at 32 B per compressed point, the round points cost 1,280 B. This excludes the commitments, evaluations, blinding and final checks. The assumption is discrete log. There are no pairings here.
2. [Pickles](https://o1-labs.github.io/proof-systems/pickles/overview/) uses a cycle of curves to express arithmetic for one verifier inside the other. [Accumulation](https://o1-labs.github.io/proof-systems/pickles/accumulation/) separates a costly commitment check from the rest of the verifier. A challenge polynomial can be evaluated cheaply even when computing its commitment involves a long sum of basis points. Use the preceding challenge polynomial in the next opening to carry the obligation forward. The native verifier finally checks the outstanding commitment relation. The number of earlier blocks can grow without appending all their proofs. The terminal verifier still has real work.

Dregg wants to retain post-quantum assumptions. The transferable question is **which expensive calculation is identical in shape across steps and can be checked once?** A narrower version asks whether the shared public setup in two lattice verifications can be processed together. [Akita setup deferral](https://opencryptology.org/2026/3289) is a useful experiment for that question. Its recursive guest-cycle result under a classical random oracle gives us neither a byte estimate nor a QROM argument.

## Where the Quarter proof goes

Run `python3 dreggference/scripts/opening_budget.py` from the repository root. The [accounting script](../../dreggference/scripts/opening_budget.py) reads the seeded two-input [Quarter fixture](../../dreggference/evm/README.md), checks the opening vector lengths, reconstructs the sibling count from expanded query indices, and compares the sibling bytes. Rust and Wasm handle cryptographic verification. The EVM lacks a complete verifier for this spend.

| Component | Bytes | What consumes them |
| --- | ---: | --- |
| Tag, ordinary rows, public wiring | 5,640 | 8 + 4,000 + 1,632 |
| Hidden Keccak | 16,032 | 42 full and six shorter permutation slots, with shared boundary checks |
| Authentication | 28,368 | 591 sibling digests × 48 B |
| Sampled values | 27,376 | 58 distinct leaves × (64 − 5 reconstructed) × 8 B |
| Final polynomial | 10,280 | 257 coefficients × 40 B |
| Remaining opening | 5,960 | Commitment, batch, lane evaluations, sumchecks, folds, nonce and framing |
| **Total** | **93,656** | **21,672 before the opening and 71,984 in it** |

A Merkle commitment authenticates particular leaves. The verifier cannot form the commitment of a folded table by combining roots. We transmit enough data to recover sampled leaves, authenticate them and check agreement with the fold. The [reduced codec](../../dsig-v2/crates/dsig-binfield/src/pcs_reduced.rs) already uses five independent linear equations to omit 2,320 B on this seed.

A free opening leaves **328 B** of our 22,000 B target. Even those 328 B would be consumed by the eleven public words alone if the target included the whole call. For Ethereum the existing 94,404 B proposed call has a [calldata floor](https://eips.ethereum.org/EIPS/eip-7623) of 3,771,660 gas. The measured tree subcheck alone uses 32,385,074 gas. Changing the hash could substantially improve execution while leaving almost the same bytes. The [WHIR experiment](../../dreggference/evm/COMPARISON.md#target-for-the-terminal-verifier) checks a different opening plus public inputs for 2,594,318 gas. It still needs private constraints and settlement.

### Where bilinear compression helps

There are two quite different questions about this 64 × 256 table.

**Can a smarter decoder infer more of the same leaves?** Hold the coins
and the algebraic transcript fixed. In the row coordinates of
[the hiding argument](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs),
the fold is S(w) = Σᵤ (aᵤ + w bᵤ) fᵤ(w). The fᵤ are base-field polynomials
of degree below 256. Each of the 58 distinct samples gives one equation
over the extension field, hence five independent base-field equations in
64 symbols when the reduced codec succeeds. Changing from row evaluations
to raw leaf symbols is an invertible change of basis at each point.

Why can't the global polynomial supply extra constraints? Pick arbitrary
changes satisfying the five homogeneous equations at *each* point.

1. Interpolate those changes row by row. The 64 pad positions in each
   data row suffice at 58 points, even with the private data held fixed.
2. The induced change to S vanishes at the 58 points. Divide it by their
   vanishing polynomial V. The quotient has degree at most 256 − 58 = 198.
   On the 16 uniform rows the paired coefficients (a,b) span all ten base
   coordinates. The prover checks this rank. By shifting and adding these
   affine polynomials we can produce the negative quotient with multipliers
   of degree below 198. Multiply those multipliers by V and add them to
   the uniform rows. This restores S without touching any sampled values.
3. The second rank check in `general_position` ensures that changes in
   the kernel of both maps can restore the lane evaluations and round
   messages, accounting for their one extension-field relation with S.

So even a nonlinear lossless representation of all such algebraic views
must distinguish 2^(64 × 58 × 59) possibilities. The reduced payload
already uses exactly 27,376 B. This statement excludes hash outputs and
Fiat–Shamir feedback. It says nothing about other protocols or a codec
using extra side information.

**What if the verifier asks for the product it actually uses?** Put
the novel-basis coefficients of the 64 rows in a matrix F. Let D mean
multiplication by w followed by dropping the high coefficient, and t
be the 256 public monomial weights of the last multilinear evaluation.
Then the terminal sumcheck consumes just

    tᵀ low(S) = aᵀ F t + bᵀ F (Dᵀ t).

The coefficient matrix of this functional has rank at most two. The
[test](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs) constructs
a seeded 20-bit table, proves and verifies an ordinary Quarter opening,
extracts the affine weights using the actual fold and checks the identity
at four additional tail points against the proof's own final coefficients.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-binfield --lib -- quarter_terminal_as_two_bilinear_forms
```

A replacement protocol could commit to F once and open the sum of these
two products after the tail challenges. The existing protocol absorbs S
*before* those challenges, and separately hashes full sampled preimages.
One cannot just delete S and the preimages. A new commitment has to bind
F before the challenges, support the two products, preserve hiding and
account for the changed transcript. Measure that entire cost against the
opening below. The [sequential Ring71 experiment](lattice-cross-terms.md#change-the-order-of-the-bilinear-fold)
shows how changing the bilinear question can pay in a different field.

### What a larger evaluation domain really buys

Run the ignored [payment test](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs)
with enough RAM for a 512 MiB codeword plus tree and working space.

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p dreggference-wire --features evm-fixtures --lib -- quarter_expansion --ignored --nocapture
```

The witness, 20-bit table, six folds, eight terminal variables, Qrom128
accounting and 18 grinding bits stay fixed. Each increment of r doubles
the domain. Sizes below use seed 23. Times are medians over seeds 23–25
on one Apple Silicon host with two threads and rustc opt-level 2. A
separate comparison of Keccak digests matched all twelve serialized
proofs before and after the FFT changes. Every row passed the matching
verifier and rejected mutations. The default payment verifier accepts
only the r = 9 control. Rates 7 and 8 leave 6,144 usable words after
padding, too little for the 6,176 live words even before masks.

| r | Queries | Opening | Full proof | Original prove | ARM + tiled prove | Verify |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 58 | 71,984 B | 93,656 B | 252 ms | 196 ms | 5.40 ms |
| 10 | 52 | 69,728 B | 91,400 B | 374 ms | 259 ms | 5.22 ms |
| 11 | 48 | 67,744 B | 89,416 B | 641 ms | 410 ms | 4.95 ms |
| 12 | 44 | 65,232 B | 86,904 B | 1,228 ms | 735 ms | 4.87 ms |

The r = 12 sample payload falls by 6,608 B. Paths fall by just 144 B
because the tree gets deeper. Even this row exceeds the upper end of
[SEAL's published proof range](../../dreggference/evm/COMPARISON.md)
by 7,448 B. The EVM still needs a complete verifier. Use this as a
control for an alternative commitment. Leave r = 9 as the default.

[Lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean)
checks the exact proximity witnesses, query tightness under this accounting,
round error, QROM envelope and conditional opening theorem. It also checks
16 grinding bits for r = 9 and 8 bits for r = 11 and 12. At r = 10 dropping
to 16 fails the level check. The additional 16-bit r = 9 Rust control passed
all three seeds. The tail plus grinding took 0.54–2.56 ms in one trace.
End-to-end medians varied in both directions across runs. These checks do
not establish the underlying proximity assumption or a complete security
proof for the payment.

[ARM carryless multiplication](../../dsig-v2/crates/dsig-binfield/src/clmul.rs)
handles two adjacent butterflies through up to three layers. The
[tiled encoder](../../dsig-v2/crates/dsig-binfield/src/pcs_tiled.rs)
partitions the domain into independent cosets. High index bits adjust
the constant in each affine twiddle table. Low bits use the original
butterfly code. It applies to complete transforms with 11–14 word
variables and at least four expansion bits. With ARM acceleration already
on, tiling alone cut median r = 12 FFT time from 602 to 458 ms and peak
process RSS from 1,124 to 613 MiB in a separate commitment benchmark.
The output is still resident. Browser, x86 and GPU times were not measured.

### How far can one fold move?

For 2¹⁴ packed words, let r be log₂ inverse rate and k the number of binary folds combined into a stage. Wider leaves cost more per query but halve the terminal polynomial with every extra fold. Screen r = 1…9 and k = 3…8. Assume q independent uniform draws with replacement. At depth i, the expected occupied node count is Oᵢ = 2ⁱ (1 − (1 − 2⁻ⁱ)ᵠ). Each occupied parent needs two children. Subtract the occupied children to get the missing siblings.

* Height h = 14 + r − k. Path bytes = digest length × Σᵢ₌₀…ₕ₋₁ (2 Oᵢ − Oᵢ₊₁).
* Sample bytes = 8 (2ᵏ − 5) Oₕ, assuming successful reconstruction.
* Coefficient bytes = 40 (2^(14 − k) + 1).

At the shipped (r, k, q) = (9, 6, 58), expectation for these three terms is 66,228 B against 66,024 B observed. [Lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean) checks a conditional opening bound with agreement 48729/2²⁰. For the screen alone, take 264 round bits less nine bits credited for 18 bits of grinding under the [QROM accounting](../../dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsPlan.lean). Use q = ceil(255 / log₂(1/θ)), ignoring all other losses.

| Minimum expected sum of three terms | Best (r, k, q) | 48 B digest | 32 B digest | Free paths |
| --- | --- | ---: | ---: | ---: |
| Ideal Johnson θ = 2^(−r/2) | (9, 5, 57) | 63,720 | 53,424 | 32,831 |
| Hypothetical capacity θ = 2^(−r) | (9, 6, 29) | 39,665 | 34,432 | 23,967 |

These are optimistic comparisons within a single-stage family. Rows can violate hiding, rank, soundness or implementation requirements. Digest truncation changes security. The screen says nothing about a universal lower bound or even about multiple stages. It gives a reason to stop treating fold width as the primary route to 22 kB.

## Experiments worth running

### 1. Hold the payment fixed and change the opening

Replay a real Quarter witness through an alternative hiding commitment to the original bit table. Commit before the challenges. Prove the batched multilinear evaluation directly, with bitness, masking, any change of field and the final opening included. This could eliminate both the sampled preimages and the terminal polynomial. A compatible hiding linear commitment is the research problem here. The [Ring71 measurements](../../dsig-v2/notes/compress.md#measurements) on a different workload already spend 54.8 KiB in the lattice opening alone and [leave hiding open](../../dsig-v2/notes/compress.md#what-remains-open).

Keep the current proof as a control. First require a win against 71,984 B at equal guarantees. For a stretch goal, allocate 12 kB to the replacement opening and 10 kB to the rest. That requires separate savings in the permutation proof. Measure proving memory, time, bytes and verifier gas independently. A faster hash remains interesting even if it saves zero bytes.

### 2. Close two real transitions before scaling the history

[Sheetpan](../../dsig-v2/crates/dsig-sheetpan/src/step.rs) already checks a parent for a specialized receipt. [DAG PCD](../../panzk/crates/panzk-zkvm/src/dag_pcd.rs) can verify an ancestor slice. [SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs) makes the program responsible for authenticating the initial heap against the prior root. A payment history proof needs all three concerns addressed.

[PikkuFold](https://opencryptology.org/2026/1809) reports 5.7 KB beyond fresh commitments. Our [local lattice fixture](../map/MAP.md) spends 7,630 B on a fold, 9,408 B on a fresh commitment and 32 B on a seed. That 17,070 B step took 12,949,738 gas on Osaka. The smaller [bridge fixture](../../dsig-v2/crates/dsig-lattice-pcs/examples/emit_pikkufold_keccak_kats.rs) samples its witness independently of the statement. [Recording a periodic decision](../../dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs) assumes a verified decision exists.

Pin a book, policy, chain and vault. Prove two authorized, consecutive state transitions including nullifiers, amounts, fees and outputs. Fold compatible obligations before opening each separately. Verify the accumulator updates and close the final relation, including the norm check. Give a fresh verifier the starting checkpoint, public parameters, final receipt and claimed effects, then disconnect the prover. Require acceptance and reject a mismatched intermediate root or omitted debit. Charge for any intervening chain calls.

Run once with one prover holding both witnesses and once with independent wallets that reveal only proofs and public statements. Extend to one, 64 and 65 transitions to expose solo and checkpoint-boundary costs. Report what the verifier stores and what each recipient needs for recovery. A win with shared witnesses alone buys a different service.

### 3. Change the payment itself

Try a separate fixed-denomination payment with one hidden input and one fresh output. Assign deposits to a canonical public group of up to 64 commitments. Permit authenticated prefixes from the first funded entry. The spender reveals the group, so a singleton has no sender anonymity. The point is to price that leakage and the loss of flexible amounts.

For private selection bits eᵢ require total XOR one and eᵢ AND (XOR of earlier bits) zero at each i > 0. A second selected bit would see prefix parity one. The final parity requires a first. This costs 63 binary products in one quadratic layer. The XORs are linear forms. Their implementation still has a cost.

[PrefixParity.lean](../../panzk/lean/PanZk/Authmesh/PrefixParity.lean) proves the Boolean characterization for every length and shows that every public bit column selects the same row. Use that fact for the commitment, index and a public occupancy column whose selected value must be one. This excludes padding provided the table and occupancy are authenticated. Circuit integration and authentication remain open.

Use separate domain tags to derive a commitment from a recipient secret and a nullifier from that secret and the immutable absolute position. Bind both to pool scope. A recipient can issue a commitment offline. Repeated commitments leak linkage but each funded position has a distinct spend. Bind the output, authenticated group, fee and chain to the payment proof, then update spent state and insert the output atomically.

[SmallWood+, Table 1](https://opencryptology.org/2026/2880.pdf#page=53) models 20.7 KB for two constrained Keccak permutations. Its input and output constraints differ from ours. Price the actual sponge layout, selector, public data authentication, transcript, hiding and QROM obligations before drawing conclusions. Supplying 64 full 48 B commitments alone would add 3,072 B to calldata. This path can test a much cheaper payment without weakening the general JoinSplit or claiming full SemVM settlement.

## December 14 experiments and decisions

### Which improvement to the Johnson bound actually applies?

The running [BinPcs code](../../dsig-v2/crates/dsig-binfield/src/accounting.rs)
uses [CWYZ's affine combiner](https://arxiv.org/abs/2611.15128) already.
It improves the exceptional-event bound within the Johnson regime. The
screen above deliberately treats the agreement radius and the query count
as independent of the rest of the protocol. Here are two important limits.

First, the [uniform hiding layout](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs)
reserves at least 16 entire rows and a power-of-two pad covering q+2 words
in each remaining row. At q=58 a first fold of 5, 6 or 7 leaves 7,168, 9,216
or 7,168 usable words. Quarter needs 9,120. The original ideal-Johnson optimum
of 5 cannot hold this witness. The updated script also searches 254 ordered
fold schedules at each of nine rates and elides already folded inner symbols.
Under the same ideal Johnson assumptions the best fit costs 65,333 B for
[6] and 89,453 B for [6,2]. Under hypothetical capacity and free authentication
[6,1,1] falls to 19,765 B. These remain three-term estimates, before privacy
rank checks or any added roots.

Second, at 18 grinding bits the query term alone requires an agreement
numerator at most 47,193 for 57 queries or 44,651 for 56, over 2²⁰. The
Johnson boundary lies between 46,340 and 46,341. The current interpolation
search finds no witness at 47,193 for the last three levels. A different
proof of *the same fold* could get us to 57.

Apply [Dao, Kominers and Thaler](https://opencryptology.org/2026/2056)
Theorem 5.12 and Corollary 7.2 to the affine family with origin f and
directions g and xg. Suppose the representatives F, G, H of degree at most
d match f, g, xg simultaneously on the entire agreement set of a candidate
P. More than d+1 points force H=XG by interpolation. This forces degree
at most d−1 for G. The candidate equals F+(α+βX)G on the same set and thus
identically. There is no loss of positions in this argument.

* [AffineFamily.lean](../../dsig-v2/lean-proximity/DsigProximity/AffineFamily.lean)
  proves that reduction, transfers the exception count and gives a counterexample
  at exactly d+1 points. The probability bound from the paper remains an assumption.
* [AffineFamilyBudget.lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/AffineFamilyBudget.lean)
  checks the six levels with the conservative old agreement losses and charges
  the affine denominator 2³²⁰−1. It checks the per-round and full QROM budgets.
  At 47,000 and multiplicity 37 the former passes and the latter fails.
  At 46,700 and multiplicity bound 68 both pass for the three alternatives below.

| Queries | Grinding bits passing the existing CWYZ row checker | Passing the alternative numerical screen |
| ---: | ---: | ---: |
| 57 | 24 | 18 |
| 58 | 16 | 10 |
| 59 | 8 | 0 |
| 60 | 0 | — |

These are examples, not optimality claims. Quarter currently uses 58/18.
The expected 256× reduction in grinding trials at 58/10 affects only the
nonce search. To adopt the alternative, parameterize the exception bound
in [QuerySoundness](../../dsig-v2/lean-proximity/DsigProximity/QuerySoundness.lean),
connect the family theorem and the numeric bound to the same list and
transcript, and reproduce the selected row in Rust. Keep the statement,
verifier policy and proof profile pinned together. No production parameter
has changed in this experiment.

**Crossing Johnson.** [DEEP Revisited](https://opencryptology.org/2026/3053)
and [BEEP](https://opencryptology.org/2026/2930) suggest paying for extra
out-of-domain evaluations to prune candidate lists. Going from 58 to 56
queries frees about 1,792 expected bytes at fixed shape. A design sending
two 40-byte values per extra sample can afford only 22 such samples across
all levels before paying for their authentication. The original bit-table
list bound also enters the batching error. It must be addressed independently.

A larger departure would make each 64-word leaf one folded Reed–Solomon
symbol. At rate 16,385/2²³ and list size 48, [Chen and Zhang, Theorem 1.3](https://arxiv.org/abs/2408.15925)
gives the agreement expression 1 − (48/49)(1 − 64·rate/17) ≈ 0.02761.
If we could transfer it to lossless mutual agreement, 50 queries would
suffice for the 255-bit query term. Charging all 64 symbols leaves about
5.2 kB to link the blocks to the scalar terminal polynomial. That transfer,
the replacement evaluation domain and the hiding argument are open.

### What now runs

* The [anchored SemVM book and measured workloads](../../panzk/docs/WORKLOADS.md)
  exercise two separate proofs and a shared-witness invocation, with two
  different opening schedules. Independent private-wallet aggregation remains
  a distinct target. [ANNULAR](https://opencryptology.org/2026/2596) offers
  a useful example of private leaves and transparent recursive joins.
* The [fixed payment prototype](../../dreggference/crates/dreggference-wire/src/cohort.rs)
  uses one selector, two SHAKE256 calls with a common 48-byte secret, and a
  48-byte output commitment chosen by the recipient. The nullifier also
  includes the absolute slot, so adding rows does not change it. The proof
  transcript binds scope, prefix digest, nullifier, output and terms digest.
  The verifier must check the terms and authenticate the prefix. A caller
  must spend the nullifier and create the output atomically.
* [CohortPayment.lean](../../panzk/lean/PanZk/Authmesh/CohortPayment.lean)
  checks the abstract relation, including singleton availability given an
  authenticated prefix, replay conditions and conservation of note count.
  [EvmCohortPlan.lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmCohortPlan.lean)
  checks the conditional opening bound. Neither theorem establishes the
  cryptography or equivalence of the Rust circuit to the abstract ledger.

| Funded rows | Native proof | Of which opening | Packed packet | Packet calldata floor | Standalone prefix check |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 72,992 B | 56,512 B | 73,241 B | 2,936,420 | 25,318 gas |
| 16 | 73,472 B | 56,992 B | 74,441 B | 2,984,390 | 52,840 gas |
| 64 | 74,048 B | 57,568 B | 77,321 B | 3,098,060 | 144,730 gas |

All seeded cases use the same 3,248 B rows and framing plus 13,232 B for
the two permutations. Even eliminating most hashes from the relation saves
little when the proof is dominated by the opening. A singleton has no sender
anonymity. The [prefix probe](../../dreggference/evm/test/CohortPrefix.t.sol)
assumes a publisher, at about 43,900 gas per new digest in separate calls.
It shares a known-answer vector with Rust. The packet is illustrative, with
an 8-byte start, one-byte count, 192-byte statement, public rows and proof.
It omits call framing, terms preimage and note delivery. The two gas columns
cannot be added to obtain a transaction cost.

```sh
export COHORT_FIXTURES="$(mktemp -d)"
DSIG_THREADS=2 cargo test --offline -j2 -p dreggference-wire --lib --features evm-proof cohort:: -- --nocapture
python3 dreggference/scripts/cohort_budget.py "$COHORT_FIXTURES"
(cd dreggference/evm && forge test --offline --match-path test/CohortPrefix.t.sol -vv)
```

### Where a different primitive might pay

The direct lattice comparison must include the newer
[SLBZ v2](../../dsig-v2/crates/dsig-compress/src/labinius71.rs) hiding path.
A Standard128 size estimate for 2²⁰ standalone bits gives 148,941 B,
including 119,939 B in OuterLab. Holding other costs fixed, the replacement
terminal must come in below 42,982 B to beat the seeded Quarter opening.
This is a shape estimate for a different workload. The more promising
comparison may be [memory snapshots and recovery](tensor-openings.md).

For a new full proof system, [OneVec](https://opencryptology.org/2026/3220)
measures 15,017 B for a SHA3-256 preimage with a 32-byte secret in the
classical random-oracle model. The reusable idea is to retain only the
output words consumed by later constraints. Test shorter permutation
segments after projecting final outputs and deriving input lanes from the
existing wiring. Preserve every capacity word needed by an intermediate
sponge state. Measure the real aligned mask bank before accepting a saving.
