# Sharing public verification across independent payments

A relay checked the public maps of two existing Everyday80 Chrome proofs
jointly on local Osaka. The native statement, proof and field representation
were preserved. It used public bytes only. Each bank, terminal equation and
opening was then checked independently.

| Same two proof files | Gas | Calls | Calldata |
|---|---:|---:|---:|
| Separate verification | 202,938,462 | 18 | 768,136 B |
| Shared public maps | 161,463,246 | 15 | 743,548 B |
| Difference | −41,475,216 (20.4%) | −3 | −24,588 B |

The joint preparation and six arithmetic pages cost 74,848,426 gas.
The two independent final paths cost 86,614,820. The control files are a
77,072-byte transfer and a 76,880-byte public-fill withdrawal. These are
independent verifier inputs with different statements and transcripts.
They do not form one funded ledger history. The joint contract has a zero
vault and issues no payment authorization. Deployment cost 26,801,012 gas
separately.

All 578 derived coefficients and the residual for each child matched its
ordinary Rust verifier. Both openings passed. Changed answers, a changed
quotient coefficient, and a false answer with a freshly recomputed quotient
were rejected. The ordinary one-proof Osaka replay also passed after
factoring the test harness. The experiment still costs far too much for
the intended payments.

## The shared obligation

The arithmetic compiler exposes 23 public results before expanding the
hidden bank. They comprise five word/wiring results, seven Keccak weights,
six iota shifts, two pointer results and three layout transfers. This
subgraph uses only addition and multiplication in GF(2^320). A topological
degree calculation gives total degree at most 45. Constants have degree
zero. Public inputs have degree one.

The intermediate evaluation point can be an arbitrary field point. It
need not be an honest Fiat–Shamir transcript. Both endpoint points and
all 23 answers are bound before the batching challenges. Each child still
uses its own original challenges and proof messages to reconstruct its
bank. This shares a public polynomial calculation without changing the
underlying proof system.

Let F have 23 outputs and degree at most D=45. Bind x0,x1,y0,y1, then
sample beta. Define

    G(X) = sum_j beta^j F_j(x0 + X(x0+x1))
    L(X) = sum_j beta^j (y0_j + X(y0_j+y1_j)).

For honest endpoints G+L vanishes at zero and one. The prover sends the
44 coefficients of Q=(G+L)/(X(X+1)). Sample t after Q and check

    sum_j beta^j [F_j(x0+t(x0+x1)) + y0_j+t(y0_j+y1_j)]
        = t(t+1) Q(t).

The supplement is 46 alleged answers and 44 quotient coefficients,
3,600 bytes. The implementation binds the program digest, ordered child
prefix hashes and answers before beta, and the quotient before t. Each
challenge uses 256 low bits of the existing field. Neither is added to
the native proof transcript.

With fixed incorrect endpoint answers, projection can hide the error for
at most 22 beta values. Otherwise the final nonzero polynomial has degree
at most 45. Independent uniform sampling from a 2^256-element subset thus
gives an interactive bound of 67/2^256. This assumes the specified timing
and enforced degree bound. Fiat–Shamir, quantum random-oracle access,
adaptive attempts and composition with the native proof require further
analysis. This experiment has no certified security-tier claim.

This is a one-shot pair check. Recursive accumulation needs a relation for
pending claims and a terminal decision. Increasing the batch size increases
the interpolation degree and prover work. Public-map sharing also leaves
each native opening and row functional to pay for.

## Literature and implementation correspondence

The local archive is ~/archive/IACR-eprint-mirror. I reviewed its December 15
catalog and saved paper revisions. The live web opener failed. The PDFs
needed for this experiment were already in the archive, ~/paperbin or /tmp.

* Holography accumulation separates witness openings from public computation
  polynomials. Sections 1.1–1.2 discuss earlier line accumulation and a
  terminal decider based on homomorphic matrix commitments. Our existing
  carried_public.rs folds registered matrix claims and evaluates the final
  public matrix directly. That last evaluation still needs to be charged.
  [Paslis et al., 2026/538](https://eprint.iacr.org/2026/538).
* Akita setup deferral provides a full/deferred verifier replay condition.
  It preserves the native verifier while replacing public setup answers
  with pending claims. Table 1 measures 7.42 billion to 1.03 billion guest
  cycles for two children, with pending claims discharged at the root.
  The analysis is for classical adversaries in the random-oracle model.
  [Khajehpour et al., 2026/3289](https://eprint.iacr.org/2026/3289).
* Accordion uses one-shot polynomial folding and a separate decider.
  Section 4.1 explicitly distinguishes its output relation from a
  recursively foldable accumulator. Its concrete Plonk/KZG decider is a
  separate instantiation. Our relay has the public data required for line
  interpolation and needs no original payment witness.
  [Balbás et al., 2026/2160](https://eprint.iacr.org/2026/2160).
* ListFold improves opening tradeoffs for foldable codes. Theorems 2–3
  impose evaluation-prefix and candidate-consistency conditions. Sharing
  a Merkle root does not automatically establish consistent adaptive
  openings. This experiment retains each original opening.
  [Cascudo et al., 2026/3188](https://eprint.iacr.org/2026/3188).
* FUSE's full PDF was already at /tmp/dregg-recurs-3324.pdf. Lemma 7.1
  links raw operands to proximity-tested encodings using existing folds.
  Both commitments precede the challenges and sample positions must be
  independent. Its Reed–Solomon and algebraic-group instantiation needs
  a separate argument before transfer to our binary PCS.
  [Lee et al., 2026/3324](https://eprint.iacr.org/2026/3324).

Saved PDF SHA-256 prefixes are 0ee4ff2883fbc8d0 (538),
dfc316d7eab7d70a (3289), d9d42b983f325f0e (2160),
fb78a4ceae60ba90 (3188, previously recorded) and 6f75c2e45718c3229 (3324).

## Reproduce and next question

Use the browser fixtures from joined-row.md and a compatible warm
row-lab dsig-binfield library. The Rust helper builds outside the shared
target directory.

    DSIG_THREADS=2 python3 -B dreggference/scripts/row_accumulate.py \
      /tmp/dww-row-transfer /tmp/dww-row-withdraw \
      --rlib target/debug/deps/libdsig_binfield-06e621f831cb3f37.rlib --negative

The library filename depends on the machine and build. The pair driver
reuses the emitted Lean arithmetic runtime and closes local Anvil on exit.
The wallet still deploys the ordinary single-proof verifier.

A larger fixed-size batch requires pricing its terminal decision and all
remaining native openings, not extrapolating the two-proof saving. An
aggregator-independent exit must also identify retained proof data, root
transitions, nullifier effects and finality. At the December 15 13:36 UTC
quote of 0.758122594 gwei and $1399.855/ETH, this pair is about $171.35.
A $5 transaction allows roughly 4.7 million gas. The terminal proof must
address the complete spend obligation within that budget.
