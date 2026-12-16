# Scope of the malicious-security results

The phrase “maliciously secure” needs an adversary, transcript, statement and cost model. This table records the strongest result available for each construction. It does not label the full inference stack maliciously secure.

| Construction | Established result | Still required |
|---|---|---|
| Exact two-sided head | Lean honest completeness, optimal two-mask certificates for independent intervals, and five-probe false-matrix count | Authenticated hidden input, head weights, scales, ranges and exact contender openings; private setup and implementation agreement |
| Entire abstract inference | Lean first-wrong-projection bound, causal uniqueness, head composition, explicit binding term and fresh retry bound | Enforce every assumed local transition and the original public model in the concrete implementation |
| Grouped energy proof | Lean adaptive three-lane game with 20 tensor challenges and 25 interactive rounds with error below 2⁻¹⁶³, plus ordered child-process experiment | Proof-preserving Rust correspondence, trustworthy one-use preprocessing, secret unreleased challenges and full message-order enforcement |
| Hidden Catgrad registration | Lean quadratic algebra conditioned on extracted openings; near-tight root examples and 438-leaf extraction tests | Cryptographic generator relation assumption, hash-model correspondence and full composed proof review |
| Registration plus lookup | Written classical random-oracle joint reduction and same-statement extraction test | Machine-checked reduction, real oracle/implementation refinements and privacy composition |
| Same-answer model privacy | Explicit random-tape bijections for valid requests under fresh honest prover randomness | Bounds for accepting malformed client requests, efficient ideal simulation and any leakage beyond the specified byte transcript |
| Input privacy | Programmed-oracle input-proof controls and conditional encryption hybrids | Concrete assumption instantiation, retries, side channels, application behavior and decryption feedback |
| Public argmax and circuit proofs | Working group openings and adversarial tests | Concrete malicious security of the entire adaptive protocol and model registration; scalable verifier cost |
| Whole Bonsai replay | Separate-process regression and first-discrepancy tests catch actual substituted mixer values | A cheap succinct substitute for the full recomputation |
| Private memory | Raw-response check with a written first-bad-event bound and finite tests; cited UC protocol under its own assumptions | Concrete parameters and implementation; inexpensive private setup without weakening the theorem |

“Fresh” refers to the whole verification experiment. A provider that sees the probes before fixing a response can construct nonzero invisible errors. Repeating a valid ciphertext or certificate is also different from proving freshness or payment attribution. No protocol here can establish that a provider physically ran a specific implementation if it produces the same permitted outputs and valid evidence by another method.

See [the research synthesis](decision-research.md), [registration composition](registration-composition.md), [lookup privacy](lookup-privacy.md), [energy game](energy-game.md), [whole-model counterexamples](linkage.md), and [private-memory analysis](private-memory-security.md). Two setup/public-opening investigations hit session authentication failures and remain unfinished. The results here use scoped proofs and tests, not a full-service security audit.
