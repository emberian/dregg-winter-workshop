# Which child opening work can survive a recursive step?

The useful test from [Akita accumulation, Lemma 2, p. 19](https://eprint.iacr.org/2026/3289.pdf#page=19) is to replay the ordinary verifier with the same transcript. Replace selected evaluations with claimed answers. If a later decision establishes every answer, the replay must make the same decisions and generate the same subsequent queries. A commitment to the list of requests authenticates the list. It still takes a decision to establish the answers.

For SemVM, apply that rule to **public matrices identified by the registered book**. Keep each child's witness-dependent commitment opening in the proved relation unless a separate accumulation argument covers that opening. Neither paper below establishes that property for our binary PCS.

## ListFold and the lifetime of one committed object

[Cascudo et al., 2026/3188](https://eprint.iacr.org/2026/3188), Theorems 2–3, pp. 20–22 and Definition 12, pp. 29–31.

* Theorem 2 bounds interactive proximity error below the Johnson radius subject to the intermediate radius and list constraints. It adds per-fold terms to the probability of missing discrepancies along all query chains. Table 2 (pp. 22–23) prices the latter term using a Johnson estimate. The **83 versus 255** consistency queries are for 22 variables, rate 1/16 and a nominal 192-bit field. They are neither our query counts nor a complete security calculation. At four folds per oracle the authors report 3× smaller proofs than their Basefold at that point. Their evaluation can also be slower.
* Theorem 3 fixes the evaluation prefix immediately before the first folding challenge. This includes three out-of-domain points, the response lines and the first sumcheck polynomial. For list size L, dimension parameter d = log₂(k_M) and field size q, Eq. (2) bounds the chance of two candidates agreeing on the lines by binom(L,2) ((d−1)/q)³. This selects at most one candidate **for that prefix** outside the exceptional event. The extraction argument has random-oracle query access and uses rewinding.
* Definition 12's commitment binding concerns collisions between encodings of genuine messages. A malformed word can have several nearby messages. Separate evaluation prefixes under that same Merkle root may select different ones. A parent verifying two independent openings cannot infer that both queries concern one polynomial from root equality alone.

A possible experiment for simultaneous uses is to bind all queries and alleged answers before sampling coefficients, then reduce them to one aggregate evaluation relation with one prefix. For a fixed list of L candidates and independent uniform coefficients the extra false-aggregate term is at most L/q by a union bound, provided every candidate violates at least one fixed equation. This assumes all queries are known together. It gives no permission to reopen an object under another prefix after an owner departs. For that use, require a separate consistency argument, e.g. verified exact encoding or a proved persistent candidate selector across the admissible queries. Replaying a prefix that already depends on the first query does not prove that property for future adaptive queries.

Cost the layer Merkle paths, all three response lines per binary fold, the base oracle and hiding of the joint view. Section 4.4 counts t times the sum of the layer fiber sizes plus the base oracle before authentication. The benchmark supplies no QROM or SemVM budget.

## Akita and recurring public data

[Khajehpour et al., 2026/3289](https://eprint.iacr.org/2026/3289), Lemma 1 and Definition 9, pp. 12–16, Procedures 1–4 and Lemma 2, pp. 17–19.

1. The key specifies allowed schedules and compatible setup prefixes. Extending a query by zero padding is justified for nested prefixes **of the same setup stream**. Matching shapes alone do not license grouping.
2. Deferred verification still runs the input opening verifier. It records canonical setup queries and uses supplied answers for eligible direct folds. The output proof absorbs pending claims and batches them with its own fold-zero setup-product sumcheck. Procedure 4 replays using the first matching descriptor and requires every requested claim to occur in the output. The decider performs full verification. The empty accumulation proof refers to that separate message only. The accumulator itself includes a statement and proof.
3. Theorem 1 gives decision soundness. Section 6's PCD corollary and shared-opening knowledge results are constant-depth under additional hypotheses. The classical random oracle and lack of a zero-knowledge treatment are explicit on pp. 33–34. This is insufficient for an indefinitely extensible hiding QROM chain.

[Table 1, pp. 32–33](https://eprint.iacr.org/2026/3289.pdf#page=33) measures the first parent guest at 7,420,887,490 RISC-V cycles, then 1,025,956,477 with deferral and 768,129,217 with checked hints. The baseline parents ran without generating proofs because their padded domains exceeded capacity. In the hinted run the root used 878,639,938 cycles. Native verification discharged 16 remaining claims. Those are guest execution counts, with no conversion to serialized bytes.

The comparable binary mechanism is the [public matrix fold](../../dsig-v2/crates/dsig-slab/src/carried_public.rs) and [registry decision](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs). Derive each source from the child transcript in the relation, group by authenticated matrix identity and kind, enforce all source uses including multiplicity, then decide each final claim from verifier-owned data. A verifier accepting arbitrary host-provided sources could solve the right fold for the wrong inputs. Even a complete matrix fold leaves the private child openings.

## A concrete reduction for the hidden child opening

The [Lean query-phase book](../../panzk/lean/PanZk/Zkvm/SemVmQueryPhase.lean) already implements extensive binary opening checks. Its ordinary opening path in [SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs) differs from the hidden child's handoff. Search for `fold_bank_queries` followed by `uplan.verify_bound`. The opening digest binds parameters, aligned transcript state, commitment root and the code-point evaluation. The actual verification also consumes a transcript-derived sparse word claim. [Bound verification](../../dsig-v2/crates/dsig-binfield/src/pcs.rs) intentionally omits an extra absorption of that claim. The recursive relation must reproduce its derivation or prove an equivalent one.

There are only **two scalar contributions** from this functional in `verify_inner`. We can target both without allocating five weighted terms per slot in an intermediate table. Let the authenticated sparse queries in their original order be (c_js, v_j), with s a mask slot, and let λ be their batching challenge. Define b(s,l) as the [reserved bank address](../../dsig-v2/crates/dsig-slab/src/zk.rs) for limb index 5s+l. Write ζ for multiplication by the extension generator implemented by `mul_y`. The [UniformPlan](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs) moves the row index to the low f₀ bits of the code index. Given the verifier's terminal point r′ in low-bit-first order, move its first f₀ coordinates to the end to obtain u in table order. Then

    V = Σ_j λ^j v_j
    E_s = Σ_{l=0..4} ζ^l eq(u, b(s,l))
    W = Σ_j λ^j Σ_s c_js E_s

The equality follows from eq(r′, code_index(i)) = eq(u, i) and distributivity. For the single evaluation claim, add ηV to the starting scalar and ηW to the final weight multiplied by the low-polynomial evaluation. For m ordinary claims the factor is η^m. Derive V before the word sumcheck and W once r′ exists. Preserve λ before alignment when queries exist and η after lane absorption. Reproduce native bounds, absent-query handling and the all-zero-coefficient consistency check. A zero value alone never means the weight is zero.

The price is still five address evaluations per distinct used slot before sharing, plus visiting sparse terms. Computing each E_s once helps repeated slots. A transpose that materializes all E_s, or a new claim about them, must be charged separately. This only eliminates a candidate intermediate representation. It leaves all Merkle, folding, transcript, hidden ClaimBatch endpoint and Twist checks to establish.

A small algebra check used 896 synthetic GF(2⁸) cases (seed 31883289, AES polynomial, eight index bits, all seven nontrivial rotations, 128 cases each). An expanded code-order sum and the pulled-back expression agreed, including empty queries, λ = 0 and repeated cancelling terms. This checks the indexing identity only. The implementation test should compare both scalars, every challenge and the accept/reject outcome on actual hidden child traces with unchanged upstream inputs. Charge the resulting book, padded witness and full receipt before claiming a byte saving.

Sources checked against the December local mirror, SHA-256 prefixes `fb78a4ceae60ba90` (3188) and `dfc316d7eab7d70a` (3289).
