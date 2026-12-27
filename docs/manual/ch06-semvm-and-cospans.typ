#import "_style.typ": *
#import "_diagrams.typ": *

= The semantic virtual machine <ch-semvm>

What should Bob ask Alice to prove? A program can debit 500 units successfully while reading a different treasury's balance. A verifier of the semantic virtual machine (`sem_vm`) must identify the program, state and result it intends to accept. #link(<app-iops-proximity>)[Appendix B] develops the underlying protocols.

== Reading a SemVM statement

A *book* defines regions of 64-bit computation and their effects. Lean's `encodeSemBook` writes metadata, constraint rows and ports in `SVB7` format. Rust loads the book as a `SemVmProgram`. State books (`SVS1`) and root-bound books (`SVR1`) wrap an `SVB7` book with plain and oblivious entry circuits. The 48-byte program digest covers the entire selected file, including those entries. Verification also needs the layout and the constraint evaluations at challenge points.

#spec-card(
  "One public invocation",
  tag: "SemVmStatement",
  purpose: [Check the result of entering a particular region with a particular request.],
  inputs: [`entry_region`, `arg0`, `arg1`, `fuel_limit`, four words of `pre_root` and any state entry arguments (`args`). The transcript also binds the book digest, effective sponge domain and rounds, trace shape and channel topology.],
  outputs: [`ret0`, `fuel_out`, `outcome`, four words of `settled_root` and any state entry outputs (`outs`).],
  law: [On success `RetWord` returns `[ret0, 0, 0, 0]`. In `ArenaHashPtr` two cells at `p` and `p ^ 1` supply the four words. The entry determines how to find `p`. On `Trap` or `OutOfFuel` the settled root equals `pre_root` and state outputs are zero.],
  refusals: [Pin the opening protocol and profile. A trap can have a valid proof. A payment receiver requires `Ok`.],
  proof: [panzk-zkvm/src/sem_vm.rs · StateRootMode, statement_bytes],
)

=== Authenticating the starting heap

The Arena is an immutable array of two-word cells. For each enabled read the proof must exhibit the requested pair at that index in one consistent heap. Allocation constrains the contents of the named cells. The interpreter uses a bump allocator. The generic relation leaves allocation freshness to the book.

The root mode says how to return a result. To tell what the proof establishes about the starting heap, check the entry as well.

#manual-table(
  (78pt, 1fr, 1fr),
  [*Entry*], [*How it uses the starting root*], [*What a successful call returns*],
  [Pinned (`SVB7`)], [Only the failure path uses `pre_root`. The book must bind any prior state some other way.], [A return word or the hash record at `p = ret0`.],
  [State (`SVS1`)], [The root call carries `pre_root` followed by `args`. The book must open that root.], [The cell at `ret0` holds `(p, outs)`. The entry reads the hash record at `p` and the declared number of words from the output list.],
  [Root-bound (`SVR1`)], [The entry reads the hash record at `arg0` and `arg0 ^ 1` and checks it against `pre_root` on every outcome.], [The hash record at `p = ret0`. The book must authenticate the data it reads under the starting root.],
)

For a large tree the book can rehash the accessed paths, binding untouched subtrees by their sibling digests. In `SemVmRootBound.lean`, `root_bound_trace_sound` needs a contract that establishes the program's traversal, together with the lane, link, entry and sponge checks. In `SemVmState.lean`, `state_entry_contract` connects a successful state entry to the region contract with its carried inputs. The following example uses the pinned entry.

#example-box("The first transfer after a restart")[
  `tests/sem_vm_payment.rs` scales the treasury down to a payer with 100 and a fixed recipient with zero. Each transfer costs one unit. Paying 17 leaves the state $(82,17,1)$ in payer, recipient and fee order. Bob retains its digest $s$. A subsequent payment of 23 should leave $(58,40,2)$ with digest $t$.

  The book hashes a domain word, the three counters and four owner words to obtain each account digest. For this Keccak256 registration the receiver asks for entry 0, arguments $(23,0)$, fuel 2, fallback $s$, return pointer 4, remaining fuel 0, `Ok` and settled root $H(s,t)$. The two digest arguments to $H$ make exactly eight words. The receipt supplies $t$. The receiver computes the pair hash itself.
]

#block(breakable: false)[
#counterexample-box(
  "A genuine proof for 83",
  [The second prover starts with 83 and the same recipient and fee counter. It supplies the requested fallback $s$ and ends at 59. Verification of the prover's own statement succeeds. Bob's statement uses $s$ for the account with 82 inside the pair hash, so the very same proof fails. A separate test, `two_payments_independent_or_shared`, rejects a changed fee counter, order or successor.],
  src: "tests/sem_vm_payment.rs · fallback_does_not_authenticate_the_initial_heap",
)
]

After verification, consuming $s$ is still a host operation. The checkpoint protocol in #link(<ch-anchors>)[Chapter 5] consumes one predecessor pin. The payment book has public amounts and a fixed recipient. To apply this pattern to the 500-unit stipend, bind the intended asset, payee, method and authority, then supply Bob's actual note and its opening. The arithmetic example ends at an account digest.

== From one invocation to many regions

A region has a `WordSystem` and effect ports for operations such as calls, Arena access, one-block hashing, $64 times 64$ integer products and arithmetic in $FF_(2^320)$. An activation uses the width of its own region. A rarely invoked sponge therefore need not widen every arithmetic row. The public shape can reveal which regions were used.

With a dynamic trace shape the prover pads $n_k > 0$ activations of region $k$ to a power of two with disabled lanes and omits regions with no activations. A fixed `CondSClkEnvelope` reserves lanes for every region and evaluates padding inputs even for an untaken branch. In `tests/sem_vm_v2.rs` the counts `[1, 1, 0, 2]` and `[1, 0, 1, 7]` both occupy `[1, 1, 1, 8]` lanes. Publishing the same shape costs eleven lanes for either run. The envelope also sets the fuel bucket used to report remaining fuel.

The transparent and OuterLab71 paths use a common `RaggedSimdWordAndCo` argument across the active regions. A rank-one reduction lets the verifier check each active region's static equations once, with additional work logarithmic in the lane count. Initialization, opening checks and links have their own costs.

=== What ties a reply to a call?

The basic record has eight words. A call can also carry extra inputs.

```
enable   region   arg0   arg1   fuel_in   ret0   fuel_out   status
```

An ordinary call uses a committed one-hot pointer to select a record in the callee table. An adjacent call uses the next lane in its own region. A row-zero call fixes the head of a chain. These links must agree on the arguments and the reply, including status and remaining fuel. In a satisfying trace of the compiled book, every enabled subcall descends in fuel. A region whose cost exceeds its input fuel takes the exhaustion branch.

Arena ports and ordinary one-block sponge ports also use record lookups. Each enabled sponge lookup links eight input and four output words to one instance. The transparent path can use `KeccakSponge1BlockCo`. The hiding path proves the corresponding word circuit. The book specifies which path and root the instances establish. The cost of a lazy Merkle traversal includes the padding for its hash table, or the full capacity reserved by an envelope.

#invariant-box(
  "What a region contract buys",
  [In `SemBookWP.lean` the author supplies a contract for each region and proves that each region satisfies it. `checkBookAnchors` checks costs, identifiers, entry presence, chain heads and lookup restrictions. Given these premises and a successful semantic execution at the specified entry, `prove_sembook_sound` derives the entry contract. The pinned circuit version needs satisfying word and field lanes, enabled call, heap, sponge and table checks, and an enabled successful entry linked to its root record.],
  src: "PanZk/Zkvm/SemBookWP.lean · prove_sembook_entry_circuit_sound",
)

`SemBWP` and `OpsBWPEnv` help discharge the region proofs by working backward from the required postcondition. Loading a well-formed book alone establishes no payment contract. For the second transfer above, inspect whether the contract mentions the two account digests and whether the consumer reconstructs that same public result.

=== Guarded memory and typed portals

The RV64 experiment runs a small ELF guest through `rv64im_gpt_mmap.sembook`. Guarded page table translation distinguishes mutable Twist RAM, mapped proof data and a `MmapSemanticPortal` entry. A portal invocation takes two arguments and returns two words. The trace builder supports one distinct portal tuple, allowing identical invocations to reuse it. The example accelerator hashes its identifier, arguments and the two halves of their product.

`verify_rv64_elf_gpt_mmap_zk` pins the program and page table digest, input register, initial memory root and proof profile. It checks a Twist continuation, the SemVM result with its ordered event digest, and a `.zolean` certificate about the mapped object against the requested environment and goal. Its sole export must match the mapped commitment in the SemVM result. In the example that environment holds one entry, an axiom about the digest of the mapped words, so the certificate shows the link between the guest's page and a proposition and says nothing else of the words. A remaining obligation is equality between SemVM's memory event stream and the individual Twist cycles. Matching boundary roots alone cannot authenticate the value of every load.

== Hiding an execution

A transparent `BinPcs` opening, an OuterLab71 wrapper and a hiding slab proof have distinct verifier interfaces. The hiding interface runs the word, field and link checks over committed segments. The receiver selects the protocol and parameters before decoding. A smaller receipt is useful only if it opens the same requested relation under an acceptable profile.

=== Which receiver ran?

For a hiding slab circuit, `verify_slab_circuit` uses the Rust receivers. To require the receivers compiled from Lean, call `verify_slab_circuit_by` with `Receivers::Lean`. A plan with lookups or call coprocessors is unsupported there. The convenience function `verify_slab_circuit_compiled` tries Lean first, retries in Rust only on `Unsupported(COMPILED_RECEIVERS)` and returns the receiver that succeeded.

In `FlatCHidEnd.lean`, `accepts` assumes sound operations, a successful evaluation and a bank satisfying the fold. It gives agreement with the model or one of two challenge exceptions, `FoldMiss` and `ProductMiss`. A separate distinction matters for PIOP proofs. Lean's `PiopZkVerifier.lean` checks zero, inverse and channel claims separately up to the openings. Rust's `zk/unified.rs` rejects those separate proof fields and replays a single masked sumcheck. Applying a result about the separate transcript to this encoding requires a correspondence proof.

=== Padding in characteristic two

The uniform opening protocol (`ZKU1`) masks the information revealed by opening queries and sumcheck rounds. Over a binary field additive inverses equal the original elements. A mask that relies on opposite signs to distinguish terms can vanish identically. The implementation uses characteristic-two masking and reserves independent padding for the opening.

One constraint in $FF_(2^320)$ couples five coordinates over $FF_(2^64)$. With one data row and fewer padding positions than queries plus five, the joint map cannot cover all query and coupling values. A nonzero linear functional cancels the pad. If the query rows are independent, this functional involves the coupling. For instance, 64 padding positions and 59 independent queries leave five dimensions. This necessary dimension check leaves a further question. Does the actual map reach the required values simultaneously?

#invariant-box(
  "Hiding the modeled view",
  [`uniform_whole_proof_prhl_zero_dist` couples the distributions for two valid witnesses with the same public statement and fixed verifier coins. Its hypotheses include a tape codec and reachability conditions for the fibers, stage, early kernel and claim coupling. Under those hypotheses the modeled views have distance zero and the probability of non-abort agrees. The retry corollary concerns that probability. It gives no wall-clock bound.],
  src: "Dsig/Crypto/UniformZkWholeProofHvzk.lean",
)

The trace shape, public statement and encoded length can remain visible. Sharing a child across parents also creates correlated observations. Claiming privacy for such a history requires a joint argument covering all openings, masks and reuse visible to each participant.

=== A query the verifier can recover

In a hidden claim batch, let $M(y)$ be the committed multilinear after the six lane challenges $rho$. The verifier's query is
$ K(y) = sum_i c_i "lane"_i(rho) "eq"(z_i,y). $
Each sumcheck fold specializes the low variable of both $K$ and $M$. The final pair is $K(r), M(r)$. The prover can use that weight immediately, even when it is zero. A later receiver derives the weight independently from the registered claims and transcript. Alice can leave without maintaining a service to answer another query.

The CPU prover in `claim_batch.rs` stages terms on blocks of eight to 64 words, capped by table size. It groups terms by support and folds all of $M$, including reserved randomness. Later parallel rounds split the output tables into jobs of 2,048 entries.

The earlier Everyday80 comparison in `docs/notes/panzk-query.md` used 2,048-word routing blocks. The paired payment of 17 and 23 reached two of sixteen blocks. With fixed test seeds both implementations produced the same 148,344-byte proof. Median batch time went from 1.394 to 1.037 ms on two CPU threads. Proving the complete leaf took 65.55 ms after the change. These figures measure that earlier implementation on one leaf.

== What travels with a proof?

A receiver may be asked to check a batch of related claims, a sequence split into shards, or a result with several parents. Each shape has a different rule for discharging dependencies.

#manual-table(
  (76pt, 1fr, 1fr),
  [*Shape*], [*Work shared*], [*Receiver's obligation*],
  [Matrix fold], [Combine deferred evaluations by public matrix identifier. The ordinary `prove_batch_zk` builder checks children on the host and passes an empty sumcheck list to the folding circuit.], [Pin the ordered child digests with `verify_batch_zk_for_children`. Check the parent and decide each folded root against the registered matrix oracle. Account for the original child checks.],
  [Shards], [A common read-only environment and a product of boundary factors connect continuations.], [Check the environment, contiguous indices and each shard under the chosen policy. Compare the supplied ingress and egress with your own request. A commutative product alone loses order.],
  [Proof DAG], [Verify a shared ancestor once when branches meet. Each node binds the ordered parent ports and its own export.], [Pin the domain, allowed sources, expected tip and budget. Check every supplied certificate and require each parent index to name an earlier matching export.],
)

=== A shared ancestor with a balance

In `dag_pcd.rs` the Standard128 diamond begins with 100. Branches add 50 and 75. The merge adds 25. `verify_node` checks the merge's local relation on committed parent inputs. `verify_linked_dag_frontier` checks all four certificates and four edges. Both checks accept this graph. The merge opens privately to 350. The book sums *paths*, so the initial 100 reaches the merge twice.

#figure(
  diagram(
    spacing: (14pt, 14pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((1, 0), fill: rgb("#eaf0f6"), inset: 5.5pt, corner-radius: 4pt, width: 132pt)[
      #set par(justify: false, leading: 0.42em)
      *Source*\
      #text(size: 7.2pt)[100 units available\ Send 60 to A and 40 to B]
    ],
    node((0, 1), fill: rgb("#eef4fa"), inset: 5.5pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *Branch A adds 50*\
      #text(size: 7.2pt)[Path sum 150\ Available 110]
    ],
    node((2, 1), fill: rgb("#eef4fa"), inset: 5.5pt, corner-radius: 4pt, width: 126pt)[
      #set par(justify: false, leading: 0.42em)
      *Branch B adds 75*\
      #text(size: 7.2pt)[Path sum 175\ Available 115]
    ],
    edge((1, 0), (0, 1), "->", label-side: left, label: text(size: 7.0pt)[`48 B` port]),
    edge((1, 0), (2, 1), "->", label-side: right, label: text(size: 7.0pt)[`48 B` port]),
    node((1, 2), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 175pt)[
      #set par(justify: false, leading: 0.42em)
      *Merge adds 25*\
      #text(size: 7.2pt)[Path sum $150 + 175 + 25 = 350$\ Available $110 + 115 + 25 = 250$]
    ],
    edge((0, 1), (1, 2), "->"),
    edge((2, 1), (1, 2), "->"),
    node((1, 3), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 220pt)[
      #set par(justify: false, leading: 0.42em)
      *Receiver checks the allocation*\
      #text(size: 7.2pt)[Match every opening and approved delta.\ Require one sink and no stranded units.]
    ],
    edge((1, 2), (1, 3), "->", stroke: 0.9pt + rgb("#2f6b3c"), label-side: right, label: text(size: 7.1pt, fill: rgb("#2f6b3c"))[private openings]),
  ),
  caption: [Two readings of the same diamond. The cumulative value in the private opening counts paths. A receiver with private openings and an authorized allocation can also check conservation.],
) <fig-dagpcd-diamond>

`verify_resource_frontier_with_budget` checks the linked graph and the private openings against a separate allocation map keyed by export. The diamond test calls its accounting step, `account_verified_frontier`, after checking the links. In @fig-dagpcd-diamond A spends 60 of the source and B spends 40. Their available balances become 110 and 115. The single sink receives 250. Allocating 100 to each branch fails, as does leaving one unit behind or changing the approved merge delta to 26.

`DagPcdBushelCut::verify_current` also compares the host identity, journal head, sink and amount to an independently pinned request. The caller must serialize the decision with its effect. To exclude the same spend across two separately valid graphs, both need to consume the same right on a shared ordering service.

=== Conditions for proof-carrying data

The strongest useful reading of a root certificate is that *every reachable assertion has its intended meaning*. To obtain it, fix the registry and meanings, identify one verification event per vertex, and extract a log with ranks decreasing along every dependency. At each vertex acceptance must imply the local check and acceptance of the exact ordered imports. The local semantics must turn valid parent claims into the claimed result.

`GuestInduction.Log.sound` proves this implication by rank for the claims in its model. The alternatives to semantic validity are a reachable local failure or distinct openings with equal commitments. Connecting this theorem to serialized receipts requires an extraction argument for the transcript, equations, matrix and bank queries and openings. Under a bound of $2^(-148)$ per event, a union bound over at most $2^20$ distinct events gives $2^(-128)$. The linked verifier's `ZERO_LOSS_128_1M` budget enforces the `Qrom148` profile and node count. This calculation assumes the event bounds and leaves collision costs separate.

=== Which histories can a fresh receiver check?

#manual-table(
  (100pt, 1fr, 1fr),
  [*Registration*], [*What the receiver gets*], [*Limits on use*],
  [SemVM journal in the test build], [Registered books and mode, independently retained 36-byte head (count and digest), and the latest variable-size receipt. The guest checks one opening at genesis and two on append.], [The issuer still performs native checks and prepares matrix claims. Two statements may both start at 100. The ordered list alone grants no right to advance an account.],
  [Hiding payment checkpoint], [Native checks reconstruct each new statement from the previous root and proposed successor. A 68-byte image retains the head and current account. Keep its 32-byte pin separately.], [Native leaf verification guards publication even in the recursive comparison. The registration, openings and signatures have separate costs.],
  [Transparent `EndpointIvc`], [The registered transition embeds payment equations, hash links and predecessor verification. A fresh verifier checks the final frame against genesis, count and expected frontier.], [The key fixes entry shapes and block width. The payment registration uses TurboSHAKE12. The receiver still chooses the operations and orders publication.],
)

The endpoint compiler also admits bounded repeated reads and conditional allocations via `register_with_arena`. For a bounded call tree, `CallRelation::compile` starts with no cells. `compile_read_only` allows traps and existential input cells. `require_success` constrains every root invocation and `fixed` pins the initial cells as well. For calls interleaved with allocations, `projected` takes a public route and constrains a successful activation’s raw reply. #link(<ch-compiler>)[Chapter 17] follows the compiler and #link(<ch-recursion>)[Chapter 18] follows a complete transparent payment history.

== Blinded 48-byte cospan cuts

Suppose the treasury must prove a valid payout and a separate eligibility rule on the same note. Write the two relations as $R_A(x,y)$ and $R_B(y,z)$. Their composite asks for *one* $y$ satisfying both. The open interfaces form a cospan. Matching the boundary valuations gives the pullback of the two sets of solutions. The two engines can use different fields as long as they agree on the encoding and each proves its own relation to the boundary.

#example-box("What Bob would require for a private stipend")[
  For `Cell (7, 1)` choose a schema committing to the note commitment, deposit index and pool scope. The treasury proof must derive this payload from its actual payout of 500 units of asset 7. A separate eligibility proof must derive the same payload from the deposit it checks. Bob pins both policies, verifies both proofs and checks the entire common port. This is a design for joining the two claims. The payment book above supplies neither a deposit witness nor an eligibility proof.
]

#figure(
  kind: image,
  stack(dir: ttb, spacing: 10pt,
    diagram(
      spacing: (10pt, 10pt),
      node-stroke: 0.7pt + luma(60),
      edge-stroke: 0.85pt + rgb("#1f4e78"),
      node((0, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
        #set par(justify: false, leading: 0.42em)
        *Exporting relation*\
        #text(size: 7.2pt)[
          Check the treasury transition.\ Derive the note payload.\ Bind the export before challenges.
        ]
      ],
      node((1, 0), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
        #set par(justify: false, leading: 0.42em)
        *Blinded Cospan Cut*\
        #text(size: 7.2pt)[
          `DRGLINK/BUS/v1` $C$\
          Same schema and salt\ Same four payload words
        ]
      ],
      node((2, 0), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
        #set par(justify: false, leading: 0.42em)
        *Importing relation*\
        #text(size: 7.2pt)[
          Check the eligibility predicate.\ Derive the note payload.\ Bind the import before challenges.
        ]
      ],
      edge((0, 0), (1, 0), "->"),
      edge((2, 0), (1, 0), "->"),
    ),
    bitfield-ruler((
      (32, [$l_0,l_1,l_2,l_3$], [`256-bit prefix`], rgb("#eaf0f6")),
      (16, [$h_0,h_1$], [`128-bit suffix`], rgb("#fdf8f2")),
    ), unit-name: "B", total-width-cm: 15.8),
  ),
  caption: [Proposed interface for the two stipend proofs. Each side must constrain its own opening and bind the public port and its role before drawing challenges.],
) <fig-cospan-cut>

=== The word encoding

In `dsig-field/src/drglink.rs`, $H$ is a one-block TurboSHAKE256 operation on eight little-endian words with domain byte `0x1f`. Let $A$ and $B$ encode `DRGLINK/` and `BUS/v1\0\0`. The schema $d$ is one word. The payload $p$ and salt $s$ are four words each. The final 6 in the first block binds the output width.

$ u &= H(A,B,d,s_0,s_1,s_2,s_3,6), \
  l &= H(u_0,u_1,u_2,u_3,p_0,p_1,p_2,p_3), \
  h &= H(A xor 1,d,p_0 xor s_0,p_1 xor s_1,p_2 xor s_2,p_3 xor s_3,l_0,l_1), \
  C &= (l_0,l_1,l_2,l_3,h_0,h_1). $

For a private interface choose a fresh secret random salt. A public context in that field, as in the synchronous actor example, provides domain binding and leaves a small payload guessable. The hash function accepts the words it receives. Salt generation and checks belong to the calling protocol.

#invariant-box(
  "What equality buys",
  [`drglinkBusCommit48_or_collision` proves that equal concrete ports give equal schema, payload and salt or a collision among the sponge inputs. If the payload itself is a digest, binding the underlying record takes another argument. In the separate model with 50-byte anchors, `blindedPort_compose_or_collision` starts with two accepted legs including witnesses, relation proofs and openings. It yields a common witness or a collision. The concrete verifier for each leg must establish those premises.],
  src: "PanZk/Bushel/Spec.lean · Dsig/Category/BlindedPortZk.lean",
)

A port is useful only for the question it binds. In particular, the same digest can serve two readers of a theorem. Bob's spend additionally needs the single-use check in #link(<ch-anchors>)[Chapter 5] and the private material he will use after Alice leaves.

#block(breakable: false)[
== Field and ring substrates

The arithmetic behind the interface affects both prover cost and the verifier a host can run. The notation `Fp61` here denotes the prime in the third row. The nearby Mersenne prime $2^61 - 1$ is a different field. See #link(<appC-cyclotomics>)[Appendix C] for the ring constructions.

#manual-table(
  (99pt, 1fr, 1fr),
  [*Substrate*], [*Arithmetic*], [*Example use*],
  [Binary tower], [$F = FF_2[X] slash (X^64 + X^4 + X^3 + X + 1)$\ $E = F[Y] slash (Y^5 + Y^2 + 1)$], [SemVM uses XOR for addition. An element of this extension has five 64-bit limbs. Carryless multiplication helps compute base-field products.],
  [Goldilocks], [$p = 2^64 - 2^32 + 1$\ $E = FF_p[X] slash (X^5 - 3)$], [The earlier zk-Hem v2 used this quintic for blinding. The WHIR implementation uses the next row’s quintic.],
  [`Fp61` and `Ring71`], [$p = 127 dot 2^54 + 1$\ $FF_p[X] slash (X^5 - X - 5)$\ $FF_p[X] slash Phi_71(X)$], [OuterLab71 and matrix checks use the transform-friendly arithmetic. The cyclotomic quotient supports lattice constructions and adaptor protocols.],
  [Other rings], [BabyBear $15 dot 2^27 + 1$\ Mersenne $2^61 - 1$\ Pikku uses 49-bit lanes.], [Examples include matrix proof experiments, tree RAM and packed EVM arithmetic respectively.],
)

]

#block(breakable: false)[
== Checking a binary-field operation on the EVM

The EVM offers integer `MUL`. A binary polynomial product needs the parity of every coefficient. For example, $3 times 3 = 9$ as integers, while $(1 + X)^2 = 1 + X^2$ gives the word 5 over $FF_2$.

#example-box("Multiplication with spacer bits")[
  Separate each 64-bit operand into five masks by bit position modulo five. The longest mask keeps every fifth position from 0 through 60. In the product of two masks at most 13 terms meet at one position. The count fits in four bits, and the next active position is five bits away. Keep the low bit of each count, XOR the 25 partial products and reduce the result modulo $X^64 + X^4 + X^3 + X + 1$.
]

`Zku1SemVmVerifier.bin` exposes `gf64Mul` and `extMul` alongside `keccakP12`, duplex transcript operations, addressed leaf and node hashes, Merkle path checks and `binPcsRoundChain`. The last operation replays a chain of sumcheck rounds. A client must still authenticate the input transcript, verify the other opening conditions and check the application statement. The contract has no full SemVM receipt entry point.

In `Dreggference/Evm/Zku1SemVmVerifier.lean`, `zku1Prog_refines` relates the exit observations of successfully compiled code running in Jaune with an empty initial stack to the DSL evaluation. Separate known-answer tests compare particular arithmetic, transcript and path results with Rust. To rely on a chain payment, identify the verifier the paying vault actually invokes and the state it updates.
]
