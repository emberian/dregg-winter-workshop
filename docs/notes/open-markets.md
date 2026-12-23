# What can a dark market expose to another market?

[When does a fill have to exist?](market-arithmetic.md) examines partial fills, participation churn, delayed allocation, incremental constraint evaluation and two mechanisms designed around their certificates.

[Which distinctions can change a decision?](decision-crossover.md) connects the market to Bonsai readout, with an experiment that certifies a private classifier and its downstream allocation in one proof.

[What does a promise leave undecided?](unassigned-rights.md) separates feasibility, a promised distribution and secrecy, with small examples pricing local autonomy in extra capacity and communication.

16 December 2026 · [Lean semantics](OpenMarket.lean) · [Private dispatch](epoch-mpc/hidden_elimination.py) · [Collaborative proof](https://github.com/emberian/dregg-winter-workshop/blob/d4e9847ea/dsig-v2/crates/dsig-dark-coord/src/bundle_proof.rs) · [Measurements](epoch-mpc/open-measurements.json)

Three experiments answer different questions. A single-pair market handled one million standing tickets. A solver privately selected routes for a network of 4,096 participants. A smaller three-role computation produced a publicly checkable proof for 64 decisions over five participant schedules. The larger runs have no such proof.

## Wiring, choices and observations

Consider a seller, a processor and a buyer who can trade only together. Another seller and buyer can trade directly. Both routes require the same permit.

    (sell 3) ── X ── (process 2) ── Y ── (buy 11)     surplus 6
       │
       ├── one permit available
       │
    (sell 1) ─────────────── Y ────────── (buy 6)      surplus 5

The permit is a single resource in both routes' feasibility tests. Duplicating it across two independently solved markets authorizes surplus 11 on paper and an impossible dispatch in the world.

* An **open hypergraph** describes which decisions touch the same resources. One offer may couple many ports. A port needs an asset, place and time, plus the relevant custody or authorization scope. The external ports remain available for further connections.
* A **hypercube** indexes tentative yes/no assignments. A finite menu per owner gives a product of finite domains. A solver can operate on those choices without enumerating the entire product.
* A **simplicial complex** describes a downward-closed family. A collection of nonconflicting whole routes can have that property. A balanced set of individual legs generally loses it when one leg is removed.
* A price histogram is an exact compression in the [single-pair rule](standing-positions.md) for finding a price. Even there, individual allocations require ranks and policy information.

There is precedent for representing optimization this way. [Montanari, Sammartino and Tcheukam](https://www.homepages.ucl.ac.uk/~ucacsam/publications/ehrig.pdf) develop compositional soft constraints and elimination. [Diamandis, Angeris and Edelman](https://arxiv.org/abs/2404.00765) describe convex network flow over hypergraphs. The workshop's [open hypergraph compiler](../../dsig-v2/crates/dsig-hypergraph/src/open_hypergraph.rs) represents computation wiring. The economic relation below still needs a checked lowering into such an execution representation.

## Which summaries compose?

In [OpenMarket.lean](OpenMarket.lean), a component admits signed boundary flow x at cost c if some allowed private plan realizes both. Pooling components adds flows and costs. Gluing across an internal interface requires opposite flows there. Hide the matched flow by existential quantification. In the finite case, the best cost at the remaining boundary is a min-plus contraction.

    cost_AB(x,y) = min over h of cost_A(x,h) + cost_B(−h,y)

This assumes compatible units and disjoint authority over resources, except where the shared resource is explicitly wired into the relation. Cost is an objective. A payment that needs balancing gets an actual port. Hiding in a mathematical expression alone gives no cryptographic privacy.

The Lean file proves [associativity](OpenMarket.lean#L162), [early elimination of an unused interface](OpenMarket.lean#L96) and a [substitution test](OpenMarket.lean#L203). One component is at least as good as another at every boundary budget exactly when it can replace the other in every closed, budget-tested market in the model. The reverse implication allows counterparties to demand exact bundles.

Three failures show why the scope matters.

1. **Prices can miss an option.** One supplier can stay idle or ship two kits for 2. A second can also ship one for 2. At every additive integer price they have precisely the same optimizer set. Shipping just one never maximizes profit. A compulsory one-kit request distinguishes them. Both statements are [proved in Lean](OpenMarket.lean#L277). Common supporting prices still [certify optimality](OpenMarket.lean#L244) when available.
2. **Cost can forget who stays.** Put one LP ask and one trader ask at 4 and 5, then exchange their limits. Both books have the same complete ask curve (0,4,9). A buyer at 4 arrives in the first call, then a seller at 4 in the second. Both books print 4 twice. Only the filled LP can reverse, so the last seller gets 4 Y in one history and retains X in the other. The [signed, encrypted example](epoch-mpc/composition_check.py) checks the two outcomes. [Persistent.sim_connect and sim_trace](OpenMarket.lean#L336) give a sufficient repair. Match each request, flow, cost and report while relating the next hidden states. This preserves possible finite histories in both directions under mutual simulation. Probability distributions and timing need separate checks.
3. **The execution plan can decide who wins.** Two binary junctions have minimum cost exactly when they differ. A left-associated reduction returns 10 and a right-associated reduction returns 01 with a local first-minimum rule. The [masked experiment](epoch-mpc/hidden_elimination.py) reproduces it. Both choose 01 when minimizing four times the primary cost plus twice the first bit plus the second bit. The secondary term is globally defined and bounded by three. For larger instances, pin the decomposition as policy or use a provably plan-independent tie rule with checked arithmetic bounds.

## Measure the live interface

In a clear experiment, a cheap job consumes two shared slots. Only the previous w binary choices can constrain the next job in this ordering. Its separator, the variables still shared with future jobs, has 2^w states. For 256 jobs, increasing w from 4 to 12 grew the candidate count from 6,078 to 1,507,326. At w=4, 100,000 jobs needed 16 states and 2,399,934 candidates, taking 159 ms with traceback on one local run. All 231 small networks matched exhaustive checks. Two jobs costing 2 each alone cost 4 jointly with independent slots and 9 when sharing one slot.

The [three-share solver](epoch-mpc/hidden_elimination.py) instead combines neighboring segments in a balanced tree. Each menu is indexed by incoming state, outgoing state and consumption of a global budget. Local minimum choices stay shared. A reverse pass propagates the chosen action to each owner with one additional secret AND per comparison. Only masked action identifiers open. The test driver has all inputs, pads and shares and reconstructs the optimum for checking.

For 4,096 owners, two states and two permits, a synthetic sparse market selected 970 active actions with total surplus 16,821. It used 147,422 comparisons, 8,992,742 ANDs, 305 simulated rounds, 20,688,258 online bytes and 19,017,459 bytes of preprocessing, in addition to shares of inputs and output masks. Dense and sparse instances with this shape had identical traffic counts. At 512 owners increasing the number of states from two to four with two permits grew online traffic from 2.58 MB to 24.08 MB. A 305-round dependency chain is a real latency constraint on a distributed deployment. Menu bounds, number of parties, topology and resource dimensions are public. Payments are outside this dispatch.

## How far the single-pair rule went

The [standing position harness](epoch-mpc/check_positions.py) signed and encrypted every ticket, verified the roster, simulated three roles, carried positions across two calls, then checked every terminal wallet answer against the clear sorted oracle. One Linux process, one run per size, 256 ticks. Each ticket is one lot. Some tickets become active only on the second call.

| Work | 100,000 tickets | 1,000,000 tickets |
|---|---:|---:|
| Full wall time including client work and oracle | 38.99 s | 567.26 s |
| Peak process RSS | 1.60 GiB | 15.58 GiB |
| Signed input | 235.6 MB | 2.356 GB |
| Online traffic per call, 14 rounds | 27.78 MB | 277.53 MB |
| Preprocessing per call | 25.60 MB | 255.77 MB |
| Online local kernel, first and second | 0.32 / 0.38 s | 3.78 / 4.35 s |
| Final masked publication | 0.4 MB | 4 MB |

At one million, client issuance, freeze and intake took 271, 84 and 172 seconds respectively. Optimizing the crossing alone would miss the largest costs. A separate [factored intake](epoch-mpc/ingress.md) reduced total histogram traffic at 100,000 tickets and 4,096 ticks from 3.31 GB by the dense formula to 542 MB measured from the payloads. It discards individual rows, so it cannot replace the full allocation path. Both models assume valid input shapes, trusted preprocessing and passive computation. In a negative control a correctly signed malformed ticket inserted a second lot. No funding, network latency, verifiable execution or settlement is included in these timings.

## What the three-role proof establishes

The [Rust test](https://github.com/emberian/dregg-winter-workshop/blob/d4e9847ea/dsig-v2/crates/dsig-dark-coord/src/bundle_proof.rs) specializes the five-participant permit example. Each owner commits an ordered schedule with four price bit planes, a mask plane and two salt words. Each lane has its own permit. The circuit subtracts and compares in 64 parallel bit positions. Three socket-connected threads hold overlapping pairs of shares. They evaluate masked outputs and call the role-based WHIR prover. The public statement fixes the epoch, participant order, commitments and all masked decisions. Only the test harness knows the original openings.

The proof enforces all-or-nothing route selection, exclusivity, correct masking and a winner certificate. Idle wins at zero. The three-leg path wins positive ties. [Lean checks the arithmetic interpretation](OpenMarket.lean#L377) of the score and three slack inequalities. The broader Python solver has its own tie convention. The common five-owner example has a strict winner. No general equivalence between the programs is assumed.

| Optimized Cargo test | Proof bytes | Role execution and proof | Decode and verify |
|---|---:|---:|---:|
| One permit, revision 9d2169579 | 337,187 | 14.37 s | 3.37 s |
| 64 independent permits, same five owners | 338,287 | 16.52 s | 3.34 s |

The packed run had 21 idle, six three-leg and 37 two-leg results. The proof sizes are individual observations and can vary with the proof opening. Both tests hash five schedules, and the packed case shares the surrounding proof. This is 320 values from five participants. It does not price 320 independent commitments or one large interconnected constraint. Public statements and communication between proving roles are excluded from proof size.

The verifier rejected a changed masked result, the alternative route on lane zero, and permuted commitments. A separate relation check tried all 32 outcome masks on six fixed books and changed private price, salt, pad and slack bits under unchanged commitments. The harness uses deterministic fixture secrets. This measures neither malicious security nor secrecy against the host running all threads. The collaborative prover still assumes honest products. There is no asset transfer.

The separate [PanZK two-ticket probe](epoch-mpc/panzk_probe.rs) produced a 124,240-byte proof. Its [helper reconstructs the combined witness](../../panzk/crates/panzk-voleith/src/collab.rs#L800). It cannot serve as a private distributed prover in that form. [Jigsaw](https://opencryptology.org/2025/1147/versions/20260428T172000Z.pdf#page=31) and [Merces](https://rwalch.at/publication/merces/) are useful precedents for doing owner-side validation and collaborative proving over linked data. Our next test should bind each admitted share to its funded policy, share the exact junction state between adjacent proofs and refuse substitution of a different valid plan or predecessor. Opening the junction values to a coordinating prover would defeat the intended privacy.

## Reproduction

Use the Python dependencies in [standing positions](standing-positions.md) and the workshop toolchains. The last command needs about 20 GiB available memory. [Raw scale and dispatch results](epoch-mpc/open-measurements.json) are included.

    lean +v4.37.0-rc2 -j2 docs/notes/OpenMarket.lean
    python3 -B docs/notes/epoch-mpc/composition_check.py
    python3 -B docs/notes/epoch-mpc/hidden_elimination.py
    python3 -B docs/notes/epoch-mpc/ingress_check.py
    bash docs/notes/epoch-mpc/run_panzk_probe.sh
    # at the revision d4e9847ea
    DSIG_THREADS=1 RAYON_NUM_THREADS=1 cargo test --locked -j 2 -p dsig-dark-coord --lib bundle_proof:: -- --nocapture --test-threads=1
    python3 -B docs/notes/epoch-mpc/scale.py 100000 1000000
