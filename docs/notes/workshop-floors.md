# How close is the workshop to a lower bound?

*15 December 2026. One fixed price scenario at $1,399.855 per ETH, 0.758122594 gwei and $56 per SOL. No priority bid. All tests were local or used archived data.*

**The private transfer is expensive because of repeated transport and verifier work. Some individual pieces already meet a sharp information bound.** A specific network fee measures neither the amount of information in a payment nor the energy used to verify it. The catalog gives a quantitative comparison for every scenario and names the assumptions that make it meaningful.

## What sharing actually did

A relay took 64 independent results for one book and one already agreed order. Each record had a 32-byte public context and a 48-byte result digest. Sending them together allowed the relay contract to reconstruct the Merkle tree once. The existing portal independently verified each path and wrote its own consumed marker. One person could consume a result directly while another later took the remainder. The test compared every event to the individual path.

With one root registration included on both sides, the bill fell from $4.63 to $2.57. This is an application of the existing registrar trust model. The registrar still had to approve the root. We did not produce a general proof that 64 private computations were correct. A two-party trade uses different semantics. If either leg fails, both must roll back.

The 64 packed results take 2,419,481 gas. The same calldata costs at least 249,070 gas, a 9.71x ratio. The present layout also sets 65 fresh slots at 22,100 gas apiece, including the registration slot. Add those writes to the ordinary intrinsic 124,828 gas. The resulting 1,561,328-gas constraint leaves a **1.55x ratio**. The bound explains 64.5% of the current bill. The ratio changed because the question changed.

## The biggest opportunities

| Workload | Observed | Conditional comparison | Engineering implication |
|---|---:|---:|---|
| Private transfer, nine calls | $107.81 | $16.29 at identical bytes | A $15 target requires new transport even with free execution. |
| Two-party trade, 19 calls | $215.79 | $32.60 at identical bytes | Sharing the final call already saves most duplicated host work. The two leg proofs dominate. |
| First asynchronous Powercall | $0.2954 | $0.2827 with eleven fresh entries | About 96% is already accounted for. Change stored state before optimizing arithmetic. |
| Hiding WHIR n16 Johnson128 | $3.33 | $2.45 at identical bytes | A new opening format has more room than opcode tuning alone. This proves an opening. |
| PikkuFold bridge step | $12.38 | $0.475 at identical bytes | The floor leaves ample room to investigate arithmetic. A 26x saving has not been demonstrated. |
| Native SOL transfer | $0.014 | $0.007 at fixed compute and payload | Capital dominates. About $31.99 is temporarily held and $0.08306 remains in new state. |
| Eight zkLean statements | $0.01372 | $0.01120 at fixed payload | Forty packets are needed for the raw proof. The warm run uses 49. |

In the new transfer sample, 385,060 bytes flowed across nine calls. Its intrinsic sum was 6,251,488 gas. Every receipt paid above the calldata floor. The remaining net execution cost was 95,331,845. At $30, the aggregate allowance is 28,268,239 gas. Even ignoring the distribution across calls, this leaves 22,016,751 for execution. **Execution has to improve by at least 4.33x if transport stays fixed.** At $15, removing 30,278 nonzero bytes would only get the floor under the budget, before addressing execution. The two-stage GF192 receipt exercises the cheaper path with synthetic messages. It does not pass the full private payment equation or establish a deployment profile.

## What is fundamental?

### Information

An exact fixed-length message must distinguish each of M outcomes that can occur given the receiver's prior information. Thus it takes at least ceil(log2 M) bits in the worst case. Interactive protocols, witnesses supplied by others, private inputs held locally or tolerating error change the problem. A recipient who chose and retained a 24-byte invoice salt needs no additional communication of that salt.

**A tight example.** The current [row codec](../../dsig-v2/crates/dsig-binfield/src/row_recover.rs) transmits 27 of 32 base-field words in each column. The retained weighted sum in GF(2^320) gives five independent GF(2^64) equations. For fixed weights and fixed sum, the remaining affine space has dimension 27 over GF(2^64). A lossless fixed-length codec for this entire space needs at least 27 × 64 = 1,728 bits, exactly 216 bytes. For 42 distinct points one can interpolate independent variations in each kernel direction because the 456-coefficient polynomial space is large enough. This gives a 9,072-byte bound on sample words under the stated model. It excludes correlated side information from commitments, the transcript or valid-witness constraints. The [archived 77,072-byte proof](joined-row.md) had 486 sibling hashes taking 23,328 bytes and 44,672 other bytes. The optimal slice is only 11.8% of that packet. It is separate from the fresh browser sample.

**State.** An exact stand-alone representation of n arbitrary spent identifiers from a 256-bit universe must distinguish binomial(2^256,n) sets. At a million entries the information alone is about 237.51 bits per identifier. An idealized 256-bit list is 1.08x that size before indices and implementation overhead. A short authenticated root is possible when other parties supply membership witnesses. State must then be retained or regenerated elsewhere. The 1.08x figure says nothing about the EVM price of a storage slot.

**Proofs.** See [the workshop proof survey](proof-limits.md) and [Haitner, Nukrai and Yogev](https://opencryptology.org/2022/178/versions/20220518T132115Z.pdf). Their conditional result for random-oracle arguments requires specific verifier and soundness hypotheses. It cannot supply a universal byte minimum for one fixed shielded payment. No universal optimum for the whole proof is claimed here.

### Physics

At 300 K, the [Landauer bound](https://www.nature.com/articles/nature10872) is approximately 2.87 × 10^-21 joules of average heat for the ideal reset of an unknown unbiased bit. A hypothetical single erasure of the 385,060-byte transfer payload under this model corresponds to 8.84 × 10^-15 joules. A verifier need not perform one erasure per transmitted bit. Replication, copying, memory traffic, gate switching and fees obey different accounting. No joule-per-payment measurement was made.

The [SI value of c](https://www.nist.gov/pml/special-publication-330/sp-330-section-2) limits one-way propagation over 1,000 km to at least 3.34 ms. If the response depends on the request, a round trip over that distance needs at least 6.67 ms in vacuum. These local tests do not specify that distance. The catalog's 1 Gbit/s serialization and 50 GB/s memory-read times are deliberately chosen example rates. Neither is a law of nature.

## How to interpret every line

- **Ethereum.** For an ordinary Osaka call, count T as zero bytes plus four times nonzero bytes. The [calldata floor](https://eips.ethereum.org/EIPS/eip-7623) is 21,000 + 10T. The ordinary intrinsic term is 21,000 + 4T. Take the larger of the floor and intrinsic plus known unavoidable work for each call, then sum. The [16,777,216-gas cap](https://eips.ethereum.org/EIPS/eip-7825) applies to each individual transaction. It is a ceiling. Deployment, funding and other branches are excluded unless a row names them.
- **Storage.** On indicated calls, count distinct previously empty cold slots changed to nonzero, without access lists or refunds on those calls. [EIP-2200](https://eips.ethereum.org/EIPS/eip-2200) and [EIP-2929](https://eips.ethereum.org/EIPS/eip-2929) give 20,000 + 2,100 gas. The first request has nine record fields, the wheel count and a new counter. The later request uses the existing counter. Registration, first rotation, first reserve funding, Anchorcall and port consumption count only the identified slots in the [portal](../../dreggference/lean/Dreggference/Evm/DreggPortal.lean) and [registry](../../dreggference/lean/Dreggference/Evm/KeccakReceiptVerifier.lean). Other rows use calldata alone, a weaker bound.
- **Solana.** Assume one [5,000-lamport signature](https://solana.com/docs/core/fees) per packet. Round up measured CU divided by [1.4 million](https://solana.com/docs/core/fees/compute-budget). When matched payload sizes are known, also round up the bytes per independent proof divided by [packet capacity](https://solana.com/docs/core/transactions), 4,096 bytes for the workshop v1 geometry. The archived upload is modeled at 1,232 bytes with a v0 settlement. The stronger of packet and compute counts is used. Uploads may also compute. Native JSP2 includes the 509-byte public statement and two independent funding transactions where specified. The reserve and delayed refund preserve their ordered calls. Missing header space, scheduling, signer requirements and idle time make this optimistic. A different program can change CU. A sponsor can reuse temporary funds across stages without eliminating that capital requirement.
- **Host.** Timings are observations from [inference](public-inference-equations.md), [capacity classes](native-witness-folds.md) and the [upgrade test](live-agent-upgrade.md). No hardware hourly price is assumed. The host multiple divides measured check time by one hypothetical serial read of the published object. No mandatory number of reads or attainable speedup follows.
- **Scope.** The complete [catalog](verification-costs.md) explains trust, setup costs and component tests. Multiple rows may describe the same history. In particular, proof steps, release calls, grouped runs and exits must not be added to their enclosing totals. The fresh [row wire counts](workshop-wire.json) replace the earlier browser run only for the paired gas and byte comparison. The CSV retains the original gas in a separate column. The [host snapshot](verification-costs.json) includes the aggregate costs of the separate-call controls.

## Funded verification experiments

The [offline calculator](../map/workshop-costs.html) places funded experiments near
the original wallet route. The printed atlas keeps the earlier IDs and appends
them as rows 113–122. The [receipt log](settlement-spends.json) has exact
transaction bytes for the transfers, independent withdrawals and quotes.
In rows 116 and 119 the publication receipt contributes its full gas charge,
but the payload was not recorded. The bound counts only 21,000 base gas
for publication. The CSV reports `known_bytes` and leaves the complete
wire count empty. Extra reductions change verifier assumptions.

## DirectP3Lab payments

Rows 123–135 use a separate [local Osaka capture](direct-p3-payment.json).
Each of four controls includes transfer, root publication and independent
withdrawal. The 4-byte `commitRoot()` call cost 76,021 gas. Its exact
transport floor is 21,160 gas. The calculator shows that call separately
and includes it once in each total. No setup gas enters these totals.
The earlier experiments above retain their own evidence limits.

| Browser run | Calls through exit | Gas | Calldata bytes | Browser proving time |
|---|---:|---:|---:|---:|
| Folded, log inverse rate 5 | 3 | 28,769,277 | 140,204 | 2.50 s |
| Folded, log inverse rate 8 | 3 | 26,095,784 | 119,308 | 12.83 s |
| Unfolded, log inverse rate 5 | 5 | 37,413,213 | 136,436 | 2.49 s |
| Folded rebuild, log inverse rate 5 | 3 | 28,780,729 | 140,716 | 2.49 s |

Times sum browser proving for both legs in each individual capture.
Log inverse rate 8 saved 2,673,493 gas over the first folded run while
adding 10.34 seconds of proving. See the [settlement report](direct-p3-payment.md) for the scope of
the fixed-challenge rank checks on folded proofs. Hiding and end-to-end soundness remain open.

## Reproduction

Run from the repository root. The generator reads the recorded measurements and requires no network.

```sh
mkdir -p output/pdf
python3 -B dreggference/scripts/cost_floors.py --csv output/pdf/workshop-costs.csv --markdown output/pdf/workshop-costs.md
python3 -B scripts/check-direct-p3-payment --archive
python3 -B dreggference/scripts/test_cost_floors.py
python3 -B dreggference/scripts/test_workshop_costs.py
python3 -B docs/notes/review-claims.py --strict
python3 -B dreggference/scripts/workshop_pdf.py
```

The PDF generator uses ReportLab. To refresh the counts, follow the existing [browser setup](joined-row.md) and [quote rehearsal](settlement-rfq.md) with warm artifacts. Keep fresh runs in separate files and check the receipts before replacing the snapshot.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
(cd dreggference/web && node scripts/evm-check.mjs --settle) > /tmp/send.log
(cd dreggference/web && node scripts/evm-check.mjs --settle --standard128) > /tmp/standard.log
(cd dreggference/web && node scripts/evm-check.mjs --rfq) > /tmp/quote.log
python3 -B dreggference/scripts/measure_wire.py browser /tmp/browser.json /tmp/send.log /tmp/standard.log /tmp/quote.log
python3 -B dreggference/scripts/measure_wire.py controls /tmp/controls.json
python3 -B dreggference/scripts/cost_host.py --json /tmp/host.json
```

The wire snapshot is the union of the browser and control JSON objects. The arithmetic-only tapes use the original deterministic sender and the seed-1215 combined opening controls use the original code paths. No private data is required by the catalog.
