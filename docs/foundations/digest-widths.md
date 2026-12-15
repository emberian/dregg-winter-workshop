# Where Dregg uses 50 bytes

[Vitalik Buterin's proposal for Ethereum](https://ethereum-magicians.org/t/why-160-bits-should-be-ethereums-long-term-security-level/30775)
asks what work an attacker should have to do across the whole system.
Dregg has genuine 400-bit digests. Its proof schedules answer a different
question about the probability of accepting a false claim at a fixed
oracle query budget.

## Follow the bytes

| Object | What the implementation checks |
| --- | --- |
| [SemVM bus lift](../../panzk/crates/panzk-zkvm/src/lib.rs#L116-L142) | A 256-bit settled root becomes a 48-byte value with two deterministic extra words. The original 256 bits still determine the whole result. |
| [Payout outbox](../../dreggference/crates/dreggference-wire/src/spine_outbox.rs#L105-L141) | The tree hashes to 50 bytes with TurboSHAKE256. The spine tip names the root with a domain-separated Keccak-256 hash of all 50 bytes. The [claim decoder](../../dreggference/crates/dreggference-wire/src/spine_outbox.rs#L231-L253) takes both roots and recomputes the 32-byte one. |
| [Model weight registry](../../panzk/crates/panzk-zkvm/src/layerless_spine.rs#L166-L182) | The [Lean state](../../panzk/lean/PanZk/Layerless/SpineTransition.lean#L106-L114) has a `Digest50` slot. Rust embeds a 32-byte root and rejects any nonzero byte in the 18-byte suffix. Padding adds no binding strength. |
| [Sheetpan receipt](../../dsig-v2/crates/dsig-sheetpan/src/receipt_step.rs#L137-L189) | Four 50-byte values identify the verification key, both state commitments and the nullifier. The running root is 32 bytes. [Lean](../../dsig-v2/lean/Dsig/Spine/SheetpanReceiptSlabEmit.lean#L1092-L1114) checks the high 48 bits of the seventh nullifier limb are zero, matching [Rust packing](../../dsig-v2/crates/dsig-field/src/keccak.rs#L826-L847). |
| [Binary PCS](../../dsig-v2/crates/dsig-binfield/src/merkle.rs#L24-L47) | Addressed Merkle nodes and roots are 48 bytes. [Lean](../../dsig-v2/lean/Dsig/Spine/BinPcsVerify.lean#L463-L475) requests exactly 48 output bytes. The [challenge field](../../dsig-v2/crates/dsig-binfield/src/ext.rs#L1-L25) is GF(2³²⁰), encoded in 40 bytes. |
| [Prime-field WHIR](../../dsig-v2/crates/dsig-whir/src/schedule.rs#L40-L83) | Merkle nodes are 50 bytes. The extension field has about 305 bits of cardinality and a 40-byte encoding. |

[TurboSHAKE256](../../dsig-v2/crates/dsig-field/src/keccak.rs#L1-L7)
uses the last 12 Keccak rounds. The output length alone says nothing
about a margin against cryptanalysis of that permutation.

## Read the security label at the call site

* [WHIR tiers](../../dsig-v2/crates/dsig-whir/src/params.rs#L5-L61)
  target quantum random-oracle error at most 2⁻⁸⁰ at 2⁴⁰ queries for
  Everyday80, or 2⁻¹²⁸ at 2⁶⁴ for Standard128. Classical targets at
  2⁶⁴ queries are 104 and 200 bits respectively. The
  [Lean reduction](../../dsig-v2/lean/Dsig/ConcreteSecurity/SecurityTier.lean#L112-L127)
  assumes proximity, grinding and oracle bounds.
* [Uniform slabs](../../dsig-v2/crates/dsig-slab/src/zk.rs#L52-L64)
  map Everyday80 to Classical128, Standard128 to Qrom128 and Qrom148
  to Qrom148. The [DAG theorem](../../dsig-v2/lean/Dsig/ConcreteSecurity/DagPcdQromUnionBound.lean#L284-L299)
  spends 20 bits of headroom across up to 2²⁰ nodes to retain 128,
  subject to per-node bounds on rounds, error and fold degree.
* [Blind inference](../../dreggference/crates/dreggference-node/src/inference.rs#L55-L95)
  uses the same tier names for quantum Core-SVP cost estimates on
  lattice parameters. Those estimates and proof error probabilities
  have different units.

## Could the Quarter opening target 160?

As an experiment, keep the adversary budget at T = 2⁶⁴. For k challenge
rounds, round-by-round error ε and d digest bits, the
[Rust calculation](../../dsig-v2/crates/dsig-binfield/src/accounting.rs#L650-L693)
and [Lean arithmetic](../../dsig-v2/lean/Dsig/ConcreteSecurity/BinZkPlan.lean#L77-L94)
use the quantum random-oracle bound

    (1016071 / 1000000) × (320 (T+k+1)(T+k) ε + 6380 T³ / 2ᵈ).

The Merkle term including slack is about `2^(-179.34)` at 384 bits
and `2^(-195.34)` at 400 bits. For k = 20, either width needs roughly
296.35 bits of round-by-round soundness to get below 2⁻¹⁶⁰.
This is a hypothetical error target, **not a claim of 2¹⁶⁰ attack work**.

The table recalculates the [four Quarter rows](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean#L10-L31)
with exact fractions. Hold each row's interpolation parameters, 384-bit
roots, 1,024-claim bound and 18 grinding bits fixed. Credit nine grinding
bits and increase only the [sample count](../../dsig-v2/crates/dsig-binfield/src/accounting.rs#L622-L635)
until the bound passes. These are verifier samples per proof.

| Expansion | Samples at 128 | Samples at 160 | Bound in bits at 160, one fewer → selected |
| --- | ---: | ---: | ---: |
| 512× | 58 | 65 | 156.02 → 160.44 |
| 1,024× | 52 | 59 | 158.42 → 163.34 |
| 2,048× | 48 | 53 | 154.84 → 160.27 |
| 4,096× | 44 | 49 | 157.12 → 163.04 |

The Lean theorem `quarter160Checks` checks those four thresholds by exact arithmetic. The [hiding plan](../../dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs#L606-L625) rounds samples plus two up to a power of two. At 65 samples the pad doubles from 64 to 128 words per 256-word row. That leaves 6,144 usable words, fewer than the 6,176 trace words even before masks. The 59-sample row has space for 9,216.

We ran three seeded full native spends per schedule on two threads. Times are single-run medians, including witness construction for proving.

| Expansion and queries | Complete proof, B | Prove | Verify |
| --- | ---: | ---: | ---: |
| 512×, 58 | 93,656–94,472 | 196 ms | 5.53 ms |
| 1,024×, 52 | 90,056–91,400 | 262 ms | 5.03 ms |
| 1,024×, 59 | 96,336–97,728 | 261 ms | 5.11 ms |

The last three proofs exceed Quarter's pinned 96,200-byte native wire limit. They pass the separate research verifier with exact parameters, fail on a changed opening and are rejected by the ordinary verifier. The experiment changes only the opening budget. It gives no new composition or hiding theorem and makes no change to wallet defaults.

```sh
(cd dsig-v2/lean && lake env lean -j2 -DwarningAsError=true Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean)
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --lib --features evm-fixtures -- quarter_expansion --ignored --nocapture
```
