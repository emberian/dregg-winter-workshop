# OuterLab71’s cost for a dense bit opening

The [benchmark](../../dsig-v2/crates/dsig-lattice-pcs/examples/bench_outerlab.rs)
opens the same dense 2²⁰-bit column at the same prime-field MLE point in both
runs. Both use Standard128. The second uses the existing one-limb setup for
bits and ternary values. It gives up general Fp columns under the same key.
Each run verifies the opening and checks the itemized total against the
serialized length. The fixed coins make the final witness length reproducible.

```sh
export DSIG_THREADS=2
cargo run --release -p dsig-lattice-pcs --example bench_outerlab -- --row-control
cargo run --release -p dsig-lattice-pcs --example bench_outerlab -- --row-control --norm1
```

| Component in bytes | General setup | One limb |
|---|---:|---:|
| Kind, Hamming weight, row nonce | 18 | 18 |
| FastBool | 641 | 641 |
| Opening sumcheck and final value | 1,640 | 1,640 |
| Row evaluations | 1,280 | 320 |
| Row commitment u_v | 5,340 | 2,136 |
| OuterLab before final round | 20,890 | 18,862 |
| Final t commitments | 40,584 | 19,224 |
| Final JL projection and traces | 3,523 | 3,139 |
| Final h and nonce | 4,807 | 2,671 |
| Final folded witness z | 43,116 | 23,135 |
| **Body** | **121,839** | **71,786** |
| Separate root | 5,340 | 2,136 |
| **Root and body** | **127,179** | **73,922** |

[Parameter selection](../../dsig-v2/crates/dsig-lattice-pcs/src/params.rs)
sizes the norm bound for the widest supported column. The general setup
uses 32 rows of 512 rings. Its OuterLab rounds take 3,082 and 784 rings at
arities 6 and 4. One limb uses 8 rows of 2,048 rings. Its three rounds take
2,844, 846 and 402 rings at arities 6, 3 and 3. The final t and z together
fall by 41,341 B. Dropping just the opening sumcheck would save 1,640 B.

## A separate hidden relation

For 9,130 hidden words, the [parity equations](row-parity.md) have 584,320
data bits and 320 × 19 carry bits. At 64 bits per ring this takes 9,225
rings before masking, versus 16,384 for the padded control. A power-of-two
MLE still rounds both to the same capacity. The data commitment must bind
before the weights, then a private carry commitment must bind before
aggregation. The proof must constrain both sets of bits and link the 320
equations to those commitments. Compare their combined wire cost with
the native opening and root they replace.

OuterLab71 publishes the weight and row evaluations. Its
[OuterLab](../../dsig-v2/crates/dsig-lattice-pcs/src/outer_lab.rs) tail
exposes projections and folded witness data. A hidden construction needs
a simulatable tail input. A single OuterLab71 MLE point also lacks the arbitrary
coefficient vectors of the parity equations.

The second command also calls the [LNP-Lite planner](../../dsig-v2/crates/dsig-lattice-pcs/src/lnp_lite.rs)
on those two segments with honest squared norm bound 590,400. Its masked
opening and auxiliary digits lead to **47,536 tail rings and an estimated
136,991 B** at Standard128. This estimates a short linear witness only.
The planner's segment bound of one describes honest inputs. Its internal
binary check covers projection auxiliaries. It does not enforce caller bitness
or the two-stage commitment order above. No parity proof was timed.
A useful target is to fold committed rows before expanding masked openings,
while keeping row evaluations private and proving the late carry link.
