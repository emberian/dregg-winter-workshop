# Flock as a Keccak component for private settlement

The [Plonky3 Flock verifier](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/verifier.rs#L13-L45) opens **one weighted bit claim** with binary WHIR over GF64 and GF192, using Keccak. This avoids the binary Keccak AIR's 3,250 current and next column values. I would test its **shared commitment interface** before trying to deploy its whole-permutation gadget.

These are source counts at `0d80373`. There is no Flock payment or gas receipt here.

## What the smaller message costs

The [gadget](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/gadgets/keccak.rs#L53-L126) allocates 1,600 input bits, 1,600 output bits, one constant and 24 × 1,600 chi products. Its 41,601 live rows occupy 65,536 bits per instance. The [shape test](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/gadgets/tests.rs#L751) checks 38,400 ANDs and 16 address bits.

For instance size 2^k, batch size 2^b and a six-bit skip, the [zerocheck](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/zerocheck/mod.rs#L64-L87) sends 64 + 2(k+b−6) + 3 challenge elements. The [lincheck](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/lincheck/mod.rs#L33-L44) sends 2(k−6) + 64. At 24 bytes per element this gives the following raw counts.

| Full Keccak-f instances | Packed witness z | PIOP elements | Raw PIOP bytes | All public input and output words |
|---:|---:|---:|---:|---:|
| 64 | 512 KiB | 183 | 4,392 | 25,600 B |
| 8,192 | 64 MiB | 197 | 4,728 | 3,276,800 B |

This excludes WHIR, the commitment, encoding overhead and optional grinding witnesses. Port bytes measure a separately supplied statement. Publishing every intermediate permutation would expose private wallet data and cost too much for a public verifier wrapper. The [example](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/examples/prove_hash.rs#L1-L7) binds no specific permutation without public ports. A [FlockProof](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/proof.rs#L9-L19) is explicitly non-hiding. A public wrapper can use that property when its entire input is already public. A wallet prover would need joint hiding for every claim and opening.

The [closing loop](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/lincheck/verifier.rs#L76-L108) constructs two dense vectors. [Row weights](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/point.rs#L23-L40) and column weights each cost 65,536 GF192 products. The [gate walk](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/circuit/mod.rs#L258-L286) visits each live row and the callback evaluates `row_weight × (a + alpha × b)`. That makes 214,274 products once per batch, before the rest of the protocol.

A literal port using [RowBinary.times192](../../dreggference/lean/Dreggference/Evm/RowBinary.lean#L77-L101) takes three cubic products of six MULMODs each plus three constant MULMODs. At 8 gas each, those opcodes alone cost **35,998,032 gas**. This rejects the literal schedule for either 8M or 25M solo. It gives no lower bound for a specialized circuit evaluator.

## A smaller gadget and a precise missing check

Batch **one chi lane** per instance. Let B be the state after theta, rho and pi. Use two 64-bit inputs U[x,y] = B[x+1,y] and V[x,y] = B[x+2,y], with x modulo five. Commit the 64 output bits W = (1 + U) V directly via [and_output](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/circuit/builder.rs#L294-L305). The single constant brings this to 193 rows padded to 256 bits. Both vectors and the circuit walk now take **898 products** together, or 150,864 gas for just those MULMODs. The work moved into an explicit linear relation.

1. Require V[x,y] = U[x+1,y] for every active lane. Reconstruct B[x,y] from U[x−1,y].
2. Form the next state as B + W plus the round constant in lane zero. Require the next round's B to equal theta, rho and pi applied to that state. Supply the correct round offset for the six short hashes. Explicitly check the first and final states, rate XOR, capacity carries and output digest extraction.
3. Check a challenge-weighted combination of those linear residuals, using a second sumcheck over instance and lane coordinates. Draw weights after committing to the joint trace. Bind the activity masks, addresses, offsets and boundary conditions to the verified program. Use the same committed slots for both arguments. A lincheck on disjoint valid chi gates alone is insufficient.
4. [Placement](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/piop/mod.rs#L95-L161) already returns an obligation on one region for a joint opening. The [shared test](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/flock/src/piop/tests.rs#L39-L82) places a batch next to another claim. Replace its dummy claim with the verified reduction of the link. Count every resulting opening and certify the PCS for that many claims.

For 42 full and six short permutations there are 1,080 active rounds and 27,000 active lane instances. Dense packing into 32,768 slots occupies 1 MiB just for z. Power-of-two strides of 32 rounds and 32 lanes across 64 permutations would use 2 MiB. Compact placement saves memory at the possible expense of more costly selectors. In contrast [JSP2 Quarter](../../dsig-v2/crates/dsig-slab/src/keccak_in_place.rs#L19-L47) proves 180 six-round segments with a shared GKR and gathers eight boundaries straight from host words. Flock has to beat this existing sharing, including the cost of opening the larger trace.

A useful first falsifier is a batch of two linked rounds with unchanged first input, valid individual chi products, and a substituted second input. Require rejection under one joint commitment. Measure the link and WHIR before pricing a spend. A public wrapper must additionally constrain every transcript byte, field equation and final acceptance against the proposed spend digest.
