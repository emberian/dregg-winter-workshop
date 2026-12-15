# Factoring eleven HOL constant checks into 1,687 products

15 December 2026. [Executable experiment](product-provenance.py) on the [checked two-goal HOL parent](p3-panzk.md). The original 8,192-row product harness fit only nine of eleven constant checks. All eleven fit in 2,048 rows after exact factoring. This measures the new arithmetic schedule. The [shared opening](p3-wrapper.md) has its own shape, cost and obligations.

## Why this works

Each registered flat constant matrix has triples of 64-bit words at consecutive row addresses. Viewed as bits, it is a Boolean table indexed by six bit coordinates, the row coordinates and two coordinates selecting A, B, C or a zero side. Pad the unused rows with zero as well. The desired GF320 evaluation is the multilinear extension of this table at a public point. The [reference](../../dreggference/scripts/p3_panzk.py) builds three sets of equality weights, then computes products for every nonzero word. The alternative eliminates Boolean coordinates one at a time.

For a coordinate q and two neighboring entries a and b that differ in its address bit, the interpolated value is

    a XOR q × (a XOR b).

At a given layer **every pair uses the same q**. Represent each entry as a bitset naming an XOR of the literal one, original public coordinates and results of earlier multiplications. The derivative a XOR b is another bitset. Its literal constant term only costs an XOR with q. Zero needs no multiplication. If two derivatives are equal, their product with q can be reused. More generally, if d₃ = d₁ XOR d₂, then q × d₃ = q × d₁ XOR q × d₂. Gaussian elimination on the symbolic bitsets gives a basis of the derivatives over GF(2). Emit a product when acquiring a new pivot and use XORs to assemble every dependent value. These are exact identities for every assignment of the point. Mixing products from different q values would need a separate argument.

The compiler first reduces each distinct 64-bit word together with the others, then reduces the resulting table over rows and sides. Its decisions depend on registered constants, never on an observed evaluation. Fixed order takes the lowest remaining coordinate first. Greedy order minimizes the number of distinct nonconstant derivatives for the next coordinate. The rank variant instead minimizes their binary rank at each step and shares the resulting basis. The exported program takes the fewest products of those three schedules per region, preserving the first in a tie. This search is local. It does not minimize total verifier cost or prove optimality.

| Region | Reference | Excluding multiplies by one | Fixed | Greedy | Rank | Selected |
|---|---:|---:|---:|---:|---:|---:|
| hol_root | 1,603 | 998 | 368 | 335 | 225 | 225 |
| merkle_climb | 260 | 174 | 58 | 51 | 46 | 46 |
| merkle_open | 230 | 169 | 44 | 41 | 42 | 41 |
| hol_build_tree | 922 | 562 | 226 | 208 | 149 | 149 |
| hol_node | 1,736 | 1,095 | 377 | 327 | 199 | 199 |
| hol_sort | 360 | 254 | 95 | 89 | 69 | 69 |
| hol_memo | 4,665 | 3,150 | 608 | 531 | 323 | 323 |
| hol_step | 4,642 | 3,176 | 542 | 507 | 306 | 306 |
| hol_eq_parts | 787 | 533 | 197 | 164 | 125 | 125 |
| hol_env_entry | 677 | 477 | 190 | 190 | 136 | 136 |
| hol_env_sort | 274 | 186 | 86 | 78 | 68 | 68 |
| **Total** | **16,156** | **10,774** | **2,791** | **2,521** | **1,688** | **1,687** |

The last two previously excluded checks take 629 products together. The code first reproduces the existing nine-region packet and original row bytes exactly. It checks every output of every candidate against the actual receipt. Each selected program also matched the reference on all-zero, all-one and deterministic SHAKE-derived coordinates for its region. The 1,687-row schedule has 3,385 linear forms with 22,731 input references. Direct evaluation uses **19,346 GF320 XORs** if the first input initializes each accumulator. Greedy alone uses 20,177 references and 15,124 XORs. Rank sharing therefore exchanges 834 products for 4,222 additional XORs. The estimated arithmetic crossover is about 5.06 XORs per product, excluding addressing, memory and authentication. Padding and the cost of changing proof shape may dominate.

## Two checks that need each other

The byte reader reconstructs the registers independently from the serialized map. Each product's operands must match the ordered linear forms evaluated on the public point and earlier claimed products. The last form must give the target. A second check verifies every product. The wire-only pass, including parsing and hashing the map, took **4.999 and 5.121 ms** in two runs of nine warm Python 3.12 passes each on hbox (medians). It excludes map generation, product arithmetic, the parent verification and any opening.

| Control | Products | Linear operands and targets |
|---|---|---|
| Recorded evaluations | Pass | Pass |
| All-zero triples | Pass | Refused |
| Swap the two input ports of every product, retaining C exactly | Pass | Refused |
| Recompute a correct table at a different point | Pass | Refused against the original point |
| Change one C outside the final form per region, then recompute each A and B from those Cs | Refused | Pass |

This host replay reads every row. The verifier must independently reconstruct or authenticate the program, the packet and the parent. Checking a digest supplied alongside an untrusted map proves no link to the registered constants. A future proof must bind the *same* row commitment to both relations and account for all padding. Neither obligating a translator to hash a packet nor submitting these rows to the existing product kernel alone establishes the linear relation. The eleven wiring-matrix claims in the parent, other guest checks, transcript, public inputs and hiding are separate obligations. No additional theorem admission or payment is authorized.

## Replay and export

Use the original verified fixture. Set `work` to a fresh directory and `lib` to the matching warm PanZK library. Use the ordinary [host reproduction](p3-panzk.md) first to verify the source pair. The probe pins SHA-256 of this particular receipt and registry export. It accepts both the original export and the [reader](../../dreggference/scripts/p3_panzk.rs) with its additional width field, which is dropped before comparing the registry digest.

```sh
work=$(mktemp -d)
cp /tmp/dww-p3-evm/panzk-input/{rows.bin,packet.bin} "$work/"
cp /tmp/dww-guest.wfehhcuC/hol/recursive-guest-vjyip_v5/cold/pair.fp "$work/"
cp /tmp/dww-p3-evm/pan-constants.bin "$work/"
# Alternatively regenerate the last file using the matching warm reader
# rustc --edition=2024 -C codegen-units=1 -L "dependency=$(dirname "$lib")" \
#   --extern "panzk_zkvm=$lib" dreggference/scripts/p3_panzk.rs -o "$work/read"
# "$work/read" > "$work/pan-constants.bin"
DSIG_THREADS=2 RAYON_NUM_THREADS=2 python3 -B docs/notes/product-provenance.py "$work" --out "$work/export"
```

The experiment writes only new files. Integers are little endian.

* `rows.bin` contains 202,440 bytes, fifteen u64 limbs per product as A, B, C. Pass it to the generic product kernel with `P3_PRODUCT_ROWS`.
* `packet.bin` contains 8,696 bytes. `PANHOL02` precedes four SHA-256 digests of the receipt, wrapper book, normalized registry export and static map. The original 288-byte receipt header and u32 count precede eleven records. Each record carries three u32 values for region index, coordinate count and product count, then the original 48-byte constant matrix ID, u64 source count, point and target. Use this file as `P3_PACKET`.
* `map.bin` contains 52,232 bytes. For each region read two ordered forms per product followed by one target form. A form is a u16 arity and strictly increasing u16 register indices. Restart registers at each region. Register zero holds one, followed by the ordered point coordinates and then each C in order of appearance. Only prior registers are available. SHA-256 of this map is `a532836619dab943b9d48c8ad9e8e2d24c0be6d5c7d33fbedff916f6648ae2fc`.
