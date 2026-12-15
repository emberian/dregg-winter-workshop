# The price of a GF320 row opening

The [Osaka control](../../dreggference/scripts/opening_gas.py) checks exactly the same bytes in each column of this table. It verifies the row transcript, selector, grind, positions, tree, contractions, projection and both quotient identities. The earlier proof supplies the root and starting frame. These receipts measure the opening in isolation. The preceding stages, authorization and vault effects are separate.

| Local fixture | Calldata | Original gas | Byte tables | + high optimizer runs | + basis unroll |
|---|---:|---:|---:|---:|---:|
| Everyday80 transfer | 71,396 B | 8,863,624 | 8,303,960 | 8,115,155 | 8,060,405 |
| Everyday80 withdrawal | 71,204 B | 8,857,920 | 8,298,256 | 8,109,451 | 8,054,701 |
| Standard128 transfer | 82,564 B | 9,943,989 | 9,173,469 | 8,970,582 | 8,915,832 |

The savings were **803,219 gas (9.06% of the transfer opening)** and **1,028,157 gas (10.34% for the stronger control)**. At the workshop's fixed ETH scenario these are $0.85 and $1.09. Even the larger saving is small relative to a full [payment](joined-row.md). The default verifier and wallet wire stay unchanged.

## What changed

1. [RowFold.byteProg](../../dreggference/lean/Dreggference/Evm/RowFold.lean) expands pairs of 16-entry tables into four tables of 256 entries. One lookup per byte selects eight weights. The resulting 64 KiB of additional scratch pays off when amortized across 42 or 56 columns. A separate schedule would be appropriate for few columns.
2. Each accumulation step multiplies by X and adds the selected weights. Four 64-bit limbs share a stack word, so each step still reduces them. The fifth limb occupies its own stack word. Its degree after 64 steps is at most 126. Keep it unreduced until the end, then fold the high part twice via X^64 = 1 + X + X^3 + X^4. This computes the same polynomial remainder.
3. Compile just the opening with solc 0.8.30, via IR, one million optimizer runs instead of 10,000. The final variant also changes the eight basis lookup tables. Their upper halves hold the generator words until the final doubling, then the full tables replace them. An eight-word unrolled extension loop is shared by the 64 doublings. For the first three short blocks, excess stores stay in that table and are overwritten before their values are used by any valid lookup. This change affects neither the generated field basis nor the challenge.
4. The Lean fold runtime grew from 17,569 to 18,751 bytes. The final opening runtime shrank from 19,778 to 19,709 bytes. For Everyday80 their combined one-time deployment grew by 246,399 gas. The first 42-column call already covers this difference.

A 25-product matrix for the fixed five-limb multiplier and cached nine-point Toom both lost in this complete opening. In isolated trials with the original fold they used 9,166,511 and 9,403,392 transfer gas. The benchmark keeps the existing 15-product plane arithmetic.

## Reproduction

Use the warm Lean workspace and native browser fixture exports from [joined-row.md](joined-row.md). The harness creates fresh local Anvil and temporary compilation directories. It checks that the original Lean program still compiles to its existing creation bytes. The compiler refinement theorem relates each program to Jaune. Arithmetic equivalence is tested independently on all 4,096 base-field basis products, all 32 single-lane selections, dense and random vectors and the three browser claims. Six malformed call sizes and 24 altered opening packets were rejected.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
python3 -B dreggference/scripts/opening_gas.py \
  /tmp/dww-row-transfer /tmp/dww-row-withdraw /tmp/dww-row-standard \
  --emit /tmp/dww-bytefold-v2
```

The optional output directory receives unlinked creation bytecode. Deploy RowFoldByte directly. Append the ABI-encoded RowTree and RowFoldByte addresses to the relevant RowOpening creation bytes. Each profile fixes its own draw count. No global artifact is replaced.
